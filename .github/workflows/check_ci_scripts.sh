#!/usr/bin/env bash

# Offline checks of install_ghc.sh and checkout_possible_branch.sh. Stand-ins
# for uname, curl, shasum, ghcup and git record how they are called, so
# nothing is downloaded or installed. A last check: every action the
# workflows use is named by a full commit id.

set -u

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
log=$work/log
checks=0
failures=0
status=0

# ok <what> <command...>: count a check, and report it if the command fails
ok () {
    local what=$1
    shift
    checks=$((checks + 1))
    if ! "$@" 2> /dev/null; then
        echo "FAIL: $what"
        sed 's/^/    /' "$log" "$work/out"
        failures=$((failures + 1))
    fi
}
logged () { grep -Eq -- "$1" "$log"; }
not_logged () { ! grep -Eq -- "$1" "$log"; }
# The script failed before any stand-in was called
stopped_early () { [ "$status" -ne 0 ] && [ ! -s "$log" ]; }

mkdir "$work/bin" "$work/gitbin"

cat > "$work/bin/uname" <<'EOF'
#!/usr/bin/env bash
case $1 in
    -s) echo "$STUB_OS" ;;
    -m) echo "$STUB_ARCH" ;;
esac
EOF

# Writes a stand-in for the file asked for. The ghcup it writes records its
# calls and "installs" ghc and cabal as scripts that print a version.
cat > "$work/bin/curl" <<'EOF'
#!/usr/bin/env bash
while [ $# -gt 1 ]; do
    [ "$1" = -o ] && out=$2
    shift
done
echo "curl $1" >> "$STUB_LOG"
case $1 in
    *ghcup-metadata*)
        echo "metadata" > "$out" ;;
    *)
        cat > "$out" <<'GHCUP'
#!/usr/bin/env bash
echo "ghcup $*" >> "$STUB_LOG"
if [ "$1" = install ] && [ "$2" != "$STUB_NOT_INSTALLED" ]; then
    version=$STUB_GHC_VERSION
    [ "$2" = cabal ] && version=3.16.1.0
    printf '#!/usr/bin/env bash\necho %s\n' "$version" > "$(dirname "$0")/$2"
    chmod 755 "$(dirname "$0")/$2"
fi
GHCUP
        ;;
esac
EOF

# Prints the hash that the case under test chose for the file
cat > "$work/bin/shasum" <<'EOF'
#!/usr/bin/env bash
for file in "$@"; do :; done
case $file in
    */ghcup.unchecked) echo "$STUB_SHA_GHCUP  $file" ;;
    *)                 echo "$STUB_SHA_METADATA  $file" ;;
esac
EOF

# Records the call, and whether git could ask for a login on a terminal. The
# repos in STUB_REPOS exist, the branch STUB_BRANCH ("<url> <name>") exists,
# and HEAD is the commit last checked out unless STUB_HEAD names another.
cat > "$work/gitbin/git" <<'EOF'
#!/usr/bin/env bash
echo "git $*" >> "$STUB_LOG"
[ "${GIT_TERMINAL_PROMPT:-}" = 0 ] || echo "git could ask on a terminal" >> "$STUB_LOG"
[ "$1" = -c ] && shift 2
case $1 in
    ls-remote)
        for arg in "$@"; do
            case $arg in
                https://*)    url=$arg ;;
                refs/heads/*) name=${arg#refs/heads/} ;;
                --exit-code)  absent=2 ;;
            esac
        done
        case " $STUB_REPOS " in
            *" $url "*) ;;
            *)  echo "fatal: repository '$url' not found" >&2
                exit 128 ;;
        esac
        if [ "$url $name" != "$STUB_BRANCH" ]; then
            exit "${absent:-0}"
        fi
        printf '1111111111111111111111111111111111111111\trefs/heads/%s\n' "$name" ;;
    clone)
        for arg in "$@"; do :; done
        mkdir -p "$arg"
        exit "${STUB_CLONE_STATUS:-0}" ;;
    checkout)
        echo "$2" > "$STUB_HEAD_FILE" ;;
    rev-parse)
        echo "${STUB_HEAD:-$(cat "$STUB_HEAD_FILE")}" ;;
    submodule)
        [ "$2" = status ] || exit "${STUB_SUBMODULE_STATUS:-0}" ;;
esac
EOF

# Answers a probe for a repo: status 200 when it is in STUB_REPOS, else 401
cat > "$work/gitbin/curl" <<'EOF'
#!/usr/bin/env bash
for url in "$@"; do :; done
echo "curl $url" >> "$STUB_LOG"
case " $STUB_REPOS " in
    *" ${url%/info/refs*} "*) printf 200 ;;
    *)                        printf 401 ;;
esac
EOF

chmod 755 "$work/bin"/* "$work/gitbin"/*

# ---------------
# install_ghc.sh

# The SHA-256 the script records for the ghcup of platform $1
ghcup_sha () {
    sed -n "/GHCUP_PLATFORM=$1\$/{n;s/.*GHCUP_SHA256=\([0-9a-f]\{64\}\).*/\1/p;}" "$here/install_ghc.sh"
}
metadata_sha=$(sed -n 's/^GHCUP_METADATA_SHA256=\([0-9a-f]\{64\}\)$/\1/p' "$here/install_ghc.sh")
wrong_sha=0000000000000000000000000000000000000000000000000000000000000000

install_defaults () {
    os=Linux
    arch=x86_64
    sha_ghcup=$(ghcup_sha x86_64-linux)
    sha_metadata=$metadata_sha
    ghc_version=9.6.7
    not_installed=
    xdg=
    precreate=
}

# install <arguments>: run install_ghc.sh with the stand-ins; sets $status
install () {
    rm -rf "$work/tmp"
    mkdir "$work/tmp"
    : > "$log"
    : > "$work/env"
    : > "$work/path"
    [ -z "$precreate" ] || mkdir "$work/tmp/ghcup"
    status=0
    env -u GHCUP_USE_XDG_DIRS ${xdg:+GHCUP_USE_XDG_DIRS=1} \
        PATH="$work/bin:$PATH" RUNNER_TEMP="$work/tmp" \
        GITHUB_ENV="$work/env" GITHUB_PATH="$work/path" STUB_LOG="$log" \
        STUB_OS="$os" STUB_ARCH="$arch" STUB_SHA_GHCUP="$sha_ghcup" \
        STUB_SHA_METADATA="$sha_metadata" STUB_GHC_VERSION="$ghc_version" \
        STUB_NOT_INSTALLED="$not_installed" \
        bash "$here/install_ghc.sh" "$@" > "$work/out" 2>&1 || status=$?
}

while read -r platform_os platform_arch platform; do
    install_defaults
    os=$platform_os
    arch=$platform_arch
    sha_ghcup=$(ghcup_sha "$platform")
    install 9.6.7 recommended
    ok "$platform: installs" [ "$status" -eq 0 ]
    ok "$platform: downloads the ghcup of its platform" \
        logged "^curl https://downloads\.haskell\.org/ghcup/[0-9.]+/$platform-ghcup-[0-9.]+\$"
    ok "$platform: downloads the metadata once" \
        [ "$(grep -c '^curl .*ghcup-metadata' "$log")" -eq 1 ]
    ok "$platform: gives ghcup the checked copy of the metadata" \
        logged "^ghcup config set .*\"file://$work/tmp/ghcup/"
    ok "$platform: installs the GHC asked for" logged '^ghcup install ghc --set 9\.6\.7$'
    ok "$platform: installs the cabal asked for" logged '^ghcup install cabal --set recommended$'
    ok "$platform: exports the ghcup directory" \
        grep -qxF "GHCUP_INSTALL_BASE_PREFIX=$work/tmp/ghcup" "$work/env"
    ok "$platform: puts ghcup's bin directory on PATH" \
        grep -qxF "$work/tmp/ghcup/.ghcup/bin" "$work/path"
done <<'EOF'
Linux x86_64 x86_64-linux
Linux aarch64 aarch64-linux
Darwin arm64 aarch64-apple-darwin
Darwin x86_64 x86_64-apple-darwin
EOF

install_defaults
sha_ghcup=$wrong_sha
install 9.6.7 recommended
ok "wrong ghcup hash: fails" [ "$status" -ne 0 ]
ok "wrong ghcup hash: ghcup is not run" not_logged '^ghcup '
ok "wrong ghcup hash: ghcup is not left in place" [ ! -e "$work/tmp/ghcup/.ghcup/bin/ghcup" ]

install_defaults
sha_metadata=$wrong_sha
install 9.6.7 recommended
ok "wrong metadata hash: fails" [ "$status" -ne 0 ]
ok "wrong metadata hash: ghcup is not run" not_logged '^ghcup '

install_defaults
install 9.6.7
ok "one argument: stops before any download" stopped_early

install_defaults
install latest recommended
ok "GHC version that is not a number: stops before any download" stopped_early

install_defaults
xdg=1
install 9.6.7 recommended
ok "GHCUP_USE_XDG_DIRS set: stops before any download" stopped_early

install_defaults
os=FreeBSD
arch=amd64
install 9.6.7 recommended
ok "platform without a recorded ghcup: stops before any download" stopped_early

install_defaults
precreate=1
install 9.6.7 recommended
ok "ghcup directory already there: stops before any download" stopped_early

install_defaults
ghc_version=9.6.6
install 9.6.7 recommended
ok "ghcup installs another GHC version: fails" [ "$status" -ne 0 ]
ok "ghcup installs another GHC version: exports nothing" [ ! -s "$work/env" ]

# A ghc further along PATH must not stand in for one ghcup did not install
printf '#!/usr/bin/env bash\necho 9.6.7\n' > "$work/bin/ghc"
chmod 755 "$work/bin/ghc"
install_defaults
not_installed=ghc
install 9.6.7 recommended
ok "ghc found only outside ghcup's directory: fails" [ "$status" -ne 0 ]
rm "$work/bin/ghc"

# ---------------
# checkout_possible_branch.sh

checkout_defaults () {
    repos="https://github.com/bluespec/Toooba https://github.com/B-Lang-org/bsc-contrib https://github.com/B-Lang-org/bdw"
    branch=
    head=
    clone_status=
    submodule_status=
    event=schedule
    head_owner=
    head_ref=
    repo_owner=B-Lang-org
    ref_name=main
    ref_type=branch
}

# checkout <arguments>: run checkout_possible_branch.sh in a new directory
# with the stand-ins; sets $status
checkout () {
    rm -rf "$work/ws" "$work/head"
    mkdir -p "$work/ws/bsc"
    : > "$log"
    status=0
    ( cd "$work/ws/bsc" &&
      env PATH="$work/gitbin:$PATH" STUB_LOG="$log" STUB_HEAD_FILE="$work/head" \
          STUB_REPOS="$repos" STUB_BRANCH="$branch" STUB_HEAD="$head" \
          STUB_CLONE_STATUS="$clone_status" STUB_SUBMODULE_STATUS="$submodule_status" \
          GITHUB_EVENT_NAME="$event" HEAD_OWNER="$head_owner" GITHUB_HEAD_REF="$head_ref" \
          GITHUB_REPOSITORY_OWNER="$repo_owner" GITHUB_REF_NAME="$ref_name" \
          GITHUB_REF_TYPE="$ref_type" \
          bash "$here/checkout_possible_branch.sh" "$@" ) > "$work/out" 2>&1 || status=$?
}

# pinned <owner> <repo>: the repo was cloned from its own owner, a full
# commit id was checked out, and the submodules were updated after that
pinned () {
    [ "$status" -eq 0 ] &&
        logged "^git clone https://github\.com/$1/$2 \.\./$2\$" &&
        logged '^git (-c [^ ]+ )?checkout [0-9a-f]{40}$' &&
        [ "$(grep -n 'checkout [0-9a-f]\{40\}$' "$log" | cut -d : -f 1)" -lt \
          "$(grep -n 'submodule update --init --recursive$' "$log" | cut -d : -f 1)" ]
}
# user_branch <user> <repo> <branch>: the user's repo was cloned at that
# branch, and no pinned commit was checked out
user_branch () {
    [ "$status" -eq 0 ] &&
        logged "^git clone .*https://github\.com/$1/$2 " &&
        logged "^git (clone .*--branch|checkout) $3( |\$)" &&
        not_logged 'checkout [0-9a-f]{40}$'
}
no_lookup () { not_logged 'ls-remote|^curl '; }

while read -r owner repo; do
    checkout_defaults
    checkout "$owner" "$repo"
    ok "$owner/$repo, no branch to look for: pinned commit" pinned "$owner" "$repo"
    ok "$owner/$repo, no branch to look for: no lookup" no_lookup
    ok "$owner/$repo: git cannot ask for a login on a terminal" not_logged 'could ask'
done <<'EOF'
bluespec Toooba
B-Lang-org bsc-contrib
B-Lang-org bdw
EOF

checkout_defaults
checkout
ok "no arguments: stops before any git command" stopped_early

checkout_defaults
checkout someone Other
ok "repo without a pinned commit: stops before any git command" stopped_early

checkout_defaults
head=2222222222222222222222222222222222222222
checkout bluespec Toooba
ok "HEAD is not the pinned commit: fails" [ "$status" -ne 0 ]

checkout_defaults
submodule_status=1
checkout bluespec Toooba
ok "submodule update fails: fails" [ "$status" -ne 0 ]

checkout_defaults
clone_status=128
checkout bluespec Toooba
ok "clone fails: fails" [ "$status" -ne 0 ]
ok "clone fails: nothing is checked out" not_logged 'checkout'

checkout_defaults
event=pull_request
checkout bluespec Toooba
ok "pull request without HEAD_OWNER: stops before any git command" stopped_early

checkout_defaults
event=pull_request
head_owner=alice
head_ref=main
repos="$repos https://github.com/alice/Toooba"
checkout bluespec Toooba
ok "pull request from a branch named main: pinned commit" pinned bluespec Toooba
ok "pull request from a branch named main: no lookup" no_lookup

checkout_defaults
event=pull_request
head_owner=alice
head_ref=feature
repos="$repos https://github.com/alice/Toooba"
branch="https://github.com/alice/Toooba feature"
checkout bluespec Toooba
ok "pull request, same-named branch in the author's repo: that branch" user_branch alice Toooba feature

checkout_defaults
event=pull_request
head_owner=alice
head_ref=other
repos="$repos https://github.com/alice/Toooba"
branch="https://github.com/alice/Toooba feature"
checkout bluespec Toooba
ok "pull request, no same-named branch in the author's repo: pinned commit" pinned bluespec Toooba

checkout_defaults
event=pull_request
head_owner=alice
head_ref=feature
checkout bluespec Toooba
ok "pull request, the author has no such repo: pinned commit" pinned bluespec Toooba
ok "pull request, the author has no such repo: git cannot ask for a login on a terminal" \
    not_logged 'could ask'

checkout_defaults
event=push
repo_owner=alice
ref_name=feature
repos="$repos https://github.com/alice/bdw"
branch="https://github.com/alice/bdw feature"
checkout B-Lang-org bdw
ok "push, same-named branch in the owner's repo: that branch" user_branch alice bdw feature

checkout_defaults
event=push
repo_owner=alice
repos="$repos https://github.com/alice/bdw"
checkout B-Lang-org bdw
ok "push to main: pinned commit" pinned B-Lang-org bdw
ok "push to main: no lookup" no_lookup

for ref_type_case in branch tag; do
    checkout_defaults
    event=workflow_dispatch
    repo_owner=alice
    ref_name=feature
    ref_type=$ref_type_case
    repos="$repos https://github.com/alice/Toooba"
    branch="https://github.com/alice/Toooba feature"
    checkout bluespec Toooba
    ok "workflow_dispatch on a $ref_type_case: pinned commit" pinned bluespec Toooba
    ok "workflow_dispatch on a $ref_type_case: no lookup" no_lookup
done

# ---------------
# The workflow files

: > "$log"
: > "$work/out"
grep -hE '^[[:space:]]*(-[[:space:]]+)?uses:' "$here"/*.yml |
    grep -vE 'uses:[[:space:]]+(\./|[^@[:space:]]+@[0-9a-f]{40}([[:space:]]|$))' > "$work/out"
ok "every action is named by a full commit id" [ ! -s "$work/out" ]

if [ "$failures" -ne 0 ]; then
    echo "$failures of $checks checks failed"
    exit 1
fi
echo "All $checks checks passed"
