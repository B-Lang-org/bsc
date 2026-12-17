#!/usr/bin/env bash
# Tests for check_bin_format_tags.sh, run on throwaway repositories.

set -euo pipefail

SCRIPTDIR="$( cd "$( dirname "${BASH_SOURCE[0]}" )" &> /dev/null && pwd )"
CHECK=$SCRIPTDIR/check_bin_format_tags.sh

WORK=$(mktemp -d)
trap 'rm -rf "${WORK:?}"' EXIT

export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=test@example.org
export GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=test@example.org
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null
for var in $(git rev-parse --local-env-vars); do unset "$var"; done

failures=0
edits=0

tagfile() {
    case $1 in
        bo) echo src/comp/GenBin.hs ;;
        ba) echo src/comp/GenABin.hs ;;
    esac
}

header() {
    # $1 = tag
    echo "header = B.unpack \$ TE.encodeUtf8 \$ T.pack \"$1\""
}

new_repo() {
    # A repository whose one commit has both tags at ...-20260101-1
    cd "$WORK"
    rm -rf repo
    git init -q -b main repo
    cd repo
    mkdir -p src/comp
    local kind f
    for kind in bo ba; do
        { header "bsc-$kind-20260101-1"; printf -- '-- %s\n' 1 2 3 4 5; } \
            > "$(tagfile "$kind")"
    done
    for f in BinData Prim VModInfo ADumpScheduleInfo Verilog Flags; do
        echo "-- $f" > "src/comp/$f.hs"
    done
    commit "start"
}

set_tag() {
    # $1 = format kind, $2 = new tag
    local f
    f=$(tagfile "$1")
    { header "$2"; grep -v '^header = ' "$f"; } > "$f.new"
    mv "$f.new" "$f"
}

edit() {
    # $@ = modules to change, in a way that is not a tag change
    local m
    for m in "$@"; do
        edits=$((edits + 1))
        echo "-- edit $edits" >> "src/comp/$m.hs"
    done
}

commit() {
    # $1 = subject, the rest = trailers
    local msg=$1
    shift
    if [ $# -gt 0 ]; then
        msg="$msg"$'\n\n'"$(printf '%s\n' "$@")"
    fi
    git add -A
    git commit -q -m "$msg"
}

expect() {
    # $1 = test name, $2 = expected exit status,
    # $3 = text the output must contain (or ""), the rest = arguments
    local name=$1 want=$2 text=$3 out rc=0
    shift 3
    out=$("$CHECK" "$@" 2>&1) || rc=$?
    if [ "$rc" -eq "$want" ] && { [ -z "$text" ] || grep -qF -- "$text" <<< "$out"; }; then
        echo "passed: $name"
    else
        echo "FAILED: $name"
        echo "    expected status $want${text:+ and output containing: $text}"
        echo "    got status $rc and output:"
        sed 's/^/        /' <<< "$out"
        failures=$((failures + 1))
    fi
}

# ----- which files need which tag

new_repo; echo x > README; commit "docs"
expect "nothing relevant changed" 0 "bin-format tag gate: OK" HEAD~1 HEAD

new_repo; edit GenBin; set_tag bo bsc-bo-20260102-1; commit "format"
expect "GenBin.hs with a new .bo tag" 0 "ok: the .bo tag changed" HEAD~1 HEAD

new_repo; edit GenBin; commit "format"
expect "GenBin.hs with the same .bo tag" 1 "FAIL: the .bo format tag is still" HEAD~1 HEAD

new_repo; edit BinData; set_tag bo bsc-bo-20260102-1; commit "format"
expect "BinData.hs with only a new .bo tag" 1 "FAIL: the .ba format tag is still" HEAD~1 HEAD
set_tag ba bsc-ba-20260102-1; commit "the other tag"
expect "BinData.hs with both tags new" 0 "" HEAD~2 HEAD

new_repo; edit Prim; set_tag ba bsc-ba-20260102-1; commit "primitive"
expect "Prim.hs with only a new .ba tag" 1 "FAIL: the .bo format tag is still" HEAD~1 HEAD

for m in ADumpScheduleInfo Verilog Flags; do
    new_repo; edit "$m"; commit "change"
    expect "$m.hs with the same .ba tag" 1 "FAIL: the .ba format tag is still" HEAD~1 HEAD
    set_tag ba bsc-ba-20260102-1; commit "tag"
    expect "$m.hs with a new .ba tag only" 0 "" HEAD~2 HEAD
done

# ----- the trailer

new_repo; edit GenBin; commit "comments" "Bin-format: bo-unchanged"
echo x > README; commit "docs"
expect "trailer on the commit that makes the change" 0 "accepted via" HEAD~2 HEAD

new_repo; edit GenBin; commit "comments" "Bin-format: bo-unchanged"
edit GenBin; commit "a later change"
expect "trailer on an earlier commit only" 1 "a later change" HEAD~2 HEAD

new_repo; edit GenBin; git add -A
git commit -q -m "quoted" -m "Bin-format: bo-unchanged" -m "is the trailer to add."
expect "trailer text that is not a trailer" 1 "FAIL: the .bo format tag is still" HEAD~1 HEAD

new_repo; edit BinData; commit "comments" "Bin-format: bo-unchanged"
expect "trailer for one of two formats" 1 "FAIL: the .ba format tag is still" HEAD~1 HEAD

new_repo; edit BinData; commit "comments" "Bin-format: bo-unchanged" "Bin-format: ba-unchanged"
expect "trailers for both formats" 0 "" HEAD~1 HEAD

# ----- a target branch that has moved on

new_repo; git checkout -q -b pr
edit BinData; commit "format change without a tag change"
git checkout -q main
edit GenBin GenABin; set_tag bo bsc-bo-20260102-1; set_tag ba bsc-ba-20260102-1
commit "a format change on the target branch"
git checkout -q -b landing; git merge -q --no-ff -m "merge" pr > /dev/null
expect "target moved its tags: target tip to PR head" 1 "checking from their merge base" main pr
expect "target moved its tags: target tip to merge" 1 "is still 'bsc-bo-20260102-1'" main landing

new_repo; git checkout -q -b pr
edit GenBin; set_tag bo bsc-bo-20260102-1; commit "format change B"
git checkout -q main
edit BinData; set_tag bo bsc-bo-20260102-1; set_tag ba bsc-ba-20260102-1
commit "format change A"
git checkout -q -b landing; git merge -q --no-ff -m "merge" pr > /dev/null
expect "two changes chose the same tag: PR alone" 0 "" main pr
expect "two changes chose the same tag: merge" 1 "is still 'bsc-bo-20260102-1'" main landing

new_repo; git checkout -q -b pr
edit GenBin; set_tag bo bsc-bo-20260102-1; commit "a .bo format change"
git checkout -q main
edit GenABin; commit "comments on the target branch" "Bin-format: ba-unchanged"
git checkout -q -b landing; git merge -q --no-ff -m "merge" pr > /dev/null
expect "unrelated change on the target: PR head" 0 "" main pr
expect "unrelated change on the target: merge" 0 "ok: the .bo tag changed" main landing

# ----- tags that a reader cannot tell apart

new_repo; edit GenBin; set_tag bo bsc-bo-20260101-10; commit "format"
expect "tag that extends the previous one" 1 "earlier tag 'bsc-bo-20260101-1'" HEAD~1 HEAD

new_repo
edit GenBin; set_tag bo bsc-bo-20260101-2; commit "format"
edit GenBin; set_tag bo bsc-bo-20260101-5; commit "format"
edit GenBin; set_tag bo bsc-bo-20260101-26; commit "format"
expect "tag that extends an older one" 1 "earlier tag 'bsc-bo-20260101-2'" HEAD~1 HEAD
edit GenBin; set_tag bo bsc-bo-20260101-5; commit "format"
expect "tag that was used before" 1 "earlier tag 'bsc-bo-20260101-5'" HEAD~1 HEAD
edit GenBin; set_tag bo bsc-bo-2026; commit "format"
expect "tag that is a prefix of an older one" 1 "is equal to, a prefix of, or an" HEAD~1 HEAD

new_repo; git checkout -q -b side
edit GenBin; set_tag bo bsc-bo-20260101-2; commit "format on a branch"
git checkout -q main
edit GenBin; set_tag bo bsc-bo-20260101-3; commit "format"
git merge -q -s ours -m "merge, keeping the files of main" side > /dev/null
edit GenBin; set_tag bo bsc-bo-20260101-20; commit "format"
expect "tag that extends one used only on a merged branch" 1 \
    "earlier tag 'bsc-bo-20260101-2'" HEAD~1 HEAD

# ----- reading the tag

new_repo
{ echo "-- $(header bsc-bo-20250101-1)"; cat src/comp/GenBin.hs; } > GenBin.new
mv GenBin.new src/comp/GenBin.hs; commit "a commented-out header"
expect "commented-out header is not the tag" 1 "is still 'bsc-bo-20260101-1'" HEAD~1 HEAD

new_repo; edit GenBin; set_tag bo bsc-ba-20260102-1; commit "the wrong kind"
expect "tag of the other format" 2 "is not a .bo tag" HEAD~1 HEAD

new_repo; grep -v '^header = ' src/comp/GenBin.hs > GenBin.new
mv GenBin.new src/comp/GenBin.hs; commit "no header"
edit GenBin; set_tag bo bsc-bo-20260102-1; commit "header again"
expect "no tag at the base" 2 "expected exactly one" HEAD~1 HEAD
expect "no tag at the head" 2 "expected exactly one" HEAD~2 HEAD~1

new_repo; git rm -q src/comp/GenABin.hs; commit "before the format existed"
{ header bsc-ba-20260102-1; echo "-- new"; } > src/comp/GenABin.hs; commit "a new format"
expect "tag file that is new" 0 "ok: the .ba tag changed (no tag ->" HEAD~1 HEAD

# ----- arguments and the directory it is run from

new_repo; edit GenBin; commit "format"
expect "base that does not exist" 2 "cannot find a commit for <base>" \
    0000000000000000000000000000000000000000 HEAD
expect "head that does not exist" 2 "cannot find a commit for <head>" HEAD no-such-branch
expect "one argument" 2 "Usage:" HEAD
cd src/comp
expect "run from a subdirectory" 1 "FAIL: the .bo format tag is still" HEAD~1 HEAD

# ----- shared declarations and changes made only in a merge

for m in Prim VModInfo; do
    new_repo; edit "$m"; commit "change" "Bin-format: bo-unchanged"
    expect "$m.hs also affects .ba" 1 "FAIL: the .ba format tag is still" HEAD~1 HEAD
    edit "$m"; commit "change" "Bin-format: ba-unchanged"
    expect "$m.hs also affects .bo" 1 "FAIL: the .bo format tag is still" HEAD~1 HEAD
done

new_repo; git checkout -q -b pr
echo x > README; commit "docs"
git checkout -q main
git merge -q --no-commit --no-ff pr 2> /dev/null
edit GenBin; commit "change during merge" "Bin-format: bo-unchanged"
expect "merge alone changes a file" 1 "only from a merge" HEAD^1 HEAD

new_repo; edit GenBin; commit "first edit"
edit GenBin; commit "second edit" "Bin-format: bo-unchanged"
expect "trailer on a later commit only" 1 "first edit" HEAD~2 HEAD

new_repo; edit GenBin; commit "comments" $'Bin-format: bo-unchanged\n except for this change'
expect "a continued trailer has to match in full" 1 "FAIL: the .bo format tag is still" HEAD~1 HEAD

new_repo; edit GenBin; commit "edit without a trailer"
git restore --source=HEAD~1 src/comp/GenBin.hs
edit BinData; commit "revert one file" "Bin-format: bo-unchanged" "Bin-format: ba-unchanged"
expect "check all affected commits even when one file was restored" 1 "edit without a trailer" HEAD~2 HEAD

new_repo; edit Flags; commit "change on target"
expect "target-only edits" 0 "gate: OK" HEAD HEAD~1

# ----- malformed bindings and tag order

new_repo; set_tag bo bsc-bo-20251231-9; commit "earlier date"
expect "backwards date" 1 "must advance" HEAD~1 HEAD

new_repo; set_tag bo bsc-bo-20260101-9; commit "later revision"
set_tag bo bsc-bo-20260101-8; commit "earlier revision"
expect "backwards counter" 1 "must advance" HEAD~1 HEAD
set_tag bo bsc-bo-20260101-23; commit "wider counter"
expect "inconsistent counter width" 1 "same counter width" HEAD~1 HEAD
set_tag bo bsc-bo-20260102-10; commit "new date"
expect "new date can use wider counters" 0 "gate: OK" HEAD~2 HEAD

new_repo; set_tag bo ""; commit "empty header"
set_tag bo bsc-bo-20260102-1; commit "restore header"
expect "empty tag at head" 2 "expected exactly one" HEAD~2 HEAD~1
expect "empty tag at base" 2 "expected exactly one" HEAD~1 HEAD
echo 'header = T.pack "bsc-bo-20260102-2"' >> src/comp/GenBin.hs
commit "second header binding"
expect "two header bindings" 2 "expected exactly one" HEAD~1 HEAD

new_repo; set_tag bo bsc-bo-invalid; commit "bad date"
expect "invalid tag at head" 2 "expected bsc-bo-YYYYMMDD-N" HEAD~1 HEAD
set_tag bo bsc-bo-20260102-1; commit "correct date"
expect "invalid tag at base" 2 "expected bsc-bo-YYYYMMDD-N" HEAD~1 HEAD

new_repo; sed -i '1s/$/ -- T.pack "bsc-bo-20260102-2"/' src/comp/GenBin.hs
commit "example in trailing comment"
expect "trailing comment does not replace the tag" 1 "is still 'bsc-bo-20260101-1'" HEAD~1 HEAD

# ----- git failures

new_repo; edit GenBin; commit "change"
expect "empty base argument" 2 "Usage:" "" HEAD
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=diff.algorithm GIT_CONFIG_VALUE_0=invalid \
    expect "git diff failed" 2 "cannot compare" HEAD~1 HEAD
git clone -q --depth=2 "file://$PWD" "$WORK/shallow"
cd "$WORK/shallow"
expect "shallow history" 2 "requires the full history" HEAD~1 HEAD

if [ "$failures" -ne 0 ]; then
    echo "$failures test(s) failed"
    exit 1
fi
echo "all tests passed"
