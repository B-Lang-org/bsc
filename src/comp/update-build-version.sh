#! /usr/bin/env bash
set -euo pipefail

export TMOUT=1

# Inputs from the environment, exported by src/comp/Makefile (SetupHooks.hs
# and src/bluesim/Makefile call this script with that environment).
NOGIT=${NOGIT:-0}
NOUPDATEBUILDVERSION=${NOUPDATEBUILDVERSION:-0}

# -------------------------
# GIT

# Always inspect this source tree, even when called from another directory or
# with GIT_* environment variables set by a parent Git hook.
root=$(cd "$(dirname "$0")/../.." && pwd)
versionFile="$root/src/comp/BuildVersion.hs"
repoGit () (
    unset $(git rev-parse --local-env-vars)
    git --git-dir="$root/.git" --work-tree="$root" "$@"
)

writeIfChanged () {
    mkdir -p "$(dirname "$1")"
    cat > "$1.tmp"
    if cmp -s "$1.tmp" "$1"; then
        rm -f "$1.tmp"
    else
        mv "$1.tmp" "$1"
    fi
}

# Arguments: 1=output directory, 2=commit hash, 3=describe string
genGITBuildVersion () {
    writeIfChanged "$1/BuildVersion.hs" <<EOF
module BuildVersion(buildVersion, buildVersionNum, buildVersionName) where

import Warmup ()

buildVersion :: String
buildVersion = "$2"

buildVersionNum :: Integer
buildVersionNum = 0x$2

buildVersionName :: String
buildVersionName = "$3"
EOF
}

# True when this tree can name its own version: NOGIT=1 asks for the null
# one, an exported archive carries substituted values, a repository is asked.
haveVersionSource () {
    [ "$NOGIT" = 1 ] || [[ '$Format:%%$' == "%" ]] || [ -e "$root/.git" ]
}

# Refresh one canonical snapshot per invocation. An existing file is kept
# verbatim when it is frozen (NOUPDATEBUILDVERSION=1), and when the tree has
# no version source: an unpacked source distribution keeps the file it has.
updateVersion () {
    if [ "$versionUpdated" = 0 ]; then
        if [ ! -f "$versionFile" ] || { [ "$NOUPDATEBUILDVERSION" != 1 ] && haveVersionSource; }; then
            getGITVersion
            genGITBuildVersion "$(dirname "$versionFile")" "$GITCOMMIT" "$GITDESCR"
        elif ! grep -Eq '^import +(qualified +)?Warmup( |\(|$)' "$versionFile"; then
            # A kept file is a root module of the library like the generated
            # one, so it needs the same import (doc/cabal.md, section 4).
            echo "$versionFile is kept but does not import Warmup." >&2
            echo "Add this line after its module header:  import Warmup ()" >&2
            exit 1
        fi
        versionUpdated=1
    fi
}

writeModule () {
    updateVersion
    writeIfChanged "$1/BuildVersion.hs" < "$versionFile"
}

printVersionName () {
    if [ -f "$versionFile" ]; then
        if ! version=$(grep -E '^buildVersionName = ' "$versionFile"); then
            echo "Failed to find version information in $versionFile" >&2
            exit 1
        fi
        printf '%s\n' "$version" | cut -d'"' -f2
    else
        getGITVersion
        echo "$GITDESCR"
    fi
}

# Set GITCOMMIT and GITDESCR from NOGIT=1, git-archive export-subst
# (.gitattributes), or the Git repository.
getGITVersion () {
    if [ "$NOGIT" = 1 ] ; then
	GITCOMMIT="0000000"
	GITDESCR="no-git"
    else

	# If the source was exported (via 'git archive')
	if [[ '$Format:%%$' == "%" ]]; then
	    GITCOMMIT='$Format:%h$'
	    if [[ '$Format:%D$' =~ tag:\ ([^ ]+) ]]; then
		GITDESCR="${BASH_REMATCH[1]}"
	    else
		GITDESCR="archive-g${GITCOMMIT}"
	    fi
	elif [ ! -e "$root/.git" ]; then

	    # A tree without a repository, such as an unpacked sdist
	    echo "No Git repository in $root: using the version name no-git (NOGIT=1 does this silently)" >&2
	    GITCOMMIT="0000000"
	    GITDESCR="no-git"
	else

	    # Get the current commit hash
	    GITCOMMIT=`repoGit show -s --format=%h HEAD`
	    if ! GITDESCR=`repoGit describe --tags`; then
		GITDESCR="untagged-g${GITCOMMIT}"
	    fi

	fi
    fi
}

# -------------------------

usage () { echo "usage: $0 [--module DIR] [--name]" >&2; exit 2; }
[ $# -gt 0 ] || usage
versionUpdated=0
while [ $# -gt 0 ]; do
    case "$1" in
        --module) [ $# -ge 2 ] || usage; writeModule "$2"; shift 2 ;;
        --name) printVersionName; shift ;;
        *) usage ;;
    esac
done

# -------------------------
