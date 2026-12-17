#! /usr/bin/env bash
set -euo pipefail

export TMOUT=1

# -------------------------
# GIT

# Arguments: 1=commit hash, 2=describe string
genGITBuildVersion () {
    echo "module BuildVersion(buildVersion, buildVersionNum, buildVersionName) where" > BuildVersion.hs.new;

    echo >> BuildVersion.hs.new;
    echo "import Warmup ()" >> BuildVersion.hs.new;

    echo >> BuildVersion.hs.new;
    echo buildVersion :: String >> BuildVersion.hs.new;
    echo buildVersion = \"$1\" >> BuildVersion.hs.new;

    echo >> BuildVersion.hs.new;
    echo buildVersionNum :: Integer >> BuildVersion.hs.new;
    echo buildVersionNum = 0x$1 >> BuildVersion.hs.new;

    echo >> BuildVersion.hs.new;
    echo buildVersionName :: String >> BuildVersion.hs.new;
    echo buildVersionName = \"$2\" >> BuildVersion.hs.new;

    if test -f BuildVersion.hs; then
	if !(diff BuildVersion.hs BuildVersion.hs.new); then
            mv BuildVersion.hs.new BuildVersion.hs;
	else
            echo "BuildVersion.hs up-to-date";
            rm BuildVersion.hs.new;
	fi;
    else
	mv BuildVersion.hs.new BuildVersion.hs;
    fi;
}

# -------------------------

if ( test -f BuildVersion.hs ) && [ "$NOUPDATEBUILDVERSION" = 1 ] ; then
    # A kept file is a root module of the build like the generated one,
    # so it needs the same import (see update-warmup.sh).
    if ! grep -Eq '^import +(qualified +)?Warmup( |\(|$)' BuildVersion.hs ; then
        echo "BuildVersion.hs is kept (NOUPDATEBUILDVERSION=1) but does not import Warmup." >&2
        echo "Add this line after its module header:  import Warmup ()" >&2
        exit 1
    fi
    echo "BuildVersion.hs not modified"
else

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
	else

	    # Get the current commit hash
	    GITCOMMIT=`git show -s --format=%h HEAD`
	    if ! GITDESCR=`git describe --tags`; then
		GITDESCR="untagged-g${GITCOMMIT}"
	    fi

	fi
    fi
    genGITBuildVersion ${GITCOMMIT} ${GITDESCR}

fi

# -------------------------
