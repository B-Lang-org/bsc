#! /usr/bin/env bash
set -euo pipefail

# --deps-of: start from the named packages' dependencies and leave the
# packages themselves out (the in-place library is not a third-party package).
DEPS_OF=0
if [ "${1:-}" = "--deps-of" ] ; then
    DEPS_OF=1
    shift
fi
PACKAGES=$@
# GHCPKG names the ghc-pkg to query; unset, it is the one on PATH.
GHCPKG=${GHCPKG:-ghc-pkg}

# Under "cabal exec", GHC_ENVIRONMENT names the build's package environment
# file. Ask exactly the databases of that file, and take a named package
# from its package-id lines: the user's database, or the in-place database
# after a version change, can hold another package of the same name.
GHCPKG_DBS=()
ENV_IDS=
if [ -n "${GHC_ENVIRONMENT:-}" ] && [ -z "${GHC_PACKAGE_PATH:-}" ] ; then
    envdir=$(cd "$(dirname "$GHC_ENVIRONMENT")" && pwd)
    GHCPKG_DBS=(--global --user)
    while read -r key value ; do
	case "$key" in
	    clear-package-db) GHCPKG_DBS=() ;;
	    global-package-db) GHCPKG_DBS+=(--global) ;;
	    user-package-db) GHCPKG_DBS+=(--user) ;;
	    package-db)
		# a relative path is relative to the file's directory
		case "$value" in /*) ;; *) value=$envdir/$value ;; esac
		GHCPKG_DBS+=("--package-db=$value")
		;;
	    package-id) ENV_IDS="$ENV_IDS $value" ;;
	esac
    done < "$GHC_ENVIRONMENT"
fi
ghcpkg () {
    "${GHCPKG}" ${GHCPKG_DBS[@]+"${GHCPKG_DBS[@]}"} "$@"
}

# ===========================================================================

# Implement associative arrays, in case the shell is not bash 4+

## ainit STEM
## Declare an empty associative array named STEM.
ainit () {
  eval "__aa__${1}=' '"
}

## akeys STEM
## List the keys in the associatve array named STEM.
akeys () {
  eval "echo \"\$__aa__${1}\""
}

## aget STEM KEY VAR
## Set VAR to the value of KEY in the associative array named STEM.
## If KEY is not present, unset VAR.
aget () {
  eval "unset $3
        case \$__aa__${1} in
          *\" $2 \"*) $3=\$__aa__${1}__$2;;
        esac"
}

## aset STEM KEY VALUE
## Set KEY to VALUE in the associative array named STEM.
aset () {
  eval "__aa__${1}__${2}=\$3
        case \$__aa__${1} in
          *\" $2 \"*) :;;
          *) __aa__${1}=\"\${__aa__${1}}$2 \";;
        esac"
}

# ===========================================================================

ainit arr_name
ainit arr_ver
ainit arr_lic
ainit arr_copyr

# Horizontal delimiter between packages in the output
#
DELIM='-------------------------'

# Function to add a package to the database and follow its dependencies.
# The argument is an installed package id, as listed in 'depends'.  Every
# field is looked up by id rather than by name-version, because the id is
# not always derived from the name: on macOS, cabal-install drops the
# vowels from the package name when it forms a store id (old-locale is
# ld-lcl-1.0.0.7-1ff3ddac), so the name has to come from the 'name' field.
#
add_pkg() {
    local PKG_ID=$1
    local PKG_NAME
    local PKG_KEY
    local PKG_VER
    local PKG_LIC
    local PKG_COPYR
    local PKG_DEPS

    #echo "Looking up $1"

    # Different installed versions or instances can have different
    # dependencies, so the key is the id, spelled as part of a shell variable
    # name: "_" is doubled, and ".", "-" and "+" become "_d", "_h" and "_p".
    case "${PKG_ID}" in
	*[!A-Za-z0-9._+-]*)
	    echo "Unexpected character in package id ${PKG_ID}" >&2
	    exit 1
	    ;;
    esac
    PKG_KEY=${PKG_ID//_/__}
    PKG_KEY=${PKG_KEY//./_d}
    PKG_KEY=${PKG_KEY//-/_h}
    PKG_KEY=${PKG_KEY//+/_p}

    aget arr_name "${PKG_KEY}" i_name
    if [ -z ${i_name+x} ] ; then
	PKG_NAME=`ghcpkg field --ipid ${PKG_ID} name --simple-output`
	PKG_VER=`ghcpkg field --ipid ${PKG_ID} version --simple-output`
	PKG_LIC=`ghcpkg field --ipid ${PKG_ID} license --simple-output`
	PKG_COPYR=`ghcpkg field --ipid ${PKG_ID} copyright --simple-output`
	PKG_DEPS=`ghcpkg field --ipid ${PKG_ID} depends --simple-output`

	if [ "${PKG_LIC}" != "BSD-3-Clause" ] ; then
	    if [ "${PKG_LIC}" != "BSD-2-Clause" ] ; then
		echo "Unexpected license for ${PKG_ID}: ${PKG_LIC}"
		exit 1
	    fi
	fi

	aset arr_name ${PKG_KEY} "${PKG_NAME}"
	aset arr_ver ${PKG_KEY} "${PKG_VER}"
	aset arr_lic ${PKG_KEY} "${PKG_LIC}"
	aset arr_copyr ${PKG_KEY} "${PKG_COPYR}"

	for dep in ${PKG_DEPS}
	do
	    #echo "Following dep: $dep"
	    add_pkg "${dep}"
	done
    fi
}

# Add the packages from the command line (and their dependencies), or with
# --deps-of their dependencies alone. These are package names, so resolve
# each to its id first; a name no database knows is an error, not an empty
# list.
for i in ${PACKAGES}
do
    ids=`ghcpkg field $i id --simple-output` || { echo "Package ${i} not found by ${GHCPKG}" >&2; exit 1; }
    if [ -n "${ENV_IDS}" ] ; then
	env_ids=
	for id in ${ids}
	do
	    case " ${ENV_IDS} " in *" ${id} "*) env_ids="${env_ids} ${id}" ;; esac
	done
	ids=${env_ids}
	[ -n "${ids}" ] || { echo "Package ${i} is not in ${GHC_ENVIRONMENT}" >&2; exit 1; }
    fi
    for id in ${ids}
    do
	if [ "${DEPS_OF}" = 1 ] ; then
	    deps=`ghcpkg field --ipid ${id} depends --simple-output`
	    for dep in ${deps}
	    do
		add_pkg "${dep}"
	    done
	else
	    add_pkg "${id}"
	fi
    done
done

# Generate the output, starting with a delimiter
echo $DELIM

# For each package in the database, ordered by name, then version, then id,
# in the C locale: an id need not start with the package's name (see
# add_pkg), and the order should not follow the builder's locale.
sorted_keys=$(
    for i in $(akeys arr_name)
    do
	aget arr_name $i pkg
	aget arr_ver $i i_ver
	echo "${pkg} ${i_ver} $i"
    done | LC_ALL=C sort | cut -d' ' -f3)
for i in ${sorted_keys}
do
    aget arr_name $i pkg
    aget arr_ver $i i_ver
    aget arr_lic $i i_lic
    aget arr_copyr $i i_copyr

    echo
    echo "package: $pkg"
    echo "version: ${i_ver}"
    echo "license: ${i_lic}"
    if [[ -n "${i_copyr}" ]]; then
	echo "copyright: ${i_copyr}"
    fi
    echo
    echo $DELIM
done

# Done
exit 0
