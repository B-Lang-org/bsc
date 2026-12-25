#! /usr/bin/env bash
# Run src/comp/make-ghc-pkg-info.sh (argument 1) with a stub in place of
# ghc-pkg and package registrations made up here.
set -euo pipefail

script=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The stub answers "field [--ipid] KEY FIELD --simple-output" from the files
# of $STUB_DB: one file per package, named by its id.
cat > "$tmp/ghc-pkg" <<'EOF'
#! /usr/bin/env bash
set -u
ipid=0; words=()
for a in "$@" ; do
    case "$a" in --ipid) ipid=1 ;; --simple-output) ;; *) words+=("$a") ;; esac
done
key=${words[1]}; field=${words[2]}; found=0; out=
for f in "$STUB_DB"/* ; do
    id=${f##*/}
    if [ $ipid = 1 ] ; then [ "$id" = "$key" ] || continue
    else [ "$(sed -n 's/^name: //p' "$f")" = "$key" ] || continue ; fi
    found=1
    if [ "$field" = id ] ; then v=$id ; else v=$(sed -n "s/^$field: //p" "$f") ; fi
    out="$out${out:+ }$v"
done
[ $found = 1 ] || { echo "ghc-pkg: cannot find package $key" >&2 ; exit 1 ; }
echo "$out"
EOF
chmod +x "$tmp/ghc-pkg"

# reg DB ID NAME VERSION LICENSE [DEPENDS...]
reg () {
    local db=$1 id=$2
    shift 2
    mkdir -p "$db"
    printf 'name: %s\nversion: %s\nlicense: %s\ncopyright: (c) %s\ndepends: %s\n' \
	"$1" "$2" "$3" "$1" "${*:4}" > "$db/$id"
}

# names DB ARGS...: the packages the script lists, in its order
names () {
    local db=$1
    shift
    GHCPKG="$tmp/ghc-pkg" STUB_DB="$db" bash "$script" "$@" |
	sed -n 's/^package: //p' | tr '\n' ' '
}

expect () {
    [ "$2" = "$3" ] || { echo "$1: expected '$3', got '$2'" ; exit 1 ; }
}

# Two ids that differ only in "-" and "_", an id with "+", an id that does
# not start with its package's name (a macOS store id), and a capital letter
# (the C locale puts it first).
db=$tmp/db
reg $db app-1.0-inplace     app      1.0     BSD-3-Clause dep-1.0-one dep-1.0_one plus-1.0+abc mtl-2.3.1-ab12 Cabal-3.16-zz
reg $db dep-1.0-one         dep      1.0     BSD-3-Clause
reg $db dep-1.0_one         dep      1.0     BSD-3-Clause leaf-2.0-x
reg $db leaf-2.0-x          leaf     2.0     BSD-2-Clause
reg $db plus-1.0+abc        plus     1.0     BSD-3-Clause
reg $db mtl-2.3.1-ab12      mtl      2.3.1   BSD-3-Clause ld-tm-1.1.0.4-1ff3
reg $db ld-tm-1.1.0.4-1ff3  old-time 1.1.0.4 BSD-3-Clause
reg $db Cabal-3.16-zz       Cabal    3.16    BSD-3-Clause

expect "dependencies alone" "$(names $db --deps-of app)" "Cabal dep dep leaf mtl old-time plus "
expect "the package too" "$(names $db app)" "Cabal app dep dep leaf mtl old-time plus "
expect "order in another locale" "$(LC_ALL=en_US.UTF-8 names $db app)" "Cabal app dep dep leaf mtl old-time plus "

if out=$(names $db --deps-of nosuch 2>&1) ; then
    echo "an unknown package was accepted: $out" ; exit 1
fi

reg $tmp/db-lic app-1.0-inplace app 1.0 BSD-3-Clause gpl-1.0-x
reg $tmp/db-lic gpl-1.0-x       gpl 1.0 GPL-3.0-only
if out=$(names $tmp/db-lic --deps-of app 2>&1) ; then
    echo "an unexpected license was accepted: $out" ; exit 1
fi

reg $tmp/db-id app-1.0-inplace app 1.0 BSD-3-Clause 'dep-1.0;x'
if out=$(names $tmp/db-id --deps-of app 2>&1) ; then
    echo "an id with ';' was accepted: $out" ; exit 1
fi
case "$out" in
    *"Unexpected character in package id"*) ;;
    *) echo "an id with ';' failed for another reason: $out" ; exit 1 ;;
esac

echo "make-ghc-pkg-info.sh: all fixture checks passed"
