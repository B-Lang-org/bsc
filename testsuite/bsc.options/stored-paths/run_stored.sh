#!/usr/bin/env sh
# A repeated absolute installation path would escape a byte comparison
# between builds, so the outputs also need a literal path check.
set -e

BSC=${BSC:-bsc}
BSDIR=${BLUESPECDIR:-$(cd "$(dirname "$(command -v "$BSC")")/../lib" && pwd)}
# A symlink can give the compiler and BLUESPECDIR different installation names.
BSDIR2=$(cd "$(dirname "$(command -v "$BSC")")/../lib" 2>/dev/null && pwd || echo "$BSDIR")
# bsc sees the physical directory even when PWD contains a symlink.
HERE=$(pwd -P)

rm -rf dirA dirB dirC
mkdir -p dirA dirB
for d in dirA dirB; do
    cp Foo.bsv Bar.bsv "$d"/
done

for d in dirA dirB; do
    (
        cd "$d"
        # An import carries its dependency's positions and content hash.
        $BSC -u Bar.bsv
        $BSC -sim -g mkFoo Foo.bsv
    ) > "$d.log" 2>&1
done

status=0
for f in Foo.bo Bar.bo mkFoo.ba; do
    if cmp -s dirA/"$f" dirB/"$f"; then
        echo "IDENTICAL $f"
    else
        echo "DIFFER $f"
        status=1
    fi
done

# A text-only search can miss paths in binary or non-UTF-8 data.
for f in dirA/Foo.bo dirA/Bar.bo dirA/mkFoo.ba; do
    if LC_ALL=C grep -qaF "$HERE/dirA" "$f"; then
        echo "RESIDUAL-PATH $f"
        status=1
    elif LC_ALL=C grep -qaF -e "$BSDIR" -e "$BSDIR2" "$f"; then
        echo "RESIDUAL-INSTALL-PATH $f"
        status=1
    else
        echo "CLEAN $f"
    fi
done

# A stale .ba would make the repeatability check pass without rebuilding.
rm -f dirA/mkFoo.ba
( cd dirA && $BSC -sim -g mkFoo Foo.bsv ) > dirA-rerun.log 2>&1
if cmp -s dirA/mkFoo.ba dirB/mkFoo.ba; then
    echo "REPEATABLE mkFoo.ba"
else
    echo "NOT-REPEATABLE mkFoo.ba"
    status=1
fi

# Absolute source names under the build directory must give the same bytes.
mkdir -p dirC
cp Foo.bsv Bar.bsv dirC/
(
    cd dirC
    $BSC -u "$(pwd -P)/Bar.bsv"
    $BSC -sim -g mkFoo "$(pwd -P)/Foo.bsv"
) > dirC.log 2>&1
for f in Foo.bo Bar.bo mkFoo.ba; do
    if cmp -s dirC/"$f" dirA/"$f"; then
        echo "IDENTICAL-ABS $f"
    else
        echo "DIFFER-ABS $f"
        status=1
    fi
done

# Absolute directory flags must not embed the build directory in the .ba.
for d in dirA dirB; do
    (
        cd "$d"
        mkdir -p out
        here=$(pwd -P)
        $BSC -sim -g mkFoo -bdir "$here/out" -simdir "$here/out" \
             -vdir "$here/out" -info-dir "$here/out" -p "$here/out:+" \
             Foo.bsv
    ) > "$d-flags.log" 2>&1
done
for f in Foo.bo mkFoo.ba; do
    if cmp -s dirA/out/"$f" dirB/out/"$f"; then
        echo "IDENTICAL-FLAGS $f"
    else
        echo "DIFFER-FLAGS $f"
        status=1
    fi
done

# A scheduling failure also has a .ba record whose bytes must be reproducible.
for d in dirA dirB; do
    cp Bad.bsv "$d"/
    ( cd "$d" && $BSC -sim -g mkBad Bad.bsv ) > "$d-bad.log" 2>&1 || true
done
if [ -s dirA/mkBad.ba ] && cmp -s dirA/mkBad.ba dirB/mkBad.ba; then
    echo "IDENTICAL-SCHEDERR mkBad.ba"
else
    echo "DIFFER-SCHEDERR mkBad.ba"
    status=1
fi

exit $status
