#!/usr/bin/env bash
# Tests util/check-reproducible-build.sh on small made-up checkouts. The compiler, cabal and make are stand-ins
# written here, so the test needs git and a shell only, uses no network and ends in about three minutes.
# usage: util/check-reproducible-build-test.sh [SCRIPT]     (default: the script beside this file)
set -u
SCRIPT="${1:-$(cd "$(dirname "$0")" && pwd -P)/check-reproducible-build.sh}"
[ -f "$SCRIPT" ] || { echo "no script $SCRIPT" >&2; exit 2; }
T="$(mktemp -d "${TMPDIR:-/tmp}/crb-test.XXXXXX")" || exit 2
T="$(cd "$T" && pwd -P)"
trap 'rm -rf "$T"' EXIT
# A round that cannot put a file back keeps what it saved, under $TMPDIR; here that is removed with $T.
export TMPDIR="$T"
REAL_GIT="$(command -v git)" || { echo "git not found" >&2; exit 2; }
REAL_CP="$(command -v cp)"; REAL_LS="$(command -v ls)"; REAL_CAT="$(command -v cat)"; REAL_SHA256SUM="$(command -v sha256sum || true)"
export REAL_GIT REAL_CP REAL_LS REAL_CAT REAL_SHA256SUM FAKE_LOG="$T/calls.log" FAKE_PIDS="$T/pids" FAKE_CUT="$T/cut" FAKE_BUSY="$T/busy"
unset GHC CABAL PREFIX BUILDDIR BSC_BUILD CABAL_PROJECT REBUILD_STEPS BUILD_CMD REUSE_WORK LEGS REPRO_JOBS KEEP_LEGS OUT HASH_JOBS
fails=0; count=0
ok() { count=$((count + 1)); echo "ok   $*"; }
bad() { count=$((count + 1)); fails=$((fails + 1)); echo "FAIL $*"; sed 's/^/     | /' "$T/out" 2>/dev/null | tail -4; }
# expect STATUS DESCRIPTION COMMAND...: the command must end with STATUS (`fail`: any status but 0)
expect() {
  local want="$1" what="$2" rc=0; shift 2
  "$@" > "$T/out" 2>&1 || rc=$?
  if [ "$want" = fail ]; then [ $rc -ne 0 ] && [ $rc -ne 124 ] || { bad "$what (exit $rc)"; return 1; }
  else [ "$rc" = "$want" ] || { bad "$what (exit $rc, expected $want)"; return 1; }; fi
  ok "$what"
}
holds() { if grep -Eq -- "$2" "$3"; then ok "$1"; else bad "$1 (no line matches $2)"; fi; }
lacks() { if grep -Eq -- "$2" "$3"; then bad "$1 (a line matches $2)"; else ok "$1"; fi; }
limited() {  # SECONDS COMMAND...: the command's exit code, or 124 when it is stopped after SECONDS
  local s="$1" pid w rc=0; shift
  "$@" & pid=$!
  ( sleep "$s"; kill -TERM "$pid" 2>/dev/null ) > /dev/null 2>&1 & w=$!
  wait "$pid" || rc=$?
  if kill "$w" 2>/dev/null; then wait "$w" 2>/dev/null; else rc=124; fi
  return $rc
}

# --- the stand-ins ---------------------------------------------------------------------------------------------
mkdir -p "$T/bin"
cat > "$T/bin/fakebuild" <<'FAKE'
#!/usr/bin/env bash
# The made-up build: one object and one interface per src/**/*.hs of the checkout, the programs of bsc.cabal, and
# an install below $PREFIX (default ./inst), as the makefile's `PREFIX ?=` gives it.
set -eu
while [ ! -f bsc.cabal ]; do cd ..; [ "$PWD" != / ] || exit 9; done
prefix="${PREFIX:-$PWD/inst}"; b=dist-newstyle/build/x
mkdir -p "$b/bin" "$b/obj" "$b/autogen"
echo '/* package base-4.20 */' > "$b/autogen/cabal_macros.h"
find src -name '*.hs' | LC_ALL=C sort | while IFS= read -r f; do
  m="$(basename "$f" .hs)"; sum="$(cksum < "$f")"
  [ ! -f "$b/obj/$m.src" ] || [ "$(cat "$b/obj/$m.src")" != "$sum" ] || continue
  [ -z "${FAKE_NO_COMPILE:-}" ] || continue
  again=""; [ -z "${FAKE_STICKY:-}" ] || [ ! -f "$b/obj/$m.src" ] || again="compiled again"
  # FAKE_MIXED_STICKY: an optimised module that is not the same once it is compiled together with an -O0 module.
  [ -z "${FAKE_MIXED_STICKY:-}" ] || [ "$m" != TclParseUtils ] || ! grep -q -F -e 'OPTIONS_GHC -O0' src/comp/Parser/Classic/CParser.hs || again="$RANDOM$RANDOM"
  { grep -v -F -e '-- determinism-check marker' "$f" || true; echo "$again"; } > "$b/obj/$m.o"
  case "${FAKE_GHC_VERSION:-9.14.1}" in 9.[0-9].*|9.1[0-2].*) flags="  flag hash: $PWD";; *) flags="  flags: fingerprint: $PWD";; esac
  { echo "  interface hash: $RANDOM$RANDOM"; echo "$flags"; echo "source: $sum"; cat "$b/obj/$m.o"; } > "$b/obj/$m.hi"
  echo "$sum" > "$b/obj/$m.src"
done
cat "$b"/obj/*.o > "$b/obj/libbsc.a"
[ -n "${FAKE_NO_SHARED:-}" ] || cp "$b/obj/libbsc.a" "$b/obj/libbsc.so"
for e in $(awk '/^executable[ \t]/ {print $2}' bsc.cabal); do
  [ "$e" = "${FAKE_NO_PROGRAM:-}" ] || { { echo "program $e"; cksum < "$b/obj/libbsc.a"; } > "$b/bin/$e"; chmod 755 "$b/bin/$e"; }
done
[ -z "${FAKE_NO_ARCHIVE:-}" ] || rm "$b/obj/libbsc.a"
lib="$prefix/lib"
mkdir -p "$prefix/bin/core" "$prefix/bluehs/bin" "$prefix/bluehs/store/pkg" "$lib/Libraries" "$lib/Bluesim" "$lib/VPI" "$lib/SAT" \
  "$lib/Verilog" "$lib/Verilog.Quartus" "$lib/Verilog.Vivado" "$lib/Verilator" "$lib/exec" "$lib/tcllib/bluespec"
cp "$b/bin/bsc" "$prefix/bin/core/bsc"; printf '#!/bin/sh\necho made-up bsc\n' > "$prefix/bin/bsc"; chmod 755 "$prefix/bin/bsc"
ln -sf core/bsc "$prefix/bin/bsc-link"
# As the real install: the other programs of bsc.cabal, both Bluesim archives, a header beside the VPI library,
# each solver under its soname with its link name beside it, and a file in each of the other directories.
for e in $(awk '/^executable[ \t]/ {print $2}' bsc.cabal); do [ "$e" = bsc ] || [ ! -f "$b/bin/$e" ] || cp "$b/bin/$e" "$prefix/bin/$e"; done
echo bo > "$lib/Libraries/Prelude.bo"; echo a > "$lib/Bluesim/libbskernel.a"; echo a > "$lib/Bluesim/libbsprim.a"
echo so > "$lib/VPI/libbdpi.so"; echo h > "$lib/VPI/bdpi.h"
for e in libstp.so.1 libyices.so.2.6; do echo so > "$lib/SAT/$e"; ln -sf "$e" "$lib/SAT/${e%.so.*}.so"; done
for e in Verilog/RegUN.v Verilog.Quartus/BRAM1.v Verilog.Vivado/BRAM1.v Verilator/sim_main.cpp exec/bsc_build_vsim_iverilog tcllib/bluespec/tclIndex; do
  echo made-up > "$lib/$e"
done
# FAKE_NO_INSTALLED="LEG:PATH ...": the install of the checkout named LEG is without PATH.
for e in ${FAKE_NO_INSTALLED:-}; do [ "${e%%:*}" != "$(basename "$PWD")" ] || rm -rf "${prefix:?}/${e#*:}"; done
# FAKE_STAMP_INSTALLED: an installed archive that is not the same from one build to the next.
[ -z "${FAKE_STAMP_INSTALLED:-}" ] || echo "$RANDOM$RANDOM" >> "$lib/Bluesim/libbsprim.a"
[ -n "${FAKE_NO_LAUNCHER:-}" ] || { printf '#!/bin/sh\n' > "$prefix/bluehs/bin/bluehs"; chmod 755 "$prefix/bluehs/bin/bluehs"; }
# FAKE_FOREIGN_STORE: a store that holds an interface of another package and none of the library.
[ -z "${FAKE_FOREIGN_STORE:-}" ] || { mkdir -p "$prefix/bluehs/store/dep"; cp "$b/obj/IOUtil.hi" "$prefix/bluehs/store/dep/Dep.hi"; exit 0; }
# FAKE_STALE_STORE: an install that does not bring a store that exists up to date.
[ -n "${FAKE_STALE_STORE:-}" ] && [ -f "$prefix/bluehs/store/pkg/IOUtil.hi" ] || cp "$b"/obj/*.hi "$prefix/bluehs/store/pkg/"
# FAKE_EDIT_DROPS_STORE: an install that leaves out the interface of a module while its source holds the marker.
[ -z "${FAKE_EDIT_DROPS_STORE:-}" ] || ! grep -q -F -e '-- determinism-check marker' src/comp/Libs/IOUtil.hs || rm -f "$prefix/bluehs/store/pkg/IOUtil.hi"
FAKE
cat > "$T/bin/make" <<'FAKE'
#!/usr/bin/env bash
echo "make $* | REUSE_WORK=${REUSE_WORK-} PREFIX=${PREFIX-} BUILDDIR=${BUILDDIR-} cwd=$PWD local=$(tr '\n' ';' < cabal.project.local 2>/dev/null)" >> "$FAKE_LOG"
case "$PWD" in */legs/"${FAKE_FAIL_LEG:-none}"|*/legs/"${FAKE_FAIL_LEG:-none}"/*) echo "made-up build failure"; exit 1;; esac
if [ -n "${FAKE_SLEEP:-}" ]; then
  # FAKE_SLOW_STOP=N: a build that takes N seconds to end and writes into its checkout before it does.
  [ -z "${FAKE_SLOW_STOP:-}" ] || trap 'sleep "$FAKE_SLOW_STOP"; mkdir -p "$PWD/late"; exit 143' TERM
  sleep "$FAKE_SLEEP" & echo "$$ $!" >> "$FAKE_PIDS"; wait
fi
if [ -n "${FAKE_MOVE_HEAD:-}" ] && [ ! -e "$FAKE_MOVE_HEAD/moved" ]; then
  : > "$FAKE_MOVE_HEAD/moved"; echo "-- later commit" >> "$FAKE_MOVE_HEAD/src/comp/GenABin.hs"
  "$REAL_GIT" -C "$FAKE_MOVE_HEAD" -c user.name=test -c user.email=test commit -q -a -m later
fi
exec fakebuild
FAKE
cat > "$T/bin/cabal" <<'FAKE'
#!/usr/bin/env bash
echo "cabal $*" >> "$FAKE_LOG"
[ "${FAKE_CABAL_FAIL:-}" != "$(basename "$0")" ] || { echo "made-up cabal failure" >&2; exit 1; }
[ "$1" != --quiet ] || shift
case "$1" in
  --numeric-version) echo 3.16.1.0;;
  list-bin) echo "$(pwd -P)/dist-newstyle/build/x/bin/${*: -1}" | sed 's|bsc:exe:||';;
  build) echo "cabal build: LIBRARY_PATH=${LIBRARY_PATH-}" >> "$FAKE_LOG"; exec fakebuild;;
esac
FAKE
cat > "$T/bin/ghc" <<'FAKE'
#!/usr/bin/env bash
case "$1" in
  --numeric-version) echo "${FAKE_GHC_VERSION:-9.14.1}";;
  # FAKE_IFACE=fail|empty: a --show-iface that fails, or that prints nothing.
  *) case "${FAKE_IFACE:-}" in fail) echo "made-up interface failure" >&2; exit 1;; empty) exit 0;; esac; cat "${*: -1}";;
esac
FAKE
cat > "$T/bin/git" <<'FAKE'
#!/usr/bin/env bash
case " $* " in *" submodule update "*) case "$*" in */legs/"${FAKE_FAIL_CHECKOUT:-none}"\ *) echo "made-up checkout failure" >&2; exit 1;; esac;; esac
# A removal that is cut short, once: the leg's .git file is gone and the rest of the checkout is still there.
case " $* " in *" worktree remove "*) case "$*" in */legs/"${FAKE_CUT_REMOVE:-none}")
  [ -e "$FAKE_CUT" ] || { rm -f "${*: -1}/.git"; : > "$FAKE_CUT"; sleep 30; exit 1; };; esac;; esac
# Two `git worktree` commands at the same moment are recorded: git itself can fail then.
case " $* " in *" worktree add "*|*" worktree remove "*)
  if mkdir "$FAKE_BUSY" 2> /dev/null; then sleep "${FAKE_WORKTREE_SLEEP:-0}"; "$REAL_GIT" "$@"; rc=$?; rmdir "$FAKE_BUSY"; exit $rc; fi
  echo "overlap: git $*" >> "$FAKE_LOG";; esac
exec "$REAL_GIT" "$@"
FAKE
cat > "$T/bin/cp" <<'FAKE'
#!/usr/bin/env bash
"$REAL_CP" "$@" || exit
# FAKE_SAVE_DURING_COPY: a change that is saved to $MIXED_O0 while the round saves a later file.
case "${FAKE_SAVE_DURING_COPY:+${*: -1}}" in */orig/src/comp/SignalNaming.hs) echo "-- mine" >> src/comp/Parser/Classic/CParser.hs;; esac
exit 0
FAKE
cat > "$T/bin/ar" <<'FAKE'
#!/usr/bin/env bash
# FAKE_BSD_AR: an ar without a version option, as on macOS.
[ -z "${FAKE_BSD_AR:-}" ] || { echo "usage: ar -d [-TLsv] archive file ..." >&2; exit 1; }
echo "made-up ar 1.0"
FAKE
cat > "$T/bin/sha256sum" <<'FAKE'
#!/usr/bin/env bash
# FAKE_DIGEST_FAIL: no digest of a file that is the standard input, which is how a program is hashed.
[ -z "${FAKE_DIGEST_FAIL:-}" ] || [ $# -ne 0 ] || [ ! -f /dev/stdin ] || { echo "made-up digest failure" >&2; exit 1; }
if [ -n "$REAL_SHA256SUM" ]; then exec "$REAL_SHA256SUM" "$@"; else exec shasum -a 256 "$@"; fi
FAKE
cat > "$T/bin/ls" <<'FAKE'
#!/usr/bin/env bash
"$REAL_LS" "$@"; rc=$?
# FAKE_TAKEN: another run that takes the results directory just after this run has found it empty.
case "${FAKE_TAKEN:+$1}" in -A) [ -e "$2/legs" ] || { mkdir -p "$2/legs/c-j1"; echo theirs > "$2/legs/c-j1/sentinel"; };; esac
exit $rc
FAKE
cat > "$T/bin/cat" <<'FAKE'
#!/usr/bin/env bash
# FAKE_CGROUP_MAX: a cgroup v2 memory limit, in bytes.
[ "${1-}" != /sys/fs/cgroup/memory.max ] || [ -z "${FAKE_CGROUP_MAX:-}" ] || { echo "$FAKE_CGROUP_MAX"; exit 0; }
exec "$REAL_CAT" "$@"
FAKE
cp "$T/bin/cabal" "$T/bin/cabal-other"; cp "$T/bin/ghc" "$T/bin/ghc-other"
chmod 755 "$T/bin"/*
PATH="$T/bin:$PATH"

SOURCES="src/comp/Libs/IOUtil.hs src/comp/Parser/Classic/CParser.hs src/comp/TclParseUtils.hs src/comp/SignalNaming.hs src/comp/GenABin.hs src/comp/TclUtils.hs"
mkrepo() {  # DIR: a committed checkout with the script, a two-program bsc.cabal and the modules the round edits
  local f
  mkdir -p "$1/util" "$1/src/comp/Libs" "$1/src/comp/Parser/Classic"
  cp "$SCRIPT" "$1/util/check-reproducible-build.sh"; chmod 755 "$1/util/check-reproducible-build.sh"
  printf 'name: bsc\nexecutable bsc\n  main-is: bsc.hs\nexecutable bluetcl\n  main-is: bluetcl.hs\n' > "$1/bsc.cabal"
  for f in $SOURCES; do printf 'module %s where\n' "$(basename "$f" .hs)" > "$1/$f"; done
  printf '/inst/\n/dist-newstyle/\n/results*/\n*.sha256\n*.toolchain\n*.log\n' > "$1/.gitignore"
  "$REAL_GIT" -C "$1" init -q && "$REAL_GIT" -C "$1" add -A \
    && "$REAL_GIT" -C "$1" -c user.name=test -c user.email=test commit -q -m first
}
crb() { (cd "$R" && "$@"); }   # run a command in the checkout $R

# --- hash ------------------------------------------------------------------------------------------------------
R="$T/r1"; mkrepo "$R"; crb fakebuild
S=util/check-reproducible-build.sh
expect 0 "hash: a built checkout" crb $S hash "$T/a.sha256" inst/bluehs
holds "hash: both programs of bsc.cabal are in the list" '  dist-newstyle/build/x/bin/bluetcl$' "$T/a.sha256"
lacks "hash: no absolute path in the list" "  /" "$T/a.sha256"
expect 0 "hash: DIR with ./ and a trailing slash" crb $S hash "$T/b.sha256" ./inst/bluehs/
expect 0 "hash: ... gives the same list" cmp "$T/a.sha256" "$T/b.sha256"
mkdir -p "$T/elsewhere"
expect 0 "hash: relative arguments from another directory" sh -c "cd '$T/elsewhere' && '$R/$S' hash c.sha256 ../r1/inst/bluehs"
expect 0 "hash: ... the list is written there and is the same" cmp "$T/a.sha256" "$T/elsewhere/c.sha256"
expect fail "hash: a DIR outside the checkout is refused" crb $S hash "$T/e.sha256" "$T/elsewhere"
# A call that is refused for its arguments has written nothing: the files of an earlier hash stay.
cp "$T/a.sha256" "$T/e.sha256"; cp "$T/a.toolchain" "$T/e.toolchain"
expect fail "hash: a DIR that does not exist is refused" crb $S hash "$T/e.sha256" inst/no-such-dir
expect 0 "hash: ... and the list and record of an earlier hash are kept" sh -c "cmp '$T/a.sha256' '$T/e.sha256' && cmp '$T/a.toolchain' '$T/e.toolchain'"
rm "$T/e.sha256" "$T/e.toolchain"
expect 0 "hash: a directory without store interfaces" crb $S hash "$T/d.sha256" inst/lib
lacks "hash: ... no line for an empty file name" '  -?$' "$T/d.sha256"
expect fail "hash: cabal list-bin fails" crb env FAKE_CABAL_FAIL=cabal $S hash "$T/e.sha256" inst/bluehs
rm "$R/dist-newstyle/build/x/bin/bluetcl"
expect fail "hash: a program of bsc.cabal is not built" crb $S hash "$T/e.sha256" inst/bluehs
crb fakebuild
expect fail "hash: a digest that fails for a program" crb env FAKE_DIGEST_FAIL=1 $S hash "$T/e.sha256" inst/bluehs
expect 1 "hash: ... leaves no list" test -e "$T/e.sha256"
# A hash that fails once it has started leaves no list of its name, also where an earlier hash had written one.
cp "$T/a.sha256" "$T/e.sha256"; cp "$T/a.toolchain" "$T/e.toolchain"
expect fail "hash: ghc --show-iface fails" crb env FAKE_IFACE=fail $S hash "$T/e.sha256" inst/bluehs
expect 0 "hash: ... the earlier list and record of that name are removed" sh -c "[ ! -e '$T/e.sha256' ] && [ ! -e '$T/e.toolchain' ]"
expect fail "hash: ghc --show-iface prints nothing" crb env FAKE_IFACE=empty $S hash "$T/e.sha256" inst/bluehs
expect 1 "hash: ... leaves no list" test -e "$T/e.sha256"
mkrepo "$T/r0"
expect fail "hash: a checkout that is not built" sh -c "cd '$T/r0' && $S hash '$T/e.sha256'"
expect 1 "hash: ... leaves no list" test -e "$T/e.sha256"
: > "$FAKE_LOG"
expect 0 "hash: \$GHC and \$CABAL name the tools" crb env GHC=ghc-other CABAL=cabal-other FAKE_CABAL_FAIL=cabal $S hash "$T/f.sha256" inst/bluehs
holds "hash: ... list-bin is asked with the compiler of the build" '^cabal list-bin .*--with-compiler=ghc-other' "$FAKE_LOG"
: > "$FAKE_LOG"
expect 0 "hash: \$CABAL with an option of its own" crb env CABAL="cabal --quiet" $S hash "$T/k.sha256" inst/bluehs
holds "hash: ... which cabal gets as a word of its own" '^cabal --quiet list-bin ' "$FAKE_LOG"
# A link and a file with the link's text; an executable file and the same file without the permission.
expect 0 "hash: the install with a link" crb $S hash "$T/g1.sha256" inst
rm "$R/inst/bin/bsc-link"; printf 'core/bsc' > "$R/inst/bin/bsc-link"
expect 0 "hash: the link replaced by a file with its text" crb $S hash "$T/g2.sha256" inst
expect 1 "hash: ... the two lists differ" cmp -s "$T/g1.sha256" "$T/g2.sha256"
crb fakebuild; chmod 644 "$R/inst/bluehs/bin/bluehs"
expect 0 "hash: the launcher without its execute permission" crb $S hash "$T/g3.sha256" inst/bluehs
expect 1 "hash: ... the list differs from the first" cmp -s "$T/a.sha256" "$T/g3.sha256"
# A checkout whose path has characters that are special in a pattern, reached through a link.
mkdir -p "$T/odd.[1]+x"; R="$T/odd.[1]+x/r"; mkrepo "$R"; crb fakebuild
expect 0 "hash: a checkout path with pattern characters" crb $S hash "$T/h.sha256" inst/bluehs
expect 0 "hash: ... gives the list of the plain checkout" cmp "$T/a.sha256" "$T/h.sha256"
ln -s "$T/odd.[1]+x/r" "$T/linked"; R="$T/linked"
expect 0 "hash: a checkout reached through a link" crb $S hash "$T/i.sha256" inst/bluehs
expect 0 "hash: ... gives the list of the plain checkout" cmp "$T/a.sha256" "$T/i.sha256"
# The flags line as GHC up to 9.12 prints it, which also holds the checkout path.
rm -rf "$R/dist-newstyle" "$R/inst"; crb env FAKE_GHC_VERSION=9.6.7 fakebuild
expect 0 "hash: interfaces with the flag hash line of GHC up to 9.12" crb env FAKE_GHC_VERSION=9.6.7 $S hash "$T/j.sha256" inst/bluehs
expect 0 "hash: ... gives the list of the plain checkout" cmp "$T/a.sha256" "$T/j.sha256"

# --- toolchain -------------------------------------------------------------------------------------------------
expect 0 "toolchain: the record of a built checkout" crb $S toolchain
holds "toolchain: ... names the compiler" '^ghc: 9\.14\.1$' "$T/out"
holds "toolchain: ... the versions in cabal_macros.h" '^package base: 4\.20$' "$T/out"
holds "toolchain: ... and the version of ar" '^ar: made-up ar 1\.0$' "$T/out"
expect 0 "toolchain: an ar without a version option" crb env FAKE_BSD_AR=1 $S toolchain
holds "toolchain: ... is recorded as such" '^ar: no version option$' "$T/out"

# --- verdict ---------------------------------------------------------------------------------------------------
printf 'aa  dist-newstyle/x/A.o\nbb  inst/bluehs/my file.txt\n' > "$T/v1.sha256"
printf 'aa  dist-newstyle/x/A.o\ncc  inst/bluehs/my file.txt\n' > "$T/v2.sha256"
expect 0 "verdict: equal lists" "$SCRIPT" verdict "$T/v1.sha256" "$T/v1.sha256"
expect 1 "verdict: a different file and an absent list" "$SCRIPT" verdict "$T/v1.sha256" "$T/v2.sha256" "$T/none.sha256"
holds "verdict: ... a file name with a blank is printed whole" '^      inst/bluehs/my file.txt$' "$T/out"
holds "verdict: ... the absent list is MISSING" '^MISSING: none' "$T/out"
# A difference in the installed tree is counted apart from one in the distribution of bluehs. A build path with a
# directory of that name is neither.
printf 'a0  dist-newstyle/build/x/bluehs/A.o\nb0  inst/bluehs/my file.txt\nc0  inst/bin/bsc\nd0  inst/lib/VPI/libbdpi.so\n' > "$T/vi1.sha256"
printf 'a1  dist-newstyle/build/x/bluehs/A.o\nb1  inst/bluehs/my file.txt\nc1  inst/bin/bsc\nd1  inst/lib/VPI/libbdpi.so\n' > "$T/vi2.sha256"
expect 1 "verdict: differences in the build, the installed tree and the distribution" "$SCRIPT" verdict "$T/vi1.sha256" "$T/vi2.sha256"
holds "verdict: ... two installed files" '^   installed: 2$' "$T/out"
holds "verdict: ... one file of the distribution" '^   distribution: 1$' "$T/out"
holds "verdict: ... and one object" '^   object: 1$' "$T/out"
expect 0 "verdict: relative lists from another directory" sh -c "cd '$T' && '$SCRIPT' verdict v1.sha256 v1.sha256"
expect 1 "verdict: a leg named in RUN_FAILED fails equal lists" env RUN_FAILED=c-j9 "$SCRIPT" verdict "$T/v1.sha256" "$T/v1.sha256"
cp "$T/v1.sha256" "$T/v3.sha256"; echo "ghc: 9.14.1" > "$T/v1.toolchain"; echo "ghc: 9.12.2" > "$T/v3.toolchain"
expect 0 "verdict: equal lists whose toolchain records differ" "$SCRIPT" verdict "$T/v1.sha256" "$T/v3.sha256"
holds "verdict: ... the records are compared" '^   toolchain: differs \(v1\.toolchain < > v3\.toolchain\)$' "$T/out"
holds "verdict: ... line by line" '^      > ghc: 9\.12\.2$' "$T/out"

# --- rebuild ---------------------------------------------------------------------------------------------------
R="$T/r2"; mkrepo "$R"; crb fakebuild; LEAF=src/comp/Libs/IOUtil.hs
echo "-- my own work" >> "$R/$LEAF"; cp "$R/$LEAF" "$T/leaf.mine"
expect fail "rebuild: an edited marker file is refused" crb env OUT="$T/o1" $S rebuild t
expect 0 "rebuild: ... and keeps its bytes" cmp "$T/leaf.mine" "$R/$LEAF"
crb "$REAL_GIT" add "$LEAF"
expect fail "rebuild: a staged edit of the marker file is refused" crb env OUT="$T/o1" $S rebuild t
expect 0 "rebuild: ... and keeps its bytes" cmp "$T/leaf.mine" "$R/$LEAF"
crb "$REAL_GIT" reset -q --hard
expect 0 "rebuild: the whole round" crb env OUT="$T/o2" $S rebuild t inst/bluehs
holds "rebuild: ... ends with its own verdict" '^result: PASS$' "$T/out"
holds "rebuild: ... the mixed revert is compared with the build before the mixed edit" '^IDENTICAL: t-mixed-base vs t-mixed-revert' "$T/out"
expect 0 "rebuild: ... all six lists exist" ls "$T/o2/t-rebuild.sha256" "$T/o2/t-edit.sha256" "$T/o2/t-revert.sha256" "$T/o2/t-mixed-base.sha256" "$T/o2/t-mixed-edit.sha256" "$T/o2/t-mixed-revert.sha256"
holds "rebuild: ... which has the module at -O0" '^\{-# OPTIONS_GHC -O0 -fno-ignore-interface-pragmas #-\}$' "$R/dist-newstyle/build/x/obj/CParser.o"
lacks "rebuild: ... and the source no longer does" 'O0' "$R/src/comp/Parser/Classic/CParser.hs"
rm -rf "$R/dist-newstyle" "$R/inst"; crb fakebuild
expect fail "rebuild: an object that differs after the mixed revert fails the round" crb env OUT="$T/o14" FAKE_MIXED_STICKY=1 $S rebuild t inst/bluehs
holds "rebuild: ... as DIFFER" '^DIFFER: t-mixed-base vs t-mixed-revert' "$T/out"
holds "rebuild: ... while the first revert is the same" '^IDENTICAL: t-rebuild vs t-revert' "$T/out"
expect 0 "rebuild: ... the sources are as committed" crb "$REAL_GIT" diff --quiet HEAD --
expect fail "rebuild: a build that fails with both edits made" crb env OUT="$T/o15" BUILD_CMD='grep -q marker src/comp/GenABin.hs && exit 1; fakebuild' $S rebuild t
holds "rebuild: ... in the mixed edit" '^t-mixed-edit: exit 1' "$T/out"
expect 0 "rebuild: ... both edits are taken out again" crb "$REAL_GIT" diff --quiet HEAD --
rm -rf "$R/dist-newstyle" "$R/inst"; crb fakebuild
expect 0 "rebuild: ... the sources are as committed" crb "$REAL_GIT" diff --quiet HEAD --
expect 1 "rebuild: ... the edit changed the list" cmp -s "$T/o2/t-rebuild.sha256" "$T/o2/t-edit.sha256"
expect fail "rebuild: a build that compiles nothing is not a passed edit" crb env OUT="$T/o3" FAKE_NO_COMPILE=1 $S rebuild t inst/bluehs
expect 0 "rebuild: ... the sources are as committed" crb "$REAL_GIT" diff --quiet HEAD --
expect fail "rebuild: a plan that reverts without an edit is refused" crb env OUT="$T/o4" REBUILD_STEPS="rebuild revert" $S rebuild t
expect fail "rebuild: an object that differs after the revert fails the round" crb env OUT="$T/o5" FAKE_STICKY=1 $S rebuild t inst/bluehs
holds "rebuild: ... as DIFFER" '^DIFFER: t-rebuild vs t-revert' "$T/out"
rm -rf "$R/dist-newstyle" "$R/inst"; crb fakebuild
expect fail "rebuild: a build that fails after the edit" crb env OUT="$T/o6" BUILD_CMD='grep -q marker src/comp/Libs/IOUtil.hs && exit 1; fakebuild' $S rebuild t
expect 0 "rebuild: ... the marker is taken out again" crb "$REAL_GIT" diff --quiet HEAD --
expect fail "rebuild: a change made to the file during the edit build" crb env OUT="$T/o7" BUILD_CMD='fakebuild; grep -q marker src/comp/Libs/IOUtil.hs && echo "-- mine" >> src/comp/Libs/IOUtil.hs; true' $S rebuild t
holds "rebuild: ... is kept in the file" '^-- mine$' "$R/$LEAF"
crb "$REAL_GIT" checkout -q -- .
expect 0 "rebuild: GHC below 9.12 runs the rebuild step alone" crb env OUT="$T/o8" FAKE_GHC_VERSION=9.6.7 $S rebuild t
expect 1 "rebuild: ... no edit list" test -e "$T/o8/t-edit.sha256"
expect fail "rebuild: an edit build that leaves out a copy of the interface is not a passed edit" crb env OUT="$T/o12" FAKE_EDIT_DROPS_STORE=1 $S rebuild t inst/bluehs
holds "rebuild: ... and the interface is named" 'do not name the same copies of the interface IOUtil\.hi' "$T/out"
expect 0 "rebuild: ... the sources are as committed" crb "$REAL_GIT" diff --quiet HEAD --
expect fail "rebuild: an installed interface that the edit leaves as it was is not a passed edit" crb env OUT="$T/o9" FAKE_STALE_STORE=1 $S rebuild t inst/bluehs
holds "rebuild: ... and is named" 'the interface inst/bluehs/store/pkg/IOUtil\.hi is unchanged' "$T/out"
expect 0 "rebuild: ... the sources are as committed" crb "$REAL_GIT" diff --quiet HEAD --
expect fail "rebuild: a change saved to a file after the round saved it stops the round" crb env OUT="$T/o10" FAKE_SAVE_DURING_COPY=1 $S rebuild t
holds "rebuild: ... and is kept in the file" '^-- mine$' "$R/src/comp/Parser/Classic/CParser.hs"
crb "$REAL_GIT" checkout -q -- .
: > "$FAKE_LOG"
expect 0 "rebuild: the default build" crb env OUT="$T/o11" REBUILD_STEPS=rebuild BSC_BUILD=DEBUG $S rebuild t
holds "rebuild: ... is of the project and compiler that the hash reads" '^cabal build --project-file=cabal\.project\.debug --with-compiler=ghc all$' "$FAKE_LOG"
holds "rebuild: ... and links the solvers of the checkout's inst, as the makefile's build does" '^cabal build: LIBRARY_PATH=/.*/r[0-9]+/inst/lib/SAT(:|$)' "$FAKE_LOG"
: > "$FAKE_LOG"
expect 0 "rebuild: the default build with a PREFIX" crb env OUT="$T/o13" REBUILD_STEPS=rebuild PREFIX="$T/prefix" $S rebuild t
holds "rebuild: ... links the solvers of that PREFIX" '^cabal build: LIBRARY_PATH=/.*/prefix/lib/SAT(:|$)' "$FAKE_LOG"

# --- run -------------------------------------------------------------------------------------------------------
R="$T/r3"; mkrepo "$R"; export LEGS="c-j1 a-j2"
"$REAL_GIT" -C "$R" worktree add -q --detach "$T/other-tree" HEAD; mv "$T/other-tree" "$T/other-tree.away"
: > "$FAKE_LOG"
# 7 GiB hold one leg on any machine: 6 GB for a leg, and 256 MB for each CPU.
expect 0 "run: two legs" crb env OUT="$T/run1" FAKE_CGROUP_MAX=7516192768 $S run
holds "run: ... PASS" '^result: PASS$' "$T/out"
holds "run: a cgroup memory limit below the machine's memory bounds the legs that run at once" ', up to 1 at once; ' "$T/out"
holds "run: ... the serial leg's mixed revert is compared" '^IDENTICAL: c-j1-mixed-base vs c-j1-mixed-revert' "$T/out"
holds "run: ... a leg's list holds the installed tree" '^[0-9a-f]+  inst/lib/Bluesim/libbskernel\.a$' "$T/run1/c-j1.sha256"
holds "run: ... and so does the last list of its round" '^[0-9a-f]+  inst/lib/Bluesim/libbskernel\.a$' "$T/run1/c-j1-mixed-revert.sha256"
lacks "run: every make call of a leg has the leg's job count" '^make (-[jC] ?[^ ]+ )*install-' "$FAKE_LOG"
lacks "run: a leg's build does not walk install-src a second time" '^make (-j[0-9]+ )?GHCJOBS=[0-9]+ install-bluehs ' "$FAKE_LOG"
holds "run: the round keeps the runtime's work directory" '^make -C src/comp GHCJOBS=1 install-bluehs \| REUSE_WORK=1 ' "$FAKE_LOG"
holds "run: a leg within the CPU count leaves GHC's jobs to the semaphore" 'cwd=.*/legs/c-j1 local=jobs: 1;$' "$FAKE_LOG"
expect fail "run: the legs' checkouts are removed" sh -c "ls -d '$T'/run1/legs/*"
mv "$T/other-tree.away" "$T/other-tree"
expect 0 "run: another worktree that was away keeps its record" "$REAL_GIT" -C "$T/other-tree" status
expect fail "run: a results directory that is in use is refused" crb env OUT="$T/run1" FAKE_FAIL_LEG=a-j2 $S run
expect fail "run: a results directory that another run takes at the same moment is refused" crb env OUT="$T/run16" FAKE_TAKEN=1 $S run
holds "run: ... with the reason" 'is another run using' "$T/out"
expect 0 "run: ... and the other run's leg is left alone" test -f "$T/run16/legs/c-j1/sentinel"
expect 1 "run: a failed leg fails the run" crb env OUT="$T/run2" FAKE_FAIL_LEG=a-j2 $S run
holds "run: ... as MISSING" '^MISSING: a-j2 ' "$T/out"
expect 1 "run: a failed checkout fails the run" crb env OUT="$T/run3" FAKE_FAIL_CHECKOUT=a-j2 $S run
lacks "run: ... and leaves no worktree record" 'run3/legs/a-j2' <("$REAL_GIT" -C "$R" worktree list)
rmdir "$FAKE_BUSY" 2> /dev/null; : > "$FAKE_LOG"
expect 0 "run: two legs that start at the same moment" crb env OUT="$T/run20" LEGS="c-j1 a-j2 b-j2" REPRO_JOBS=3 FAKE_WORKTREE_SLEEP=0.3 $S run
lacks "run: ... run one git worktree command at a time" '^overlap: ' "$FAKE_LOG"
mkdir "$T/shared"; : > "$FAKE_LOG"
expect 0 "run: inherited PREFIX and BUILDDIR" crb env OUT="$T/run4" LEGS="c-j1 b-j99999" PREFIX="$T/shared/inst" BUILDDIR="$T/shared/build" $S run
expect fail "run: ... nothing is installed there" sh -c "ls '$T'/shared/*"
holds "run: a leg beyond the CPU count passes its job count to GHC itself" 'cwd=.*/legs/b-j99999 local=jobs: 99999;if impl\(ghc >= 9\.12\);  program-options;    ghc-options: -j99999;$' "$FAKE_LOG"
expect fail "run: a launcher that no leg installs fails the run" crb env OUT="$T/run5" FAKE_NO_LAUNCHER=1 $S run
expect fail "run: a build without a shared library fails the run" crb env OUT="$T/run13" FAKE_NO_SHARED=1 $S run
holds "run: ... and names the kind of file" 'holds no file that matches .*\(so\|dylib\)' "$T/out"
expect fail "run: a build without an archive fails the run" crb env OUT="$T/run17" FAKE_NO_ARCHIVE=1 $S run
holds "run: ... and names the kind of file" 'holds no file that matches .*\\\.a\$' "$T/out"
expect fail "run: a store without the library's own interfaces fails the run" crb env OUT="$T/run14" FAKE_FOREIGN_STORE=1 $S run
# Each leg after the first is without one file that a leg must install. What stays beside the file does not stand
# in for it: a header of the VPI library, the other archive, the other solver, the link to a solver that is gone.
need="bin/bsc bin/bluetcl lib/Libraries/Prelude.bo lib/Bluesim/libbskernel.a lib/Bluesim/libbsprim.a lib/VPI/libbdpi.so"
need="$need lib/SAT/libstp.so.1 lib/SAT/libyices.so.2.6 lib/Verilog/RegUN.v lib/Verilog.Quartus/BRAM1.v lib/Verilog.Vivado/BRAM1.v"
need="$need lib/Verilator/sim_main.cpp lib/exec/bsc_build_vsim_iverilog lib/tcllib/bluespec/tclIndex"
legs=c-j1; drop=""; i=0
for f in $need; do i=$((i + 1)); legs="$legs m$i-j2"; drop="$drop m$i-j2:$f"; done
expect 1 "run: legs that are each without one installed file fail the run" crb env OUT="$T/run18" LEGS="$legs" REPRO_JOBS=$((i + 1)) FAKE_NO_INSTALLED="$drop" $S run
i=0
for f in $need; do
  i=$((i + 1)); holds "run: ... the leg without $f is not complete" "m$i-j2\\.sha256 holds no file that matches \\^inst/" "$T/run18/m$i-j2.log"
done
expect 1 "run: an installed file that differs from build to build fails the run" crb env OUT="$T/run19" FAKE_STAMP_INSTALLED=1 $S run
holds "run: ... between two legs" '^DIFFER: c-j1 vs a-j2: 1 file\(s\)$' "$T/out"
holds "run: ... and between a leg and its rebuild in place" '^DIFFER: c-j1 vs c-j1-rebuild: 1 file\(s\)$' "$T/out"
holds "run: ... as an installed file" '^      inst/lib/Bluesim/libbsprim\.a$' "$T/out"
lacks "run: ... and not as a file of the distribution" '^   distribution: ' "$T/out"
expect fail "run: REPRO_JOBS=0 is refused" limited 20 sh -c "cd '$R' && OUT='$T/run6' REPRO_JOBS=0 exec $S run"
expect fail "run: a leg name without a job count is refused" crb env OUT="$T/run7" LEGS="c-j1 plain" $S run
expect fail "run: a results directory with a blank is refused" crb env OUT="$T/run 8" $S run
expect 1 "run: ... before any checkout" test -e "$T/run 8/legs/c-j1"
echo "-- staged" >> "$R/src/comp/GenABin.hs"; crb "$REAL_GIT" add src/comp/GenABin.hs
expect fail "run: a staged change is refused" crb env OUT="$T/run9" $S run
crb "$REAL_GIT" reset -q --hard
: > "$R/cabal.project.local"
expect fail "run: a cabal.project.local of the caller is refused" crb env OUT="$T/run15" $S run
holds "run: ... and named" 'cabal\.project\.local exists' "$T/out"
rm "$R/cabal.project.local"
expect 0 "run: HEAD moves while the legs run" crb env OUT="$T/run10" FAKE_MOVE_HEAD="$R" $S run
holds "run: ... every leg is the first commit" '^IDENTICAL: c-j1 vs a-j2 ' "$T/out"
# An interrupt: the builds of the legs must end, also one that is slow to end, and the checkouts must go.
: > "$FAKE_PIDS"
(cd "$R" && OUT="$T/run11" FAKE_SLEEP=30 FAKE_SLOW_STOP=3 exec $S run) > "$T/out" 2>&1 & pid=$!
for i in 1 2 3 4 5 6 7 8 9 10; do [ -s "$FAKE_PIDS" ] && break; sleep 1; done
kill -TERM "$pid" 2>/dev/null; rc=0; wait "$pid" 2>/dev/null || rc=$?; sleep 1
alive=0; for p in $(cat "$FAKE_PIDS"); do kill -0 "$p" 2>/dev/null && alive=$((alive + 1)); done
if [ -s "$FAKE_PIDS" ] && [ $alive -eq 0 ]; then ok "run: an interrupt ends the legs' builds"; else bad "run: an interrupt ends the legs' builds ($alive still run)"; fi
for p in $(cat "$FAKE_PIDS"); do kill "$p" 2>/dev/null; done
if [ $rc -eq 2 ]; then ok "run: ... fails the run"; else bad "run: ... fails the run (exit $rc, expected 2)"; fi
expect fail "run: ... and removes the checkouts" sh -c "ls -d '$T'/run11/legs/*"
# An interrupt while a leg's checkout is being removed, with the results inside a checkout that is itself a
# linked worktree: the half-removed leg must go, and the record of the caller's own worktree must stay.
"$REAL_GIT" -C "$R" worktree add -q --detach "$T/linked-tree" HEAD
(cd "$T/linked-tree" && LEGS=c-j1 OUT="$T/linked-tree/results12" FAKE_CUT_REMOVE=c-j1 exec $S run) > "$T/out" 2>&1 & pid=$!
i=0; while [ ! -e "$FAKE_CUT" ] && [ $i -lt 60 ]; do sleep 1; i=$((i + 1)); done
kill -TERM "$pid" 2>/dev/null; wait "$pid" 2>/dev/null
expect 0 "run: an interrupt during a leg's removal keeps the caller's own worktree record" "$REAL_GIT" -C "$T/linked-tree" status
expect fail "run: ... removes the half-removed checkout" sh -c "ls -d '$T'/linked-tree/results12/legs/*"
lacks "run: ... and its worktree record" 'results12/legs/' <("$REAL_GIT" -C "$R" worktree list)

echo "$count checks, $fails failed"
[ $fails -eq 0 ]
