#!/usr/bin/env bash
# Tests util/check-reproducible-build.sh on small made-up checkouts. The compiler, cabal and make are stand-ins
# written here, so the test needs git and a shell only, uses no network and ends in about two minutes.
# usage: util/check-reproducible-build-test.sh [SCRIPT]     (default: the script beside this file)
set -u
SCRIPT="${1:-$(cd "$(dirname "$0")" && pwd -P)/check-reproducible-build.sh}"
[ -f "$SCRIPT" ] || { echo "no script $SCRIPT" >&2; exit 2; }
T="$(mktemp -d "${TMPDIR:-/tmp}/crb-test.XXXXXX")" || exit 2
T="$(cd "$T" && pwd -P)"
trap 'rm -rf "$T"' EXIT
REAL_GIT="$(command -v git)" || { echo "git not found" >&2; exit 2; }
export REAL_GIT FAKE_LOG="$T/calls.log" FAKE_PIDS="$T/pids"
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
  { grep -v -F -e '-- determinism-check marker' "$f" || true; echo "$again"; } > "$b/obj/$m.o"
  case "${FAKE_GHC_VERSION:-9.14.1}" in 9.[0-9].*|9.1[0-2].*) flags="  flag hash: $PWD";; *) flags="  flags: fingerprint: $PWD";; esac
  { echo "  interface hash: $RANDOM$RANDOM"; echo "$flags"; echo "source: $sum"; cat "$b/obj/$m.o"; } > "$b/obj/$m.hi"
  echo "$sum" > "$b/obj/$m.src"
done
cat "$b"/obj/*.o > "$b/obj/libbsc.a"
for e in $(awk '/^executable[ \t]/ {print $2}' bsc.cabal); do
  [ "$e" = "${FAKE_NO_PROGRAM:-}" ] || { { echo "program $e"; cksum < "$b/obj/libbsc.a"; } > "$b/bin/$e"; chmod 755 "$b/bin/$e"; }
done
mkdir -p "$prefix/bin/core" "$prefix/lib/Libraries" "$prefix/lib/Bluesim" "$prefix/lib/VPI" "$prefix/lib/SAT" \
  "$prefix/bluehs/bin" "$prefix/bluehs/store/pkg"
cp "$b/bin/bsc" "$prefix/bin/core/bsc"; printf '#!/bin/sh\necho made-up bsc\n' > "$prefix/bin/bsc"; chmod 755 "$prefix/bin/bsc"
ln -sf core/bsc "$prefix/bin/bsc-link"
echo bo > "$prefix/lib/Libraries/Prelude.bo"; echo a > "$prefix/lib/Bluesim/libbskernel.a"
echo so > "$prefix/lib/VPI/libbdpi.so"; echo so > "$prefix/lib/SAT/libyices.so"
[ -n "${FAKE_NO_LAUNCHER:-}" ] || { printf '#!/bin/sh\n' > "$prefix/bluehs/bin/bluehs"; chmod 755 "$prefix/bluehs/bin/bluehs"; }
cp "$b"/obj/*.hi "$prefix/bluehs/store/pkg/"
FAKE
cat > "$T/bin/make" <<'FAKE'
#!/usr/bin/env bash
echo "make $* | REUSE_WORK=${REUSE_WORK-} PREFIX=${PREFIX-} BUILDDIR=${BUILDDIR-} cwd=$PWD" >> "$FAKE_LOG"
case "$PWD" in */legs/"${FAKE_FAIL_LEG:-none}"|*/legs/"${FAKE_FAIL_LEG:-none}"/*) echo "made-up build failure"; exit 1;; esac
if [ -n "${FAKE_SLEEP:-}" ]; then sleep "$FAKE_SLEEP" & echo "$$ $!" >> "$FAKE_PIDS"; wait; fi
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
case "$1" in
  --numeric-version) echo 3.16.1.0;;
  list-bin) echo "$(pwd -P)/dist-newstyle/build/x/bin/${*: -1}" | sed 's|bsc:exe:||';;
  build) exec fakebuild;;
esac
FAKE
cat > "$T/bin/ghc" <<'FAKE'
#!/usr/bin/env bash
case "$1" in --numeric-version) echo "${FAKE_GHC_VERSION:-9.14.1}";; *) cat "${*: -1}";; esac
FAKE
cat > "$T/bin/git" <<'FAKE'
#!/usr/bin/env bash
case " $* " in *" submodule update "*) case "$*" in */legs/"${FAKE_FAIL_CHECKOUT:-none}"\ *) echo "made-up checkout failure" >&2; exit 1;; esac;; esac
exec "$REAL_GIT" "$@"
FAKE
cp "$T/bin/cabal" "$T/bin/cabal-other"; cp "$T/bin/ghc" "$T/bin/ghc-other"
chmod 755 "$T/bin"/*
PATH="$T/bin:$PATH"

SOURCES="src/comp/Libs/IOUtil.hs src/comp/Parser/Classic/CParser.hs src/comp/SignalNaming.hs src/comp/GenABin.hs src/comp/TclUtils.hs"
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
expect 0 "hash: a directory without store interfaces" crb $S hash "$T/d.sha256" inst/lib
lacks "hash: ... no line for an empty file name" '  -?$' "$T/d.sha256"
expect fail "hash: cabal list-bin fails" crb env FAKE_CABAL_FAIL=cabal $S hash "$T/e.sha256" inst/bluehs
rm "$R/dist-newstyle/build/x/bin/bluetcl"
expect fail "hash: a program of bsc.cabal is not built" crb $S hash "$T/e.sha256" inst/bluehs
crb fakebuild
: > "$FAKE_LOG"
expect 0 "hash: \$GHC and \$CABAL name the tools" crb env GHC=ghc-other CABAL=cabal-other FAKE_CABAL_FAIL=cabal $S hash "$T/f.sha256" inst/bluehs
holds "hash: ... list-bin is asked with the compiler of the build" '^cabal list-bin .*--with-compiler=ghc-other' "$FAKE_LOG"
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

# --- verdict ---------------------------------------------------------------------------------------------------
printf 'aa  dist-newstyle/x/A.o\nbb  inst/bluehs/my file.txt\n' > "$T/v1.sha256"
printf 'aa  dist-newstyle/x/A.o\ncc  inst/bluehs/my file.txt\n' > "$T/v2.sha256"
expect 0 "verdict: equal lists" "$SCRIPT" verdict "$T/v1.sha256" "$T/v1.sha256"
expect 1 "verdict: a different file and an absent list" "$SCRIPT" verdict "$T/v1.sha256" "$T/v2.sha256" "$T/none.sha256"
holds "verdict: ... a file name with a blank is printed whole" '^      inst/bluehs/my file.txt$' "$T/out"
holds "verdict: ... the absent list is MISSING" '^MISSING: none' "$T/out"
expect 0 "verdict: relative lists from another directory" sh -c "cd '$T' && '$SCRIPT' verdict v1.sha256 v1.sha256"
expect 1 "verdict: a leg named in RUN_FAILED fails equal lists" env RUN_FAILED=c-j9 "$SCRIPT" verdict "$T/v1.sha256" "$T/v1.sha256"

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
expect 0 "rebuild: ... all five lists exist" ls "$T/o2/t-rebuild.sha256" "$T/o2/t-edit.sha256" "$T/o2/t-revert.sha256" "$T/o2/t-mixed-edit.sha256" "$T/o2/t-mixed-revert.sha256"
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

# --- run -------------------------------------------------------------------------------------------------------
R="$T/r3"; mkrepo "$R"; export LEGS="c-j1 a-j2"
"$REAL_GIT" -C "$R" worktree add -q --detach "$T/other-tree" HEAD; mv "$T/other-tree" "$T/other-tree.away"
: > "$FAKE_LOG"
expect 0 "run: two legs" crb env OUT="$T/run1" $S run
holds "run: ... PASS" '^result: PASS$' "$T/out"
holds "run: ... the serial leg's mixed revert is compared" '^IDENTICAL: c-j1 vs c-j1-mixed-revert' "$T/out"
lacks "run: every make call of a leg has the leg's job count" '^make (-j[0-9]+ )?install-bluehs' "$FAKE_LOG"
holds "run: the round keeps the runtime's work directory" '^make GHCJOBS=1 install-bluehs \| REUSE_WORK=1 ' "$FAKE_LOG"
expect fail "run: the legs' checkouts are removed" sh -c "ls -d '$T'/run1/legs/*"
mv "$T/other-tree.away" "$T/other-tree"
expect 0 "run: another worktree that was away keeps its record" "$REAL_GIT" -C "$T/other-tree" status
expect fail "run: a results directory that is in use is refused" crb env OUT="$T/run1" FAKE_FAIL_LEG=a-j2 $S run
expect 1 "run: a failed leg fails the run" crb env OUT="$T/run2" FAKE_FAIL_LEG=a-j2 $S run
holds "run: ... as MISSING" '^MISSING: a-j2 ' "$T/out"
expect 1 "run: a failed checkout fails the run" crb env OUT="$T/run3" FAKE_FAIL_CHECKOUT=a-j2 $S run
lacks "run: ... and leaves no worktree record" 'run3/legs/a-j2' <("$REAL_GIT" -C "$R" worktree list)
mkdir "$T/shared"
expect 0 "run: inherited PREFIX and BUILDDIR" crb env OUT="$T/run4" PREFIX="$T/shared/inst" BUILDDIR="$T/shared/build" $S run
expect fail "run: ... nothing is installed there" sh -c "ls '$T'/shared/*"
expect fail "run: a launcher that no leg installs fails the run" crb env OUT="$T/run5" FAKE_NO_LAUNCHER=1 $S run
expect fail "run: REPRO_JOBS=0 is refused" limited 20 sh -c "cd '$R' && OUT='$T/run6' REPRO_JOBS=0 exec $S run"
expect fail "run: a leg name without a job count is refused" crb env OUT="$T/run7" LEGS="c-j1 plain" $S run
expect fail "run: a results directory with a blank is refused" crb env OUT="$T/run 8" $S run
expect 1 "run: ... before any checkout" test -e "$T/run 8/legs/c-j1"
echo "-- staged" >> "$R/src/comp/GenABin.hs"; crb "$REAL_GIT" add src/comp/GenABin.hs
expect fail "run: a staged change is refused" crb env OUT="$T/run9" $S run
crb "$REAL_GIT" reset -q --hard
expect 0 "run: HEAD moves while the legs run" crb env OUT="$T/run10" FAKE_MOVE_HEAD="$R" $S run
holds "run: ... every leg is the first commit" '^IDENTICAL: c-j1 vs a-j2 ' "$T/out"
# An interrupt: the builds of the legs must end and the checkouts must go.
: > "$FAKE_PIDS"
(cd "$R" && OUT="$T/run11" FAKE_SLEEP=30 exec $S run) > "$T/out" 2>&1 & pid=$!
for i in 1 2 3 4 5 6 7 8 9 10; do [ -s "$FAKE_PIDS" ] && break; sleep 1; done
kill -TERM "$pid" 2>/dev/null; wait "$pid" 2>/dev/null; sleep 1
alive=0; for p in $(cat "$FAKE_PIDS"); do kill -0 "$p" 2>/dev/null && alive=$((alive + 1)); done
if [ -s "$FAKE_PIDS" ] && [ $alive -eq 0 ]; then ok "run: an interrupt ends the legs' builds"; else bad "run: an interrupt ends the legs' builds ($alive still run)"; fi
for p in $(cat "$FAKE_PIDS"); do kill "$p" 2>/dev/null; done
expect fail "run: ... and removes the checkouts" sh -c "ls -d '$T'/run11/legs/*"

echo "$count checks, $fails failed"
[ $fails -eq 0 ]
