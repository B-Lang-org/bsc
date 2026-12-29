#!/usr/bin/env bash
# Reproducible-build check for the Cabal build (doc/cabal.md section 7): verify that
# serial, parallel, relocated, and in-place incremental builds of one commit
# produce identical objects, interfaces, archives, shared libraries, programs,
# and installed directories (`run` hashes inst). `run` executes all
# legs in fresh checkouts on one machine (and is run in CI by
# .github/workflows/cabal.yml), runs `rebuild` on the serial legs, and compares
# the hash lists with `verdict`. `hash` also writes a `.toolchain` record beside
# each list so `verdict` can report any tool changes.
# The compiler and cabal are $GHC and $CABAL, as in src/comp/Makefile.
# util/check-reproducible-build-test.sh tests this script on small made-up trees.
set -u
CALLER_DIR="$(pwd -P)"
SELF="$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")"
TOP="$(cd "$(dirname "$SELF")/.." && pwd -P)"
export GHC="${GHC:-ghc}" CABAL="${CABAL:-cabal}"
# $CABAL may carry options, as it may for src/comp/Makefile.
read -r -a CABAL_CMD <<< "$CABAL"
[ ${#CABAL_CMD[@]} -gt 0 ] || { echo "check-reproducible-build: \$CABAL is blank" >&2; exit 2; }
LEAF=src/comp/Libs/IOUtil.hs
# A module that the mixed steps compile with -O0, and optimised modules. TclParseUtils imports the -O0 module, so GHC
# compiles it after that one; nothing orders the other three. In an incremental build the -O0 module can be the first
# one to load an interface of another package, and an optimised module that is compiled after it then sees what it
# loaded. The pragma has the flag that doc/cabal.md asks of such a module.
MIXED_O0=src/comp/Parser/Classic/CParser.hs
MIXED="$MIXED_O0 src/comp/TclParseUtils.hs src/comp/SignalNaming.hs src/comp/GenABin.hs src/comp/TclUtils.hs"
MARKER="-- determinism-check marker"
O0_PRAGMA="{-# OPTIONS_GHC -O0 -fno-ignore-interface-pragmas #-}"
# Paths (extended regular expressions) that the list of every leg must hold: a kind of file that is absent on every
# leg would otherwise compare as equal. The store interface is the library's own, that of $LEAF: the store also
# holds the interfaces of the packages that the library depends on.
REQUIRED='^dist-newstyle/build/.*\.o$ ^dist-newstyle/build/.*\.hi$ ^dist-newstyle/build/.*\.a$ ^dist-newstyle/build/.*\.(so|dylib)$'
REQUIRED="$REQUIRED ^inst/bluehs/bin/bluehs\$ ^inst/bluehs/(.*/)?store/.*/$(basename "$LEAF" .hs)\\.hi\$"
# In the installed tree, a file of each directory that `make install-src` fills. A library that is built is
# required by its name: its directory also holds headers, a second library or a link. `run` adds the programs.
REQUIRED="$REQUIRED"' ^inst/lib/Libraries/.*\.bo$ ^inst/lib/Bluesim/libbskernel\.a$ ^inst/lib/Bluesim/libbsprim\.a$'
REQUIRED="$REQUIRED"' ^inst/lib/VPI/libbdpi\.(so|dylib)$ ^inst/lib/SAT/libstp\. ^inst/lib/SAT/libyices\.'
REQUIRED="$REQUIRED"' ^inst/lib/Verilog/.*\.v$ ^inst/lib/Verilog\.Quartus/.*\.v$ ^inst/lib/Verilog\.Vivado/.*\.v$'
REQUIRED="$REQUIRED"' ^inst/lib/Verilator/. ^inst/lib/exec/. ^inst/lib/tcllib/bluespec/tclIndex$'
usage() {
  cat >&2 <<USAGE
usage: util/check-reproducible-build.sh hash OUT.sha256 [DIR...]
                                                  hash the build in dist-newstyle, and every file of
                                                  each installed DIR of the checkout, into OUT.sha256, with the
                                                  toolchain record beside it in OUT.toolchain
       util/check-reproducible-build.sh verdict REF OTHER...  compare hash lists against REF (an absent one is MISSING);
                                                  a difference is read against the toolchain records
       util/check-reproducible-build.sh toolchain             print the toolchain record: the runner image, the system,
                                                  cc, ld, ar, ghc, cabal, patchelf where present and the
                                                  versions in cabal_macros.h
       util/check-reproducible-build.sh rebuild NAME [DIR...]  rebuild in place with nothing changed and, from GHC
                                                  9.12, after a marker edit and its revert, first of one
                                                  optimised module, then of one that the round compiles
                                                  with -O0 (mixed-base) with optimised ones; each step is
                                                  hashed like \`hash\` into \$OUT/NAME-STEP.sha256 (\$OUT
                                                  default .), then the verdict of each revert against the
                                                  state before its edit; the build is left as of the last
                                                  step; \$BUILD_CMD is the build (default \`cabal build all\`
                                                  with the project and compiler that \`hash\` reads and the
                                                  solvers of \$PREFIX/lib/SAT, \$PREFIX default inst)
       util/check-reproducible-build.sh run                   the check on this machine: the legs \$LEGS (default the
                                                  six of doc/cabal.md), each a fresh checkout of HEAD under
                                                  \$OUT/legs, up to \$REPRO_JOBS at once (default one per
                                                  6 GB + 256 MB a CPU), then the verdict; lists, records and
                                                  logs in \$OUT (default determinism-results/<stamp>; it
                                                  must be new or empty); KEEP_LEGS=1 keeps the legs' trees
A relative OUT.sha256, DIR, REF, OTHER or \$OUT is read against the directory of the call.
USAGE
  exit 2
}
die() { echo "check-reproducible-build: $*" >&2; exit 2; }
abs() { case "$1" in /*) printf '%s\n' "$1";; *) printf '%s\n' "$CALLER_DIR/$1";; esac; }
# The project and compiler of the build, as src/comp/Makefile passes them to cabal: `hash` asks list-bin for the
# programs of that build, and the default build of `rebuild` is that build.
project_flags() {  # sets FLAGS and SOLVERS
  local proj="${CABAL_PROJECT:-}"
  [ -z "${BSC_BUILD:-}" ] || proj="cabal.project.$(printf '%s' "$BSC_BUILD" | tr A-Z a-z)"
  FLAGS=("--with-compiler=$GHC")
  [ -z "$proj" ] || FLAGS=("--project-file=$proj" "${FLAGS[@]}")
  # The package links the vendored solvers by name; the makefile gives the linker this directory in LIBRARY_PATH.
  SOLVERS="$(abs "${PREFIX:-$TOP/inst}")/lib/SAT"
}
# GHC >= 9.12 provides -fobject-determinism (enabled in cabal.project), which
# makes compiled object files independent of the GHC session's unique supply so
# a single recompiled module matches a clean build. On older GHCs, object files
# depend on session uniques (e.g. local symbol names and SRT entry order), so
# only the no-op rebuild is checked in place.
ghc_deterministic() { "$GHC" --numeric-version | grep -Eq '^(9\.1[2-9]|9\.[2-9][0-9]|[1-9][0-9])\.'; }
# macOS has no sha256sum; shasum prints the same "hash  path" lines.
sha256() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
# Hash interface files via `ghc --show-iface`, stripping `interface hash:` and
# the flags line (`flags: fingerprint:`, or `flag hash:` up to GHC 9.12), which
# include Cabal's absolute autogen include path.
# Pass `-package-env -` so output does not depend on `.ghc.environment.*`.
iface_hash() {  # one interface file -> "hash  path"
  local text digest
  text="$("$GHC" -package-env - --show-iface "$1")" || { echo "check-reproducible-build: $GHC --show-iface failed on $1" >&2; exit 1; }
  [ -n "$text" ] || { echo "check-reproducible-build: $GHC --show-iface printed nothing for $1" >&2; exit 1; }
  digest="$(printf '%s\n' "$text" | grep -v -e '^  interface hash:' -e '^  flags: fingerprint:' -e '^  flag hash:' | sha256 | cut -d' ' -f1)"
  printf '%s  %s\n' "$digest" "$1"
}
export -f sha256 iface_hash

# Record the host environment, build tools (cc, ld, ar, ghc, cabal, patchelf),
# and the tool and package versions from `cabal_macros.h` (which Cabal passes
# to every CPP-enabled module, so any tool version change alters interfaces).
toolchain_record() {
  version_line() {  # LABEL COMMAND ARGS...: the first line the command prints, or that it is not found
    if command -v "$2" >/dev/null 2>&1; then echo "$1: $("${@:2}" 2>&1 | head -1)"; else echo "$1: $2 not found"; fi
  }
  [ -n "${ImageOS-}${ImageVersion-}" ] && echo "image: ${ImageOS-} ${ImageVersion-}"
  echo "system: $(uname -srm)"
  version_line cc cc --version
  version_line ld ld -v
  # The ar of macOS has no version option and would print its usage text.
  if ! command -v ar >/dev/null 2>&1 || ar --version >/dev/null 2>&1; then version_line ar ar --version; else echo "ar: no version option"; fi
  version_line ghc "$GHC" --numeric-version
  version_line cabal "${CABAL_CMD[@]}" --numeric-version
  command -v patchelf >/dev/null 2>&1 && version_line patchelf patchelf --version
  # `cabal_macros.h` comments list each configured tool and dependency version.
  # Not `find | grep -q .`: under pipefail, a find that is cut off once grep has its answer reads as "none".
  if [ -d dist-newstyle/build ] && [ -n "$(find dist-newstyle/build -name cabal_macros.h | head -1)" ]; then
    find dist-newstyle/build -name cabal_macros.h -exec sed -n \
      -e 's|^/\* tool \(.*\)-\([0-9][0-9.]*\) \*/$|tool \1: \2|p' \
      -e 's|^/\* package \(.*\)-\([0-9][0-9.]*\) \*/$|package \1: \2|p' {} + | LC_ALL=C sort -u
  else
    echo "cabal_macros.h: none under dist-newstyle/build"
  fi
  return 0
}

# Hash objects, archives, shared libraries, interfaces, and executables under
# dist-newstyle/build plus all files in any given installed directories, using
# repo-relative paths. Interfaces under dist-newstyle/build and under `store/`
# in an installed directory are hashed with `iface_hash`. In an installed
# directory a file that its owner may execute gets a second line (`mode:x`), and
# a link is hashed by its target text under its own tag (`link:`), so a lost
# permission and a link replaced by a file both show as a difference.
hash_build() {
  LIST="$(abs "$1")"; shift
  local ncpu jobs programs e bin digest empty_digest dir d l target dirs=()
  ncpu=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
  # One `ghc --show-iface` per job; no more than 16, since several legs hash at a time.
  jobs="${HASH_JOBS:-$(( ncpu < 16 ? ncpu : 16 ))}"
  for dir in "$@"; do
    d="$(cd "$(abs "$dir")" 2>/dev/null && pwd -P)" || die "$dir: no such directory"
    [ "$d" != "$TOP" ] || die "$dir is the checkout itself"
    # The list names a file by its path in the checkout, which is what makes two checkouts comparable.
    case "$d" in "$TOP"/*) ;; *) die "$dir is outside the checkout $TOP";; esac
    dirs+=("${d#"$TOP/"}")
  done
  cd "$TOP" || exit 2
  programs=$(awk '/^executable[ \t]/ {print $2}' bsc.cabal)
  [ -n "$programs" ] || die "no executable stanzas in bsc.cabal"
  project_flags
  # From here a failure leaves no list or record of this name, so that an incomplete one cannot compare as valid.
  # A call that is refused before this point has written nothing and leaves the files of an earlier hash alone.
  trap '[ $? -eq 0 ] || rm -f "$LIST" "${LIST%.sha256}.toolchain"' EXIT
  {
    find dist-newstyle/build -type f \( -name '*.o' -o -name '*.dyn_o' -o -name '*.p_o' -o -name '*.a' -o -name '*.so' -o -name '*.dylib' \) -print0 \
      | sort -z | xargs -0 bash -eo pipefail -c '[ $# -eq 0 ] || sha256 "$@"' _
    find dist-newstyle/build -type f \( -name '*.hi' -o -name '*.dyn_hi' -o -name '*.p_hi' \) -print0 \
      | xargs -0 -n 1 -P "$jobs" bash -eo pipefail -c '[ $# -eq 0 ] || iface_hash "$1"' _
    # Every program of bsc.cabal: one that cabal cannot name or that is not built stops the hash.
    for e in $programs; do
      bin=$("${CABAL_CMD[@]}" list-bin "${FLAGS[@]}" "bsc:exe:$e" 2>/dev/null) \
        || { "${CABAL_CMD[@]}" list-bin "${FLAGS[@]}" "bsc:exe:$e" >/dev/null || true; die "$CABAL list-bin fails for the program $e"; }
      [ -f "$bin" ] && [ -r "$bin" ] || die "the program $e is not built (no file $bin)"
      # Assigned first: as an argument of printf, a digest that fails would leave a line without one in the list.
      digest="$(sha256 < "$bin" | cut -d' ' -f1)" || die "cannot hash the program $e ($bin)"
      printf '%s  %s\n' "$digest" "${bin#"$TOP/"}"
    done
    for dir in ${dirs[@]+"${dirs[@]}"}; do
      find "$dir" -type f ! \( -path '*/store/*' \( -name '*.hi' -o -name '*.dyn_hi' -o -name '*.p_hi' \) \) -print0 \
        | sort -z | xargs -0 bash -eo pipefail -c '[ $# -eq 0 ] || sha256 "$@"' _
      find "$dir" -type f -path '*/store/*' \( -name '*.hi' -o -name '*.dyn_hi' -o -name '*.p_hi' \) -print0 \
        | xargs -0 -n 1 -P "$jobs" bash -eo pipefail -c '[ $# -eq 0 ] || iface_hash "$1"' _
      find "$dir" -type f -perm -100 -print0 | xargs -0 bash -c '[ $# -eq 0 ] || printf "mode:x  %s\n" "$@"' _
      find "$dir" -type l -print0 | while IFS= read -r -d '' l; do
        target="$(readlink "$l")" || die "cannot read the link $l"
        digest="$(printf '%s' "$target" | sha256 | cut -d' ' -f1)" || die "cannot hash the link $l"
        printf 'link:%s  %s\n' "$digest" "$l"
      done
    done
  } | LC_ALL=C sort -k2 > "$LIST"
  for dir in ${dirs[@]+"${dirs[@]}"}; do
    grep -Fq "  $dir/" "$LIST" || die "no files of $dir hashed into $LIST"
  done
  # Fail if no interfaces were hashed or if any interface hashed as empty text.
  grep -q '\.hi$' "$LIST" || die "no .hi files hashed into $LIST"
  empty_digest="$(sha256 < /dev/null | cut -d' ' -f1)"
  ! grep -Eq "^$empty_digest  .*\\.(hi|dyn_hi|p_hi)\$" "$LIST" || die "$LIST hashes an interface as empty text"
  echo "$(wc -l < "$LIST") files hashed into $LIST"
  toolchain_record > "${LIST%.sha256}.toolchain"
  echo "toolchain recorded in ${LIST%.sha256}.toolchain"
}

# Compare NAME.toolchain records alongside two hash lists.
# With `quiet`, print nothing when they agree or either is absent.
toolchain_compare() {  # REF_LIST OTHER_LIST [quiet]
  local a="${1%.sha256}.toolchain" b="${2%.sha256}.toolchain" f
  for f in "$a" "$b"; do
    [ -r "$f" ] && continue
    [ "${3-}" = quiet ] || echo "   toolchain: no record $f"
    return 0
  done
  if diff -q "$a" "$b" >/dev/null; then
    [ "${3-}" = quiet ] || echo "   toolchain: the same ($(basename "$a"), $(basename "$b"))"
    return 0
  fi
  echo "   toolchain: differs ($(basename "$a") < > $(basename "$b"))"
  diff "$a" "$b" | grep '^[<>]' | sed 's/^/      /'
}

# Compare each hash list against REF_LIST, grouping differences by artifact
# category (program, shared, object, interface, archive, installed, distribution) and
# comparing sidecar .toolchain records. `run` names in $RUN_FAILED the legs
# whose build, hash or round did not end with exit 0.
verdict() {
  local ref="$1" fail=0 other name diffs build n cat sel c; shift
  [ -r "$ref" ] && [ -s "$ref" ] || { echo "verdict: reference $ref is missing, unreadable or empty"; exit 2; }
  for other in "$@"; do
    name="$(basename "$other" .sha256)"
    if [ ! -r "$other" ] || [ ! -s "$other" ]; then echo "MISSING: $name (no hash list)"; fail=1; continue; fi
    if diff -q "$ref" "$other" >/dev/null; then
      echo "IDENTICAL: $(basename "$ref" .sha256) vs $name ($(wc -l < "$other") files)"
      toolchain_compare "$ref" "$other" quiet; continue
    fi
    fail=1
    # The path is the text after the two blanks that end the digest; it may itself hold blanks.
    diffs=$(diff "$ref" "$other" | sed -n -E 's/^[<>] [^ ]+  //p' | LC_ALL=C sort -u)
    n=$(printf '%s\n' "$diffs" | sed '/^$/d' | wc -l)
    echo "DIFFER: $(basename "$ref" .sha256) vs $name: $n file(s)"
    build=$(printf '%s\n' "$diffs" | grep '^dist-newstyle/' || true)
    for cat in program shared object interface archive installed distribution; do
      case "$cat" in
        program) sel=$(printf '%s\n' "$build" | grep -Ev '\.(o|hi|dyn_o|dyn_hi|p_o|p_hi|a|so|dylib)$' || true);;
        shared) sel=$(printf '%s\n' "$build" | grep -E '\.(so|dylib)$' || true);;
        object) sel=$(printf '%s\n' "$build" | grep -E '\.(o|dyn_o|p_o)$' || true);;
        interface) sel=$(printf '%s\n' "$build" | grep -E '\.(hi|dyn_hi|p_hi)$' || true);;
        archive) sel=$(printf '%s\n' "$build" | grep '\.a$' || true);;
        installed) sel=$(printf '%s\n' "$diffs" | grep -v '^dist-newstyle/' | grep -Ev '(^|/)bluehs/' || true);;
        distribution) sel=$(printf '%s\n' "$diffs" | grep -v '^dist-newstyle/' | grep -E '(^|/)bluehs/' || true);;
      esac
      c=$(printf '%s\n' "$sel" | sed '/^$/d' | wc -l)
      [ "$c" -gt 0 ] && { echo "   $cat: $c"; printf '%s\n' "$sel" | sed '/^$/d' | head -8 | sed 's/^/      /'; }
    done
    toolchain_compare "$ref" "$other"
  done
  for name in ${RUN_FAILED-}; do echo "FAILED: $name (the leg did not end with exit 0; see its log)"; fail=1; done
  echo "result: $([ $fail -eq 0 ] && echo PASS || echo FAIL)"
  exit $fail
}

# An edit of the round: the pragma as first line, or the marker as last line. Each
# file is saved first and put back as bytes, so neither the index nor a change made
# meanwhile is touched: a file that no longer holds the edit is left as it is.
# An edit can be made on top of another: ROUND_SAVES holds the saved copies of the
# edits below the last one, whose copies are in ROUND_SAVE.
ROUND_SAVE=""; ROUND_SAVES=()
round_edit() {  # pragma|marker FILE...
  local f kind="$1"; shift
  [ -z "$ROUND_SAVE" ] || ROUND_SAVES+=("$ROUND_SAVE")
  ROUND_SAVE="$(mktemp -d "${TMPDIR:-/tmp}/check-reproducible-build.XXXXXX")" || die "mktemp failed"
  for f in "$@"; do
    # The edit is made on the saved copy, so the bytes that are put back are the ones the edit was made from.
    mkdir -p "$ROUND_SAVE/orig/$(dirname "$f")" "$ROUND_SAVE/edit/$(dirname "$f")" && cp "$f" "$ROUND_SAVE/orig/$f" \
      && case "$kind" in
           pragma) printf '%s\n' "$O0_PRAGMA" && cat "$ROUND_SAVE/orig/$f";;
           marker) cat "$ROUND_SAVE/orig/$f" && printf '%s\n' "$MARKER";;
         esac > "$ROUND_SAVE/edit/$f" || die "cannot save $f in $ROUND_SAVE"
    [ -z "$(tail -c 1 "$ROUND_SAVE/orig/$f")" ] || die "$f does not end with a newline"
  done
  for f in "$@"; do
    # A file that was changed after it was saved is not overwritten.
    cmp -s "$f" "$ROUND_SAVE/orig/$f" || die "$f changed while the round saved the files; it is left as it is"
    printf '%s\n' "$f" >> "$ROUND_SAVE/files" || die "cannot record $f in $ROUND_SAVE/files"
    cat "$ROUND_SAVE/edit/$f" > "$f" || die "cannot edit $f"
  done
}
round_restore() {  # undo the last edit
  local f rc=0
  [ -n "$ROUND_SAVE" ] || return 0
  if [ -f "$ROUND_SAVE/files" ]; then
    while IFS= read -r f; do
      if cmp -s "$f" "$ROUND_SAVE/edit/$f"; then cat "$ROUND_SAVE/orig/$f" > "$f" || rc=1
      else
        echo "check-reproducible-build: $f no longer holds the edit of the round; left as it is (its bytes before the edit: $ROUND_SAVE/orig/$f)" >&2
        rc=1
      fi
    done < "$ROUND_SAVE/files"
  fi
  [ $rc -ne 0 ] || rm -rf "$ROUND_SAVE"
  ROUND_SAVE=""
  if [ ${#ROUND_SAVES[@]} -gt 0 ]; then
    ROUND_SAVE="${ROUND_SAVES[${#ROUND_SAVES[@]}-1]}"; unset "ROUND_SAVES[${#ROUND_SAVES[@]}-1]"
  fi
  return $rc
}
round_restore_all() {
  local rc=0
  while [ -n "$ROUND_SAVE" ]; do round_restore || rc=1; done
  return $rc
}
# An interface holds the hash of its source, so the interface of every edited module must differ after the edit;
# if it does not, the build did not compile the file and the revert that follows would prove nothing. This holds
# for every copy that the lists name: the one in the build tree and, with DIR, the installed one. The edit build
# must also keep the copies it found: one that it adds or leaves out fails the round.
round_recompiled() {  # BEFORE.sha256 AFTER.sha256 FILE...
  local before="$1" after="$2" f m old new same; shift 2
  for f in "$@"; do
    m="$(basename "$f" .hs)"
    # The digest lines of the module's interface, one for each copy.
    old="$(grep -E "^[0-9a-f]+  .*/$m[.]hi\$" "$before")"
    new="$(grep -E "^[0-9a-f]+  .*/$m[.]hi\$" "$after")"
    [ -n "$new" ] || { echo "check-reproducible-build: $after names no interface $m.hi" >&2; return 1; }
    [ "$(printf '%s\n' "$old" | sed -E 's/^[0-9a-f]+  //')" = "$(printf '%s\n' "$new" | sed -E 's/^[0-9a-f]+  //')" ] \
      || { echo "check-reproducible-build: $before and $after do not name the same copies of the interface $m.hi" >&2; return 1; }
    same="$(printf '%s\n' "$new" | grep -Fx -f <(printf '%s\n' "$old") | head -1)"
    [ -z "$same" ] || { echo "check-reproducible-build: after the edit of $f the interface ${same#*  } is unchanged" >&2; return 1; }
  done
}

# In-place rebuild round: no-op rebuild, plus (on GHC >= 9.12) a comment edit
# of $LEAF and its revert, then a build with $MIXED_O0 at -O0 and, on top of it,
# a comment edit of $MIXED and its revert, hashing each step into
# $OUT/NAME-STEP.sha256 and ending with the verdict of each revert against the
# state before its edit: the rebuild, and mixed-base. Without mixed-base no module
# of the compared builds would have -O0. Choose a shorter plan with $REBUILD_STEPS and the build command
# with $BUILD_CMD.
rebuild_round() {  # NAME [DIR...]
  local name="$1" steps="${REBUILD_STEPS:-}" step t0 rc prev="" f files="" failed=0; shift
  mkdir -p "$OUT" || die "cannot create $OUT"
  if [ -z "$steps" ]; then
    if ghc_deterministic; then steps="rebuild edit revert mixed-base mixed-edit mixed-revert"
    else steps=rebuild; echo "GHC $("$GHC" --numeric-version): below 9.12 the round is the rebuild with nothing changed alone"; fi
  fi
  # A revert without its edit, or an edit without the rebuild before it, would compare nothing.
  case "$steps" in
    rebuild|"rebuild edit revert"|"rebuild edit revert mixed-base mixed-edit mixed-revert") ;;
    *) die "REBUILD_STEPS='$steps': the plans are 'rebuild', 'rebuild edit revert' and 'rebuild edit revert mixed-base mixed-edit mixed-revert'";;
  esac
  for step in $steps; do
    case $step in edit) files="$LEAF";; mixed-edit) files="$MIXED";; *) continue;; esac
    for f in $files; do
      [ -f "$f" ] || die "$f not found"
      git diff --quiet HEAD -- "$f" || die "$f differs from HEAD; the round edits it and puts it back"
    done
  done
  project_flags
  # Armed only now, after the checks: an exit before the first edit changes no file.
  trap round_restore_all EXIT; trap 'exit 130' INT; trap 'exit 143' TERM HUP
  for step in $steps; do
    case $step in
      edit) files="$LEAF"; round_edit marker $files;;
      mixed-base) files="$MIXED_O0"; round_edit pragma $files;;
      mixed-edit) files="$MIXED"; round_edit marker $files;;
      revert|mixed-revert) round_restore || die "$name-$step: the marker edit could not be undone";;
    esac
    t0=$(date +%s); rc=0
    if [ -n "${BUILD_CMD:-}" ]; then bash -c "$BUILD_CMD"
    else LIBRARY_PATH="$SOLVERS${LIBRARY_PATH:+:$LIBRARY_PATH}" "${CABAL_CMD[@]}" build "${FLAGS[@]}" all; fi \
      > "$OUT/$name-$step.log" 2>&1 || rc=$?
    echo "$name-$step: exit $rc, $(( $(date +%s) - t0 )) s"
    [ $rc -eq 0 ] || { tail -30 "$OUT/$name-$step.log"; die "$name-$step build failed"; }
    "$SELF" hash "$OUT/$name-$step.sha256" "$@" || die "$name-$step: hashing the build failed"
    case $step in
      edit|mixed-base|mixed-edit) round_recompiled "$OUT/$name-$prev.sha256" "$OUT/$name-$step.sha256" $files \
        || die "$name-$step: the build did not compile the edited file";;
    esac
    prev=$step
  done
  round_restore_all || die "$name: the -O0 pragma could not be taken out again"
  case "$steps" in *" revert"*) "$SELF" verdict "$OUT/$name-rebuild.sha256" "$OUT/$name-revert.sha256" || failed=1;; esac
  case "$steps" in *" mixed-revert") "$SELF" verdict "$OUT/$name-mixed-base.sha256" "$OUT/$name-mixed-revert.sha256" || failed=1;; esac
  return $failed
}

# Run the full check in $OUT/legs. Each leg DIR-jN is a detached worktree at
# HEAD built with N jobs of Cabal and GHC (make itself runs one job a CPU on
# every leg) and hashed with inst; serial legs (N=1)
# also run rebuild_round. The reference leg (first in $LEGS) finishes its
# initial build before the remaining legs run (up to $REPRO_JOBS at once,
# defaulting to 1 per 6 GB RAM plus 256 MB a CPU, no more than the CPUs) so they share the
# populated Cabal store.
repro_jobs_default() {  # NCPU
  local kb limit
  kb=$(awk '/^MemTotal:/ {print $2}' /proc/meminfo 2>/dev/null)
  [ -n "$kb" ] || kb=$(( $(sysctl -n hw.memsize 2>/dev/null || echo 0) / 1024 ))
  # In a container the cgroup limit can be lower: v2, then v1, as src/comp/default-ghc-jobs.sh reads them.
  limit=$(cat /sys/fs/cgroup/memory.max 2>/dev/null || cat /sys/fs/cgroup/memory/memory.limit_in_bytes 2>/dev/null)
  if [ "$limit" -ge 1024 ] 2>/dev/null && [ "$kb" -gt $((limit / 1024)) ]; then kb=$((limit / 1024)); fi
  # One leg: 6 GB, and 256 MB for each CPU that its make and compiler jobs can use (up to 64).
  kb=$(( kb / (6 * 1024 * 1024 + ($1 < 64 ? $1 : 64) * 256 * 1024) )); [ "$kb" -le "$1" ] || kb="$1"
  [ "$kb" -ge 1 ] && echo "$kb" || echo 1
}
run_checks() {
  local t f e legs="" ref jobs ncpu name refpid commit set_vars="" bad="" started="" stopped="" mixed="" lists=()
  for t in "${CABAL_CMD[0]}" "$GHC" git make; do command -v "$t" >/dev/null || die "$t not found"; done
  ghc_deterministic \
    || echo "GHC $("$GHC" --numeric-version): below 9.12 the project compiles each package serially (cabal.project), so the legs vary cabal's package jobs, not GHC's parallelism, and the in-place round is the rebuild with nothing changed alone"
  git diff --quiet HEAD -- || die "the checkout differs from HEAD (git diff HEAD); the legs check out HEAD"
  [ -e cabal.project.local ] && die "cabal.project.local exists; it would not reach the legs, which write their own"
  for f in $LEAF $MIXED; do [ -f "$f" ] || die "$f not found"; done
  # One commit for every leg, also when HEAD moves while the legs run.
  commit="$(git rev-parse --verify 'HEAD^{commit}')" || die "HEAD names no commit"
  for name in ${LEGS:-c-j1 a-j1 c-j16 c-j64 a-j64 d-j64}; do
    [[ "$name" =~ ^[A-Za-z0-9._]+-j[1-9][0-9]*$ ]] || die "leg '$name': a leg is DIR-jN, N a job count from 1"
    case " $legs " in *" $name "*) die "leg '$name' is named twice";; esac
    legs="${legs:+$legs }$name"
  done
  ref="${legs%% *}"
  ncpu=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)
  jobs="${REPRO_JOBS:-$(repro_jobs_default "$ncpu")}"
  [[ "$jobs" =~ ^[1-9][0-9]*$ ]] || die "REPRO_JOBS='$jobs' is not a whole number from 1"
  # A leg is the default build of its own checkout. Inherited by make, these would send every leg to one install
  # or work directory, or to another project; the round's plan and build command are the run's own.
  for t in PREFIX BUILDDIR BSC_BUILD CABAL_PROJECT MAKEFLAGS MFLAGS REBUILD_STEPS BUILD_CMD REUSE_WORK; do
    printenv "$t" > /dev/null 2>&1 && set_vars="$set_vars $t"
  done
  [ -z "$set_vars" ] || echo "reproducible-build: not passed on to the legs:$set_vars"
  unset PREFIX BUILDDIR BSC_BUILD CABAL_PROJECT MAKEFLAGS MFLAGS REBUILD_STEPS BUILD_CMD REUSE_WORK
  OUT="$(abs "${OUT:-$TOP/determinism-results/$(date -u +%Y%m%dT%H%M%SZ)}")"
  mkdir -p "$OUT" || die "cannot create $OUT"
  OUT="$(cd "$OUT" && pwd -P)" || die "cannot enter $OUT"
  case "$OUT" in *[[:space:]]*) die "\$OUT ($OUT) has white space in its path; the legs build below it and make does not allow that";; esac
  # Lists, exit codes and checkouts of an earlier run would be read as this run's.
  [ -z "$(ls -A "$OUT")" ] || die "$OUT is not empty; a run needs a new or empty directory"
  # Without -p: a second run that passed the test above at the same moment fails here, so the legs are this run's alone.
  mkdir "$OUT/legs" 2> /dev/null || die "cannot create $OUT/legs; is another run using $OUT?"
  echo "$commit" > "$OUT/commit" || die "cannot write in $OUT"
  echo "reproducible-build: commit $commit, legs $legs, reference $ref, up to $jobs at once; results in $OUT"
  # One `git worktree` command of the run at a time: `git worktree add` reads the records of the other worktrees
  # and fails on one that another command is writing or removing at that moment.
  worktree() {  # the arguments of `git worktree`
    local rc=0 i=0
    # Not for more than a minute: a leg that is stopped while it holds the lock leaves it behind.
    until mkdir "$OUT/worktree.lock" 2> /dev/null || [ $i -ge 300 ]; do sleep 0.2; i=$((i + 1)); done
    git worktree "$@" || rc=$?
    rmdir "$OUT/worktree.lock" 2> /dev/null
    return $rc
  }
  # Remove one leg's checkout and its own worktree record. `git worktree prune` would also drop the record of
  # any other worktree whose directory is away for the moment.
  leg_remove() {  # DIR
    local dir="$1"
    [ -e "$dir" ] || return 0
    worktree remove --force "$dir" > /dev/null 2>&1 && return 0
    # A removal that was cut short leaves a directory that is no worktree any more, where git would find the
    # checkout around it. So the directory goes first, and git then drops the record that names it, no other.
    rm -rf "$dir"
    worktree remove --force "$dir" > /dev/null 2>&1
    return 0
  }
  # `hash` stops where a program of bsc.cabal is not built; this is for one that is built and not installed.
  for e in $(awk '/^executable[ \t]/ {print $2}' bsc.cabal); do REQUIRED="$REQUIRED ^inst/bin/$e\$"; done
  leg_complete() {  # LIST: 0 if it holds a file for every pattern of $REQUIRED
    local pat
    for pat in $REQUIRED; do
      # A file is a line with a digest. A `link:` or `mode:x` line is none: a link whose file is absent has one too.
      sed -n -E 's/^[0-9a-f]+  //p' "$1" | grep -Eq -- "$pat" || { echo "$1 holds no file that matches $pat"; return 1; }
    done
  }
  # Check out, build, install, and hash leg NAME (plus rebuild_round for j1).
  # Touches $OUT/NAME.built once hashed and writes exit code to $OUT/NAME.rc.
  leg_run() {
    local name="$1" dir n rc=0 t0 build
    dir="$OUT/legs/$name"; n="${name##*-j}"
    { worktree add --detach "$dir" "$commit" && git -C "$dir" submodule update --init --recursive; } > "$OUT/$name.checkout.log" 2>&1 \
      || { echo "$name: checkout failed ($OUT/$name.checkout.log)"; [ -n "${KEEP_LEGS:-}" ] || leg_remove "$dir"; echo 1 > "$OUT/$name.rc"; return 1; }
    # Cabal's job count: GHC takes its jobs from the semaphore of cabal.project, as in any build. An explicit -jN
    # would take the semaphore's place, so the leg adds it only where N exceeds the CPUs: with it GHC runs at most
    # one capability a CPU, while under the semaphore it runs one, with its own allocation area, for each job it holds.
    { printf 'jobs: %s\n' "$n" \
        && { [ "$n" -le "$ncpu" ] || printf 'if impl(ghc >= 9.12)\n  program-options\n    ghc-options: -j%s\n' "$n"; }
    } > "$dir/cabal.project.local" \
      || { echo "$name: cannot write cabal.project.local"; [ -n "${KEEP_LEGS:-}" ] || leg_remove "$dir"; echo 1 > "$OUT/$name.rc"; return 1; }
    # The runtime by its target in src/comp: `make install-bluehs` at the top would first walk install-src again.
    build="make -j$ncpu GHCJOBS=$n install-src && make -C src/comp GHCJOBS=$n install-extra && make -C src/comp GHCJOBS=$n install-bluehs"
    t0=$(date +%s)
    (cd "$dir" && bash -c "$build") > "$OUT/$name.log" 2>&1 || rc=$?
    echo "$name: build exit $rc, $(( $(date +%s) - t0 )) s"
    if [ $rc -eq 0 ]; then
      (cd "$dir" && ./inst/bin/bsc -v) >> "$OUT/$name.log" 2>&1 || true
      (cd "$dir" && ./util/check-reproducible-build.sh hash "$OUT/$name.sha256" inst) >> "$OUT/$name.log" 2>&1 || rc=$?
      [ $rc -ne 0 ] || leg_complete "$OUT/$name.sha256" >> "$OUT/$name.log" 2>&1 || rc=$?
    fi
    [ $rc -eq 0 ] && touch "$OUT/$name.built"
    if [ $rc -eq 0 ] && [ "$n" = 1 ]; then
      # REUSE_WORK=1: the round also rebuilds the runtime's libraries in place, not from scratch.
      (cd "$dir" && OUT="$OUT" BUILD_CMD="$build" REUSE_WORK=1 ./util/check-reproducible-build.sh rebuild "$name" inst) >> "$OUT/$name.log" 2>&1 || rc=$?
      echo "$name: round exit $rc"
    fi
    [ $rc -eq 0 ] || tail -15 "$OUT/$name.log" | sed "s/^/   $name: /"
    [ -n "${KEEP_LEGS:-}" ] || leg_remove "$dir"
    echo $rc > "$OUT/$name.rc"
    return $rc
  }
  live() {  # how many of the pids given are running
    local p c=0; for p in "$@"; do kill -0 "$p" 2>/dev/null && c=$((c + 1)); done; echo $c
  }
  # A leg runs until it writes its exit code. Its process id alone does not tell: once the leg has ended, the
  # system may give that number to another process.
  running() {  # how many of the legs in $started (NAME:PID) are running
    local e c=0
    for e in $started; do
      [ -e "$OUT/${e%%:*}.rc" ] || ! kill -0 "${e##*:}" 2>/dev/null || c=$((c + 1))
    done
    echo $c
  }
  stop_tree() {  # PID: end a process and those below it, and add to $stopped the ones that were running
    local kids k; kids="$(pgrep -P "$1" 2>/dev/null)"
    kill -TERM "$1" 2>/dev/null && stopped="$stopped $1"
    for k in $kids; do stop_tree "$k"; done
  }
  stop_run() {  # an interrupt: end the legs' builds, remove their checkouts, fail
    local e i=0
    trap - INT TERM HUP
    for e in $started; do [ -e "$OUT/${e%%:*}.rc" ] || stop_tree "${e##*:}"; done
    wait 2>/dev/null
    # `wait` covers the legs, not the builds below them. One that is still ending would write into a checkout
    # while it is removed, so give them up to ten seconds.
    while [ "$(live $stopped)" -gt 0 ] && [ $i -lt 10 ]; do sleep 1; i=$((i + 1)); done
    rmdir "$OUT/worktree.lock" 2> /dev/null
    [ -n "${KEEP_LEGS:-}" ] || for name in $legs; do leg_remove "$OUT/legs/$name"; done
    die "interrupted; the legs are stopped"
  }
  trap stop_run INT TERM HUP
  # Build the reference leg alone first to populate the shared store.
  leg_run "$ref" & refpid=$!; started="$ref:$refpid"
  while [ ! -e "$OUT/$ref.built" ] && [ "$(running)" -gt 0 ]; do sleep 10; done
  [ -e "$OUT/$ref.built" ] || { wait "$refpid"; die "the reference leg $ref failed; see $OUT/$ref.log"; }
  for name in $legs; do
    [ "$name" != "$ref" ] || continue
    while [ "$(running)" -ge "$jobs" ]; do sleep 10; done
    leg_run "$name" & started="$started $name:$!"
  done
  for e in $started; do wait "${e##*:}" || true; done
  trap - INT TERM HUP
  # Collect expected hash lists so any failed leg or round reports MISSING, and the legs
  # whose own exit code is not 0.
  for name in $legs; do
    [ "$(cat "$OUT/$name.rc" 2>/dev/null)" = 0 ] || bad="$bad $name"
    [ "$name" = "$ref" ] || lists+=("$OUT/$name.sha256")
  done
  for name in $legs; do
    [ "${name##*-j}" = 1 ] || continue
    lists+=("$OUT/$name-rebuild.sha256")
    ghc_deterministic || continue
    lists+=("$OUT/$name-revert.sha256"); mixed="$mixed $name"
  done
  [ ${#lists[@]} -gt 0 ] || die "nothing to compare: \$LEGS needs two legs, or one serial leg"
  echo; echo "toolchain of $ref:"; sed 's/^/   /' "$OUT/$ref.toolchain"
  # A mixed revert is the build with $MIXED_O0 at -O0, so it is compared with that state of the same leg.
  for name in $mixed; do
    echo "verdict of the mixed steps of $name:"
    "$SELF" verdict "$OUT/$name-mixed-base.sha256" "$OUT/$name-mixed-revert.sha256" \
      || case " $bad " in *" $name "*) ;; *) bad="$bad $name";; esac
  done
  echo "verdict against $ref (lists, records and logs in $OUT):"
  RUN_FAILED="$bad" "$SELF" verdict "$OUT/$ref.sha256" "${lists[@]}"
}

case "${1-}" in
  hash) [ $# -ge 2 ] || usage; set -eo pipefail; shift; hash_build "$@";;
  verdict) [ $# -ge 3 ] || usage; shift; verdict "$@";;
  toolchain) [ $# -eq 1 ] || usage; cd "$TOP" || exit 2; toolchain_record;;
  run) [ $# -eq 1 ] || usage; cd "$TOP" || exit 2; run_checks;;
  rebuild)
    [ $# -ge 2 ] || usage; name="$2"; shift 2; dirs=()
    for d in "$@"; do dirs+=("$(abs "$d")"); done
    OUT="$(abs "${OUT:-.}")"; cd "$TOP" || exit 2
    rebuild_round "$name" ${dirs[@]+"${dirs[@]}"};;
  *) usage;;
esac
