#!/usr/bin/env bash
# Usage: check_bin_format_tags.sh <base> <head>
#
# The .bo and .ba readers decide compatibility by the header tag alone.
# Changing a format under the same tag can cause an internalError when
# reading an old file, instead of a request to recompile.
#
# CI compares the target tip with the test merge of a pull request.
# For a push to the default branch it compares the old and new tips.
# For a manual comparison of divergent branches we use their merge base.
#
# If a file in a format's row changes, advance its bsc-KIND-YYYYMMDD-N
# tag somewhere in the range. Keep the counter width fixed on one date.
# A reader compares only as many bytes as its own tag is long, so the
# new tag must also be distinct from all earlier tags in both directions:
# neither may be a prefix of the other.
#
# For byte-neutral changes with no tag change, put the relevant Git
# trailer(s) on each non-merge commit that touches that format:
#
#   Bin-format: bo-unchanged
#   Bin-format: ba-unchanged
#
# Exit 0 for success, 1 for a rule violation, 2 for an invalid input
# or a failure to perform the check.

set -euo pipefail
export LC_ALL=C

# Each row names a format, its tag file, and other inputs in src/comp.
# This is a heuristic: a change elsewhere can still change the bytes.
# BinData writes PrimOp by number and VWireInfo and VPathInfo by position.
# GenABin also writes RuleConflictType, VTri, VOp and VDType by number,
# and the fields of Flags in order.
formats() {
    check bo GenBin.hs  BinData.hs Prim.hs VModInfo.hs
    check ba GenABin.hs BinData.hs Prim.hs VModInfo.hs ADumpScheduleInfo.hs Verilog.hs Flags.hs
}

die() {
    echo "check_bin_format_tags: $*" >&2
    exit 2
}

if [[ $# != 2 || -z $1 || -z $2 ]]; then
    die "Usage: $0 <base> <head>"
fi

BASE=$(git rev-parse --verify --quiet --end-of-options "$1^{commit}") \
    || die "cannot find a commit for <base> '$1'"
HEAD=$(git rev-parse --verify --quiet --end-of-options "$2^{commit}") \
    || die "cannot find a commit for <head> '$2'"
shallow=$(git rev-parse --is-shallow-repository) || die "cannot check repository depth"
[[ $shallow == false ]] || die "the check requires the full history"

common=$(git merge-base "$BASE" "$HEAD") || die "cannot find a merge base for '$1' and '$2'"
if [[ $common != "$BASE" ]]; then
    BASE=$common
    echo "note: $1 is not an ancestor of $2; checking from their merge base $BASE"
fi

# Match the binding itself, ignoring tag examples in comments.
binding='header[[:blank:]]*='
literal='(B\.unpack[[:blank:]]*\$[[:blank:]]*TE\.encodeUtf8[[:blank:]]*\$[[:blank:]]*)?T\.pack'
header_tag="$binding[[:blank:]]*$literal"'[[:blank:]]*"([^"]+)"[[:blank:]]*(--.*)?$'

tag_in() {
    local rev=$1 file=$2 kind=$3 line tag
    line=$(git show "$rev:$file" | sed -n "/^$binding/p") || die "cannot read $file at $rev"
    [[ $line != *$'\n'* && $line =~ ^$header_tag ]] \
        || die "expected exactly one 'header = ... T.pack \"...\"' line in $file at $rev"
    tag=${BASH_REMATCH[2]}
    [[ $tag == "bsc-$kind-"?* ]] || die "the tag '$tag' in $file at $rev is not a .$kind tag"
    printf '%s\n' "$tag"
}

earlier_tags() {
    # Follow both parents of merges, including branches whose tag was
    # discarded when resolving a conflict.
    git log --no-color --no-ext-diff --no-textconv --no-renames --format= \
        --root -p -m --full-history -G"^$binding" "$BASE" -- ":(top)$1" \
        | sed -nE "s/^[-+]$header_tag/\\2/p" | sort -u
}

check_bump() {
    local kind=$1 file=$2 previous=$3 new=$4 earlier old
    earlier=$(earlier_tags "$file") || die "cannot read the history of $file"
    while IFS= read -r old; do
        [[ -n $old ]] || continue
        if [[ $new == "$old"* || $old == "$new"* ]]; then
            echo "FAIL: the new .$kind tag '$new' is equal to, a prefix of, or an"
            echo "      extension of the earlier tag '$old'. Choose another tag in $file."
            return 1
        fi
    done <<< "$earlier"

    [[ $new =~ ^bsc-$kind-[0-9]{8}-[0-9]+$ ]] \
        || die "expected bsc-$kind-YYYYMMDD-N in $file, found '$new'"
    if [[ ${previous%-*} == "${new%-*}" && ${#previous} != ${#new} ]]; then
        echo "FAIL: keep the same counter width for ${new%-*} ($previous -> $new)"
        return 1
    fi
    if [[ $new < $previous ]]; then
        echo "FAIL: the .$kind tag must advance beyond $previous, found '$new'"
        return 1
    fi
}

has_trailer() {
    local values
    values=$(git log -1 --no-notes --format='%(trailers:key=Bin-format,valueonly,unfold)' "$1") \
        || die "cannot read the commit message of $1"
    grep -ixE "[[:blank:]]*$2-unchanged[[:blank:]]*" <<< "$values" > /dev/null
}

show_commit() {
    git log -1 --no-notes --format='          %h %s' "$1" || die "cannot describe commit $1"
}

fail=0
check() {
    local kind=$1 tagfile=src/comp/$2 f paths=() touched
    # The tag file is itself an input to the format.
    shift
    for f in "$@"; do
        paths+=(":(top)src/comp/$f")
    done
    touched=$(git diff --no-relative --no-renames --name-only "$BASE" "$HEAD" -- "${paths[@]}") \
        || die "cannot compare .$kind files between $BASE and $HEAD"
    [[ -n $touched ]] || return 0
    touched=${touched//$'\n'/ }

    # A newly introduced format has no tag at the base.
    local at_base t_base= t_head
    at_base=$(git ls-tree --full-tree "$BASE" -- "$tagfile") \
        || die "cannot list $tagfile at $BASE"
    if [[ -n $at_base ]]; then
        t_base=$(tag_in "$BASE" "$tagfile" "$kind") || exit 2
        [[ $t_base =~ ^bsc-$kind-[0-9]{8}-[0-9]+$ ]] \
            || die "expected bsc-$kind-YYYYMMDD-N in $tagfile at $BASE, found '$t_base'"
    fi
    t_head=$(tag_in "$HEAD" "$tagfile" "$kind") || exit 2

    if [[ $t_base != "$t_head" ]]; then
        if check_bump "$kind" "$tagfile" "$t_base" "$t_head"; then
            echo "ok: the .$kind tag changed (${t_base:-no tag} -> $t_head) with: $touched"
        else
            fail=1
        fi
        return 0
    fi

    local commits c missing=()
    commits=$(git rev-list --full-history --no-merges "$BASE..$HEAD" -- "${paths[@]}") \
        || die "cannot list the commits that touch .$kind files"
    for c in $commits; do
        has_trailer "$c" "$kind" || missing+=("$c")
    done
    if [[ -n $commits && ${#missing[@]} == 0 ]]; then
        echo "note: the .$kind tag is unchanged ($t_head) with: $touched"
        echo "      accepted via 'Bin-format: $kind-unchanged' trailers on:"
        for c in $commits; do
            show_commit "$c"
        done
        return 0
    fi
    echo "FAIL: the .$kind format tag is still '$t_head', but these files changed:"
    echo "          $touched"
    echo "      If the serialized format changed, change the tag in $tagfile."
    echo "      If a commit provably did not change it, say so with a trailer"
    echo "      in the last paragraph of that commit's message:"
    echo "          Bin-format: $kind-unchanged"
    if [[ -z $commits ]]; then
        echo "      The change comes only from a merge. No commit can carry the trailer."
    else
        echo "      Commits that touch these files without the trailer:"
        for c in "${missing[@]}"; do
            show_commit "$c"
        done
    fi
    fail=1
}

formats
if [[ $fail == 0 ]]; then
    echo "bin-format tag gate: OK"
fi
exit "$fail"
