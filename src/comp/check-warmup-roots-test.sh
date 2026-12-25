#!/usr/bin/env bash
# check-warmup-roots.sh reads source text, so the ways an import can be
# present in the text and yet inactive are kept here: the checker is run
# on a small fixture tree and must name exactly the roots listed below.
set -euo pipefail
checker="$(cd "$(dirname "$0")" && pwd)/check-warmup-roots.sh"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/src/comp" "$tmp/src/Parsec" "$tmp/src/vendor/htcl" \
         "$tmp/src/vendor/stp/HaskellIfc" "$tmp/src/vendor/yices/v2.6/HaskellIfc"
cp "$checker" "$tmp/src/comp/"
cd "$tmp/src/comp"

# Roots that do import Warmup, and one module that is not a root.
printf 'module Good where\nimport Warmup ()\n' > Good.hs
printf 'module NotRoot where\nimport qualified Good\n' > NotRoot.hs
printf 'module Inline {- a note -} where\nimport {- why -} Warmup ()\n' > Inline.hs
printf 'Prose.\n\n> module Bird where\n> import Warmup ()\n\n import Good\n' > Bird.lhs
printf 'Prose.\n\\begin{code}\nmodule Latex where\nimport Warmup ()\n\\end{code}\nimport Good\n' > Latex.lhs

# Roots whose only import of Warmup, or of another module, is inactive.
printf 'module InComment where\n{-\nimport Warmup ()\n-}\n' > InComment.hs
printf 'module Nested where\n{- {- -}\nimport Warmup ()\n-}\n' > Nested.hs
printf 'module InCpp where\n#if 0\nimport Warmup ()\n#endif\n' > InCpp.hs
printf 'module HiddenHome where\n{-\nimport Good\n-}\n' > HiddenHome.hs
printf '> module BirdProse where\n\nimport Warmup ()\n' > BirdProse.lhs
printf '\\begin{code}\nmodule LatexProse where\n\\end{code}\nimport Warmup ()\n' > LatexProse.lhs

expected='root module without import Warmup: src/comp/BirdProse.lhs
root module without import Warmup: src/comp/HiddenHome.hs
root module without import Warmup: src/comp/InComment.hs
root module without import Warmup: src/comp/InCpp.hs
root module without import Warmup: src/comp/LatexProse.lhs
root module without import Warmup: src/comp/Nested.hs'

status=0
actual=$(bash ./check-warmup-roots.sh 2>/dev/null) || status=$?
if [ "$status" != 1 ] || [ "$actual" != "$expected" ]; then
    echo "check-warmup-roots.sh: exit status $status, and it named:" >&2
    echo "$actual" >&2
    echo "expected exit status 1, naming:" >&2
    echo "$expected" >&2
    exit 1
fi
echo "check-warmup-roots.sh names the 6 inactive-import roots of the fixture"
