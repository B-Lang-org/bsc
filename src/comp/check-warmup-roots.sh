#!/usr/bin/env bash
# Every root module of the compiler's build must import Warmup. A root is a
# module whose imports name no other module of the build; nothing makes it
# compile after Warmup, so the barrier Warmup.hs provides for a deterministic
# parallel build (see its header) reaches it only through its own import.
# The generated modules (Warmup, BuildVersion, BuildSystem) do not count as
# imports of the build, so a clean tree and a built one give the same
# answer. Exits 1 naming the roots that lack the import.
set -euo pipefail
cd "$(dirname "$0")/../.."
dirs="src/comp src/Parsec src/vendor/htcl src/vendor/stp/HaskellIfc src/vendor/yices/v2.6/HaskellIfc"
find $dirs \( -name '*.hs' -o -name '*.lhs' \) -exec awk '
BEGIN { generated["Warmup"]; generated["BuildVersion"]; generated["BuildSystem"] }
FNR == 1 { file = FILENAME; sub(/\.l?hs$/, "", file); n = split(file, p, "/"); name[FILENAME] = p[n] }
# Only active code counts, so that an inactive import neither hides a root
# nor stands for its import of Warmup. Dropped here, before the rules below:
# text in {- -} comments (they nest), the prose of a literate file (lines
# without a bird track and outside \begin{code}), and any import under a
# CPP conditional. Where this cannot tell, it errs towards naming a module.
FNR == 1 { nmods++; depth = 0; cpp = 0; code = 0; lit = (FILENAME ~ /\.lhs$/) }
/^#[ \t]*if/ { cpp++; next }
/^#[ \t]*endif/ { if (cpp > 0) cpp--; next }
/^#/ { next }
lit && /^\\begin\{code\}/ { code = 1; next }
lit && /^\\end\{code\}/ { code = 0; next }
lit && !code && !/^>/ { next }
{
    s = $0; t = ""; if (lit && !code) sub(/^>/, " ", s)
    while (s != "") {
        o = index(s, "{-"); c = index(s, "-}")
        if (depth > 0) {
            if (o > 0 && (c == 0 || o < c)) { depth++; s = substr(s, o + 2) }
            else if (c > 0) { depth--; s = substr(s, c + 2) }
            else s = ""
        } else if (o > 0) { t = t substr(s, 1, o - 1) " "; depth++; s = substr(s, o + 2) }
        else { t = t s; s = "" }
    }
    if (cpp > 0 && t ~ /^[ \t]*import[ \t]/) t = ""
    $0 = t
}
# the declared module name (hierarchical ones live under src/comp/Parser)
/^>?[ \t]*module[ \t]+[A-Z][A-Za-z0-9_.\047]*/ && !(FILENAME in declared) {
    s = $0; sub(/^>?[ \t]*module[ \t]+/, "", s); sub(/[^A-Za-z0-9_.\047].*$/, "", s); declared[FILENAME] = 1; name[FILENAME] = s
}
/^>?[ \t]*import[ \t]/ {
    s = $0; sub(/^>?[ \t]*import[ \t]+/, "", s)
    sub(/^\{-#[^#]*#-\}[ \t]*/, "", s); sub(/^safe[ \t]+/, "", s); sub(/^qualified[ \t]+/, "", s); sub(/^"[^"]*"[ \t]+/, "", s)
    sub(/[^A-Za-z0-9_.\047].*$/, "", s)
    if (s != "") imports[FILENAME, s] = 1
}
END {
    for (f in name) modules[name[f]] = f
    for (f in name) {
        m = name[f]
        # a generated module that is present, such as a kept BuildVersion.hs,
        # is a root like any other
        if (m == "Warmup") continue
        root = 1
        for (key in imports) { split(key, k, SUBSEP); if (k[1] != f) continue
            if ((k[2] in modules) && !(k[2] in generated)) { root = 0; break } }
        if (!root) continue
        roots++
        if (!((f, "Warmup") in imports)) { missing++; print "root module without import Warmup: " f }
    }
    printf "%d modules, %d roots, %d without import Warmup\n", nmods, roots + 0, missing + 0 > "/dev/stderr"
    exit missing > 0
}' {} + | LC_ALL=C sort
