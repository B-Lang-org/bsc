#!/bin/sh
# Exercise test selection and timing refresh without a compiler or DejaGnu.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
suite="$tmp/testsuite"
mkdir -p "$suite/scripts"
cp "$root"/scripts/*.pl "$suite/scripts/"
cd "$suite"
export LC_ALL=C
unset RUN_TESTCASES_IN_ORDER_OF_TIME SKIP_SLOWEST_TESTCASES tool
run_make() {
    make -s -f "$root/suitemake.mk" CONFDIR="$suite" TEST_OSTYPE=Linux "$@"
}
reject() {
    if run_make run-tests-setup "$@" > "$tmp/log" 2>&1; then
        echo "Unexpected success for $*" >&2
        exit 1
    fi
    test ! -e all_tests.mk.paths && test ! -e all_tests.mk.new
}

mkdir -p config lib bsc.x/config bsc.x/lib bsc.x/bsc.inner
touch site.exp config/unix.exp lib/bsc.exp
reject
touch bsc.x/config/c.exp bsc.x/lib/l.exp bsc.x/bsc.inner/i.exp
run_make run-tests-setup
cp all_tests.mk "$tmp/default"
test "$(tr ' ' '\n' < all_tests.mk | grep '\.exp$' | sort)" = "$(find ./bsc.x -name '*.exp' | sort)"
for ordered in 0 1; do
    export RUN_TESTCASES_IN_ORDER_OF_TIME=$ordered
    run_make run-tests-setup tool=
    cmp "$tmp/default" all_tests.mk
    run_make run-tests-setup tool=./bsc.x/lib/
    test "$(cat all_tests.mk)" = 'ALL_TESTS := ./bsc.x/lib/l.exp'
    for scope in config lib 0 bsc.x.lib 'bsc.*' missing; do
        reject "tool=$scope"
    done
done
touch bsc.x/lib/duplicate.exp
reject
rm bsc.x/lib/duplicate.exp
mkdir "$tmp/bin"
printf '%s\n' '#!/bin/sh' 'echo ./bsc.x/lib/l.exp' 'exit 1' > "$tmp/bin/find"
chmod +x "$tmp/bin/find"
PATH="$tmp/bin:$PATH" reject

export SKIP_SLOWEST_TESTCASES=1
for history in '' 'invalid row' 'NaN bsc.x/lib' '-1 bsc.x/lib'; do
    printf '%s' "$history" > timing.txt
    run_make run-tests-setup
    cmp "$tmp/default" all_tests.mk
done
unset SKIP_SLOWEST_TESTCASES
printf '%s\n' '9 bsc.x/config' '100 bsc.x/lib' '20 bsc.other' > timing.txt
run_make run-tests-setup
test "$(cat all_tests.mk)" = 'ALL_TESTS := ./bsc.x/lib/l.exp ./bsc.x/bsc.inner/i.exp ./bsc.x/config/c.exp'
(cd bsc.x && run_make run-tests-setup)
test "$(cat all_tests.mk)" = 'ALL_TESTS := ./lib/l.exp ./bsc.inner/i.exp ./config/c.exp'

cp timing.txt "$tmp/old"
run_make generate-stats STATS_FILE= > "$tmp/stats"
cmp "$tmp/old" timing.txt
: > time.out
run_make generate-stats > "$tmp/stats"
cmp "$tmp/old" timing.txt
printf '%s\n' 'check_runtest, 0, 1, 2' 'bad, row, in, file' > time.out
run_make generate-stats > "$tmp/stats"
cmp "$tmp/old" timing.txt
printf '%s\n' 'check_test, 0, 0, 0, /testsuite/bsc.x/lib' \
    'check_test, 0, NaN, 0, /testsuite/bsc.x/lib' >> time.out
run_make generate-stats > "$tmp/stats"
test "$(awk '{print $1, $2}' timing.txt)" = "$(printf '%s\n' '0.0 bsc.x/lib' '9 bsc.x/config' '20 bsc.other')"
