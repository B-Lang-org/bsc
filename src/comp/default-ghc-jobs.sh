#!/bin/sh
# Print the default for GHCJOBS, the number of modules GHC compiles in
# parallel: the number of logical CPUs available to this process, at
# most 16 (see the Makefile for the measurement), and at most what the
# machine's memory allows.
#
# The Makefile caps GHC's heap at 3 GB plus 1 GB per job (GHCMAXHEAP),
# so that a runaway compile fails with a heap overflow and does not
# invoke the OOM killer.  A cap above what the machine has cannot do
# that, so the job count is limited to keep the cap within 3/4 of the
# memory available: physical memory, or the cgroup limit if that is
# lower (a container).  The answer is 1 when memory is that short or
# the CPUs cannot be counted.  When the memory cannot be read, the CPU
# count alone decides.

n=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null)
[ "$n" -ge 1 ] 2>/dev/null || n=1
[ "$n" -le 16 ] || n=16

# Physical memory in kB: Linux, then macOS.
kb=$(awk '/^MemTotal:/ { print $2 }' /proc/meminfo 2>/dev/null)
if [ -z "$kb" ]; then
    bytes=$(sysctl -n hw.memsize 2>/dev/null)
    [ "$bytes" -ge 1024 ] 2>/dev/null && kb=$((bytes / 1024))
fi

# cgroup memory limit in bytes: v2, then v1.  With no limit set, the v2
# file holds "max" and the v1 file a number above any physical memory.
limit=$(cat /sys/fs/cgroup/memory.max 2>/dev/null ||
        cat /sys/fs/cgroup/memory/memory.limit_in_bytes 2>/dev/null)
if [ "$limit" -ge 1024 ] 2>/dev/null && [ "$kb" -gt $((limit / 1024)) ] 2>/dev/null; then
    kb=$((limit / 1024))
fi

if [ "$kb" -ge 1 ] 2>/dev/null; then
    # floor(3/4 of the memory in GB) - 3
    max=$((kb * 3 / 4194304 - 3))
    [ "$max" -ge 1 ] || max=1
    [ "$n" -le "$max" ] || n=$max
fi

echo "$n"
