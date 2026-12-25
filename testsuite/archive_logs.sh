#!/bin/sh

# The top-level "make check" writes bsc.log and bsc.sum.  A run in one
# directory (localcheck and the parallel targets) writes testrun.log and
# testrun.sum there.  '*.log' takes testrun.log and the logs that a test
# driver writes itself, and '*.out' the output of the test programs.
find . \
    -name bsc.log -o \
    -name bsc.sum -o \
    -name '*.log' -o \
    -name '*.out' -o \
    -name '*.diff-out' -o \
    -name '*.bsc-out' -o \
    -name '*.bsc-ccomp-out' -o \
    -name '*.bsc-vcomp-out' -o \
    -name '*.cxx-comp-out' -o \
    -name '*.bsc-sched-out' |
    tar zcf logs.tar.gz -T -
