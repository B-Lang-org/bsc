#!/bin/sh
# A Verilog filter for the link regeneration tests: it leaves the file
# as it is, and fails while a file named vfilter.fail exists.
test ! -e vfilter.fail
