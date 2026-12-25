# include file to do make clean
# very gnu-make-specific
# version2

TEST_OSTYPE ?= $(shell $(CONFDIR)/../platform.sh ostype)
ifneq ($(TEST_OSTYPE), $(findstring $(TEST_OSTYPE), Linux Darwin))
  $(error TEST_OSTYPE environment not recognized: $(TEST_OSTYPE))
endif

TEST_MACHTYPE ?= $(shell $(CONFDIR)/../platform.sh machtype)
# TODO: Test for expected architectures?

MAKEFLAGS += --no-print-directory

# Make sure that the environments are consistent
LC_ALL = en_US.UTF-8
export LC_ALL

# Immediate subdirs with Makefiles, so we can recurse into them
SUBDIRS ?= $(dir $(wildcard */Makefile))

# For testing a release, setup a group of variables
TEST_RELEASE ?= $(CONFDIR)/../inst

# The following can also be defined (=0 or =1)
#
# VTEST = Whether to run Verilog backend tests (default =1)
# CTEST = Whether to run Bluesim backend tests (default =1)
# SYSTEMCTEST = Whether to run SystemC backend tests (default =1)
#         (Set this to 0 if libsystemc is not available)
# DO_INTERNAL_CHECKS = Whether to sanity check generated files (default =0)
#         (Set this to 0 if developer tools not installed)

TEST_BSDIR   ?= $(TEST_RELEASE)/lib
BLUESPECDIR = $(realpath $(TEST_BSDIR))
export BLUESPECDIR

TEST_BSC     ?= $(TEST_RELEASE)/bin/bsc
TEST_BLUETCL ?= $(TEST_RELEASE)/bin/bluetcl

# This tool will only be used if it exists
TEST_SHOWRULES ?= $(TEST_RELEASE)/bin/showrules

# These only need to exist when DO_INTERNAL_CHECKS=1
TEST_BSC2BSV  ?= $(TEST_RELEASE)/bin/bsc2bsv
TEST_DUMPBO   ?= $(TEST_RELEASE)/bin/dumpbo
TEST_DUMPBA   ?= $(TEST_RELEASE)/bin/dumpba
TEST_VCDCHECK ?= $(TEST_RELEASE)/bin/vcdcheck

TEST_CONFIG ?= $(CONFDIR)/config

TEST_BSC_VERILOG_SIM ?= iverilog

TEST_SYSTEMC_INC ?= $(pkg-config --variable includedir systemc --silence-errors)
TEST_SYSTEMC_LIB ?= $(pkg-config --variable libarchdir systemc --silence-errors)
TEST_SYSTEMC_CXXFLAGS ?=

STATS_FILE ?= $(CONFDIR)/time.out

# The default test options should match what the user uses -- NOTHING
TEST_BSC_OPTIONS ?=

RUNTESTENV = MAKEFLAGS= BSCTEST=1 \
	BSC=$(TEST_BSC) BSC_OPTIONS="${TEST_BSC_OPTIONS}" BSDIR=$(TEST_BSDIR) \
	DUMPBO=$(TEST_DUMPBO) DUMPBA=$(TEST_DUMPBA) BSC2BSV=$(TEST_BSC2BSV) \
	VCDCHECK=$(TEST_VCDCHECK) SHOWRULES=$(TEST_SHOWRULES) \
	BLUESPECDIR=$(BLUESPECDIR) \
	BSC_VERILOG_SIM=$(TEST_BSC_VERILOG_SIM) \
	TEST_CONFIG_DIR=${TEST_CONFIG} \
	BLUETCL=$(TEST_BLUETCL) \
	OSTYPE=$(TEST_OSTYPE) \
	MACHTYPE=$(TEST_MACHTYPE) \
	LC_ALL=$(LC_ALL) \
	SYSTEMC_INC=$(TEST_SYSTEMC_INC) \
	SYSTEMC_LIB=$(TEST_SYSTEMC_LIB) \
	SYSTEMC_CXXFLAGS=$(TEST_SYSTEMC_CXXFLAGS) \
	PATH="$(BLUESPECDIR)/../bin:$(PATH)"


## Track the overall time it took to run  runtest.  Make sure this command is the same as in unix.exp.
#TIME = /usr/bin/time -a -o $(STATS_FILE) -f "runtest, %S, %U, %e"
TIME =

## use RTFLAGS to pass runtest flag from the make file.
## E.g., make RTFLAGS = '-v -v ' foo.check     to get reasonable debug info.
RTFLAGS =
RUNTEST = $(TIME) runtest
## do not put --tool bsc here, since that will limit recursion into local directories
RUNTESTFLAGS ?= --tool ""
## for dejagnu 1.6.3+ to work in a subdirectory,
## we need to trigger the legacy way of finding the testsuitedir
RUNTESTFLAGS += --objdir .
## insert the user-specified flags at the end
RUNTESTFLAGS += --status $(RTFLAGS)

CHECKPREREQUISITES	?= clean localcheck


# run tests in current directory and recurse through subdirs
.PHONY: check
check:	$(CHECKPREREQUISITES)
	$(RUNTESTENV) $(RUNTEST) $(RUNTESTFLAGS)

.PHONY: fullparallel-setup
fullparallel-setup:
	time $(MAKE) clean
	time $(MAKE) enablelongtests

.PHONY: checkparallel-setup
checkparallel-setup:
	time $(MAKE) clean


## Allows override of local check command for top level makefile.
LOCALCHECKPREREQUISITES ?= localclean
LOCALCHKCMD ?= $(RUNTESTENV) $(RUNTEST) $(RUNTESTFLAGS) *.exp

# run tests in this directory only
.PHONY: localcheck
localcheck: $(LOCALCHECKPREREQUISITES)
	$(LOCALCHKCMD)

tool ?= bsc

# Publish the list only after discovery and duplicate checking succeed.
.PHONY: run-tests-setup
run-tests-setup: export TEST_TOOL = $(tool)
run-tests-setup:
	@set -e; \
	list="$(CONFDIR)/all_tests.mk"; \
	trap 'rm -f "$$list.paths" "$$list.new"' EXIT; \
	perl $(CONFDIR)/scripts/sort-by-time.pl "$$TEST_TOOL" > "$$list.paths"; \
	perl $(CONFDIR)/scripts/double-directory.pl < "$$list.paths"; \
	awk '{t=t " " $$0} END{if (!NR) exit 1; print "ALL_TESTS :=" t}' "$$list.paths" > "$$list.new"; \
	mv "$$list.new" "$$list"

INIT ?= FORCE_INITIALIZE=$(tool)
PARALLEL_FLAGS ?= $(INIT) LOCAL_TIME_WALK=1


# Keep the previous history on untimed runs or if timing collection fails.
# Only the timing block is optional. Summary errors still fail the run.
.PHONY: generate-stats
generate-stats:
	@echo ""
	@echo "                ===  CUMULATIVE SUMMARY ==="
	-@set -e; \
	history="$(CONFDIR)/timing.txt"; \
	trap 'rm -f "$$history.raw" "$$history.new" "$$history.merged"' EXIT; \
	find . -name time.out -type f -exec cat '{}' + > "$$history.raw"; \
	perl $(CONFDIR)/scripts/collapse.pl < "$$history.raw"; \
	perl $(CONFDIR)/scripts/times-by-directory.pl < "$$history.raw" > "$$history.new"; \
	echo "=== Top 100 longest testcases ==="; \
	head -100 "$$history.new"; \
	if [ -s "$$history.new" ]; then \
		if [ -f "$$history" ]; then \
			awk '!seen[$$2]++' "$$history.new" "$$history" > "$$history.merged"; \
			mv "$$history.merged" "$$history.new"; \
		fi; \
		mv "$$history.new" "$$history"; \
	fi
	@echo ""
	@echo "=== Brief list of results ==="
	@find . -name '*.sum' | sort | perl $(CONFDIR)/scripts/process-summary-file.pl


#we call "false" in the else branch to cause a error exit status

# NB: run-tests-setup must run AFTER the *-setup target completes, not as a
# sibling prerequisite: under a parallel make (-j) sibling prerequisites run
# concurrently, so the test list (generated by run-tests-setup with
# "find . -name '*.exp'") races against fullparallel-setup's
# "make enablelongtests", which is what creates the .exp files in
# bsc.long_tests.  Losing that race silently drops the long tests from the
# run.  Invoking run-tests-setup from the recipe serializes it.

#example usage: make -j9 INIT=bsc checkparallel
.PHONY: checkparallel
checkparallel: checkparallel-setup
	$(MAKE) run-tests-setup
	if $(MAKE) -f $(CONFDIR)/parallel.mk CONFDIR=$(CONFDIR) -k INIT=FORCE_INITIALIZE=$(INIT) run-tests ; \
	then $(MAKE) generate-stats ;\
	else $(MAKE) generate-stats ; false ;\
	fi

.PHONY: fullparallel
fullparallel: fullparallel-setup
	$(MAKE) run-tests-setup
	if $(MAKE) -f $(CONFDIR)/parallel.mk CONFDIR=$(CONFDIR) -k tool=bsc run-tests ; \
	then $(MAKE) generate-stats ;\
	else $(MAKE) generate-stats ; false ;\
	fi
