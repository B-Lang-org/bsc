PWD := $(shell pwd)
TOP := $(PWD)

PREFIX   ?= $(TOP)/inst
# Absolute, so every sub-make installs into the same directory whatever its
# own is.
override PREFIX := $(abspath $(PREFIX))
BUILDDIR ?= $(TOP)/build
override BUILDDIR := $(abspath $(BUILDDIR))

# Stop when the directory that variable $(1) names is the source tree or a
# directory above it: "rm -fr" would take the sources with it.
define refuse-source-tree
@[ -n "$($(1))" ] && d=`cd "$($(1))" 2>/dev/null && pwd -P` || exit 0; \
t=`cd "$(TOP)" && pwd -P`; \
case "$$t/" in "$${d%/}/"*) \
    echo "$(1)=$($(1)) holds the source tree: not removed" >&2; exit 1 ;; \
esac
endef

.PHONY: help
help:
	@echo 'This Makefile will create an installation of the Bluespec Compiler tools,'
	@echo 'in a directory named "inst".  This directory can be moved anywhere, but'
	@echo 'the contents should remain in the same relative locations.  Intermediate'
	@echo 'files are stored in directories named "build" and "dist-newstyle".  The'
	@echo '"clean" target will delete those directories; the "full_clean" target will'
	@echo 'delete the "inst" directory as well.'
	@echo
	@echo '    make  release      Build a release dir with the tools and docs'
	@echo
	@echo '    make  install-src  Build and install just the tools'
	@echo '    make  install-solvers'
	@echo '                       Build and install just the vendored solvers'
	@echo '    make  install-doc  Build and install just the documentation'
	@echo '    make  install-bluehs'
	@echo '                       Install the tools and the bluehs script runtime'
	@echo
	@echo '    make  check-smoke  Run a quick smoke test'
	@echo '    make  check-suite  Run the test suite (this will take time!)'
	@echo '    make  check-suite-parallel'
	@echo '                       Run the test suite in a way that can parallelize with -j'
	@echo '    make  check-suite-full'
	@echo '                       Run the test suite including the long tests'
	@echo '    make  check-suite-full-parallel'
	@echo '                       Run the full test suite in a way that can parallelize with -j'
	@echo
	@echo '    make  clean        Remove intermediate build-files unnecessary for execution'
	@echo '    make  full_clean   Restore to pristine state (pre-building anything)'

# -------------------------

.PHONY: rem_inst
rem_inst:
	$(call refuse-source-tree,PREFIX)
	rm -fr "$(PREFIX)"

.PHONY: rem_build
rem_build:
	$(call refuse-source-tree,BUILDDIR)
	rm -fr "$(BUILDDIR)" "$(TOP)/dist-newstyle" "$(TOP)"/.ghc.environment.*

# -------------------------

.PHONY: install-src
install-src:
	$(MAKE)  -C src  PREFIX=$(PREFIX)  install

# The vendored solvers alone, built by their own Makefiles and installed under
# $(PREFIX)/lib/SAT with their link names, so that a build may link the
# installed copies by name. install-src does this first.
.PHONY: install-solvers
install-solvers:
	$(MAKE)  -C src  PREFIX=$(PREFIX)  install-solvers

.PHONY: install-doc
install-doc:
	$(MAKE)  -C doc  PREFIX=$(PREFIX)  install

.PHONY: install-bluehs
install-bluehs: install-src
	$(MAKE)  -C src/comp  PREFIX=$(PREFIX)  BUILDDIR=$(BUILDDIR)  install-bluehs

.PHONY: install-release
install-release:
	$(MAKE)  -C release  PREFIX=$(PREFIX)  install

# -------------------------

.PHONY: release
release: install-src install-doc install-release

# -------------------------

# NOTE: We have to do things in a subshell and set PATH there, because the
# generated bluesim .exe is a shell script that expects 'bluetcl' to be located
# in $PATH. it's not enough to just set bsc...
.PHONY: check-smoke
check-smoke:
	@(export PATH=$(PREFIX)/bin:$(PATH); $(MAKE) -C examples/smoke_test smoke_test)

.PHONY: check-suite
check-suite:
	$(MAKE) -C testsuite

.PHONY: check-suite-parallel
check-suite-parallel:
	$(MAKE) -C testsuite checkparallel

.PHONY: check-suite-full
check-suite-full:
	$(MAKE) -C testsuite fullcheck

.PHONY: check-suite-full-parallel
check-suite-full-parallel:
	$(MAKE) -C testsuite fullparallel

# -------------------------

clean: rem_build
	-$(MAKE)  -C src      clean
	-$(MAKE)  -C doc      clean
	-$(MAKE)  -C release  clean

full_clean: rem_inst rem_build
	-$(MAKE)  -C src      full_clean
	-$(MAKE)  -C doc      full_clean
	-$(MAKE)  -C release  full_clean

# -------------------------
