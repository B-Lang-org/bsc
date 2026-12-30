PWD:=$(shell pwd)
TOP:=$(PWD)/../..

# Common defines use by Makefiles here and in subdirectories
# Requires that TOP be set
include common.mk

DIRS = \
	Base1 \
	Base2 \
	Base3-Contexts \
	Base3-Math \
	Base3-Misc \

# Build order for the libraries
BUILD_ORDER= \
	Base1 \
	Base2 \
	Base3-Misc \
	Base3-Contexts \
	Base3-Math \

# Find files to build tags
SRCS = $(shell find . -name "*.bsv")

.PHONY: all build tconcheck install clean full_clean

all: install TAGS

build:
	$(foreach dir, $(BUILD_ORDER), $(MAKE) -C $(dir) $@ &&) true

# Check that the compiler's handwritten tycon constants agree with the
# just-built Prelude (see src/comp/tconcheck.hs); drift fails the build
TCONCHECK ?= $(BINDIR)/tconcheck

tconcheck: build
	$(TCONCHECK) $(BUILDDIR)

# A library's .bup is not installed: nothing reads it (the check of a
# .bup takes a library's signature from its .bi)
install: build tconcheck
	install -d $(INSTALLDIR)
	install -m644 $(filter-out %.bup,$(wildcard $(BUILDDIR)/*)) $(INSTALLDIR)

TAGS: $(SRCS)
	$(TOP)/util/scripts/btags $+

clean full_clean:
	$(foreach dir, $(DIRS), $(MAKE) -C $(dir) $@;)
	@rm -f *~ TAGS

