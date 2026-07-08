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

BLOOGLEDIR = $(LIBDIR)/bloogle
# The Bloogle database is written here first, so that a failed run leaves
# no partial file in the installed tree
BLOOGLEBUILDDIR = $(abspath $(TOP)/build/bloogle)

.PHONY: all install clean full_clean bloogle

all: install TAGS

build:
	$(foreach dir, $(BUILD_ORDER), $(MAKE) -C $(dir) $@ &&) true

# The sorted list gives the same module order in every shell and locale
bloogle: build
	install -d $(BLOOGLEBUILDDIR) $(BLOOGLEDIR)
	$(BO2BLOOGLE) bluespec $(sort $(wildcard $(BUILDDIR)/*.bo)) > $(BLOOGLEBUILDDIR)/bluespec.txt
	install -m644 $(BLOOGLEBUILDDIR)/bluespec.txt $(BLOOGLEDIR)

install: build bloogle
	install -d $(INSTALLDIR)
	install -m644 $(BUILDDIR)/* $(INSTALLDIR)

TAGS: $(SRCS)
	$(TOP)/util/scripts/btags $+

clean full_clean:
	$(foreach dir, $(DIRS), $(MAKE) -C $(dir) $@;)
	@rm -f *~ TAGS

