PWD:=$(shell pwd)
TOP:=$(PWD)/../..

PREFIX?=$(TOP)/inst
INSTALLDIR = $(PREFIX)/lib/tcllib/bluespec

TCLSH = $(shell $(TOP)/platform.sh tclsh)

FILES = \
	tclIndex \
	pkgIndex.tcl \
	bluespec.tcl \

# tcl files which need each proc listed in tclIndex
# utils.tcl is really a package, but some initization code require it
TCLFILES = \
	utils.tcl \

# tcl packages
UTILS = ../../util/bluetcl-scripts
PACKAGES = \
        BluesimP.tcl \
        $(UTILS)/types.tcl \
        $(UTILS)/portUtil.tcl \
        $(UTILS)/InstSynth.tcl

# top level user scripts
EXEFILES = \
	bluesim.tcl \
	makedepend.tcl \
	$(UTILS)/expandPorts.tcl

.PHONY: all
all: tclIndex

tclIndex: Makefile *.tcl $(PACKAGES)
	${TCLSH} ./tclIndex.tcl "$(TCLFILES)" "$(PACKAGES)"

.PHONY: install
install: tclIndex
	install -d -m755 $(INSTALLDIR)
	install -m644 $(FILES) $(PACKAGES) $(TCLFILES) $(INSTALLDIR)
	install -m755 $(EXEFILES) $(INSTALLDIR)

.PHONY: clean
clean:
	rm -f tclIndex pkg_mkIndex.tcl pkgIndex.tcl

.PHONY: full_clean
full_clean: clean

