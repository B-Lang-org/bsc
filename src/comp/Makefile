TOP:=$(shell pwd)/../..
WANT_TCL=yes

include $(TOP)/platform.mk

TMPDIR=/tmp

# -----
# System tools

INSTALL ?= install

RM = rm -f
LN = ln -sf

FIND = find

# -----
# Options

# Set this to 1 if the source files are not in Git or the Git tool
# is not available.  The variable is used by "update-build-version.sh"
# which will not try running Git if the value is 1.
#
NOGIT ?= 0
export NOGIT

# With NOGIT=1, the build version will be update to a null value.
# If you want to pre-create the file and avoid overwriting it,
# then set this variable to 1.
#
NOUPDATEBUILDVERSION ?= 0
export NOUPDATEBUILDVERSION

# -----
# Paths and environment

# PREFIX is where things are installed
PREFIX?=$(TOP)/inst
BINDIR=$(PREFIX)/bin

# Where package information is installed
LICDIR=$(PREFIX)/LICENSES

# Top-level of where intermediate GHC files are stored
BUILDDIR=$(TOP)/build/comp

# Parsec
PARSEC_HS = ../Parsec

# STP
STP_HS = ../vendor/stp/include_hs
STP_INC_FLAGS = -I../vendor/stp/include
STP_LIB_FLAGS = -L../vendor/stp/lib -lstp

# Yices
YICES_HS = ../vendor/yices/include_hs
YICES_INC_FLAGS = -I../vendor/yices/include
YICES_LIB_FLAGS = -L../vendor/yices/lib -lyices

# The solvers are shared libraries, and the executables that link them find
# them through an rpath relative to the executable's own location. That is
# what lets an installation be moved as a whole, as the top-level Makefile
# promises, and it is why no wrapper script has to set a library path.
# src/Makefile installs the solvers into $(PREFIX)/lib/SAT before it descends
# here, so the directory is populated before anything points at it.
# $$ORIGIN is quoted because the recipe runs through a shell, which would
# otherwise expand it before ld ever sees it.
ifeq ($(OSTYPE), Darwin)
SAT_RPATH_FLAGS = -optl-Wl,-rpath,@loader_path/../lib/SAT
else
SAT_RPATH_FLAGS = -optl-Wl,-rpath,'$$ORIGIN/../lib/SAT'
endif

# HTCL
HTCL_HS = ../vendor/htcl
HTCL_INC_FLAGS = -L$(HTCL_HS)
HTCL_LIB_FLAGS = -lhtcl
# HTcl.hs needs macro definitions
HTCL_INC_FLAGS += $(addprefix -D,$(TCL_DEFS))

# -----
# GHC

GHC ?= ghc
# Default the compile parallelism from the machine. Measured on a
# 228-module build (16-core/32-thread EPYC, GHC 9.14.1): wall time is
# 253.7s at -j1, 82.9s at -j4, 67.7s at -j12, and flat (within ~1%)
# from -j12 through -j32 -- the module graph's average ready-set width
# (~5-6 compiles) bounds useful parallelism well below the core count,
# and SMT threads add nothing. So the default is the number of logical
# CPUs, at most 16, which captures the plateau with margin. Each job
# also wants ~1 GB of headroom under -M (see GHCRTSFLAGS), so
# default-ghc-jobs.sh lowers the count on a machine with little memory.
# The probe runs once per make; set GHCJOBS to choose the count.
ifeq ($(origin GHCJOBS),undefined)
GHCJOBS := $(shell ./default-ghc-jobs.sh)
endif

GHCVERSION=$(shell $(GHC) --version | head -1 | grep -Eo "[0-9]+\.[0-9]+\.[0-9]" )
$(info Building with GHC $(GHCVERSION))

## Extract the major, minor and patch version numbers
GHCMAJOR=$(shell echo $(GHCVERSION) | cut -d. -f1)
GHCMINOR=$(shell echo $(GHCVERSION) | cut -d. -f2)
GHCPATCH=$(shell echo $(GHCVERSION) | cut -d. -f3)

# Check that the GHC version is supported
# and set version-specific GHC flags
#
#$(info Building with GHC $(GHCMAJOR).$(GHCMINOR))
ifeq ($(GHCMAJOR),9)

# Warn about newer versions that are not yet supported
# (the CI matrix in .github/workflows/ci.yml is the authority; keep in sync)
GHCMINORGT14 := $(shell expr $(GHCMINOR) \> 14)
ifeq ($(GHCMINORGT14),1)
$(warning Unsupported GHC 9 minor version: $(GHCMINOR))
endif

# Work around a bug in GHC 9.2.1 (see GHC issue 20639)
ifeq ($(GHCVERSION),9.2.1)
$(warning Building unoptimized to work around a bug in GHC 9.2.1)
GHCOPTLEVEL ?= -O0
endif

GHC += -Wtabs -fmax-pmcheck-models=800

# end ifeq ($(GHCMAJOR),9)
else
ifeq ($(GHCMAJOR),8)

GHC += -Wtabs

# end ifeq ($(GHCMAJOR),8)
else
ifeq ($(GHCMAJOR),7)

# Versions before 7.10 are not supported
GHCMINORLT10 := $(shell expr $(GHCMINOR) \< 10)
ifeq ($(GHCMINORLT10),1)
$(error Unsupported GHC 7 minor version: $(GHCMINOR))
endif

GHC += -fwarn-tabs

# end ifeq ($(GHCMAJOR),7)
else
# Not GHC 7, 8, or 9
$(error Unsupported GHC major version: $(GHCMAJOR))
endif
endif
endif

# Generate deterministic object code when the compiler supports it
# (GHC 9.12+).  Beyond making rebuilds bit-for-bit reproducible, this
# removes a source of performance variance in the built compiler:
# nondeterministic uniques can perturb optimization decisions (such as
# inlining and strictness), so two builds of identical source could
# otherwise differ measurably in the performance of the bsc they
# produce.
# The flag is passed in GHCFLAGS, not appended to GHC: make ignores an
# append to a variable that is set on its command line, as in
# `make GHC=ghc-9.14.1`.
GHCOBJDET := $(shell $(GHC) --show-options 2>/dev/null | grep -x -m 1 -e -fobject-determinism)

GHCPROFAUTO = -fprof-auto

PACKAGES = \
	base \
	containers \
	array \
	mtl \
	unix \
	regex-compat \
	bytestring \
	directory \
	process \
	filepath \
	time \
	old-time \
	old-locale \
	split \
	syb \
	integer-gmp \
	text \
	deepseq \
	strict-concurrency \


# The EPS warmup (see update-warmup.sh) must also cover the rule-bearing
# dependencies of base that are not direct dependencies of the compiler
# (ghc-prim, ghc-bignum, and ghc-internal from GHC 9.10); expose them when
# present so Warmup.hs can import their modules.  The script asks the
# ghc-pkg beside $(GHC), named like it; set GHCPKG when the names differ.
WARMUP_EXTRA_PKGS := $(shell GHCPKG='$(GHCPKG)' ./update-warmup.sh --list-extra $(firstword $(GHC)))
PACKAGES += $(WARMUP_EXTRA_PKGS)
# GHC can compile either a single file (use GHCCOMPILEFLAGS) or
# in make mode where it follows dependencies (use GHCMAKEFLAGS).
#
# MAINSRC is the source file holding a target's main module. The program
# entry files live in app/, separate from the library modules, and their
# names do not always match the executable, so each target names its own.
# Anything not listed keeps its main beside the library modules.
MAINSRC = $@.hs
bsc bsc2bsv bsv2bsc dumpbo dumpba vcdcheck showrules: MAINSRC = app/$@.hs
bluetcl: MAINSRC = app/bluetcl_Main.hs
GHCMAKEFLAGS = --make $(MAINSRC) -o $@ -j$(GHCJOBS)
GHCCOMPILEFLAGS = -o $@ -c $<

# On Mac OS, we'll need to update the dylib location,
# so linking needs to pad the field so that there's room to overwrite
ifeq ($(OSTYPE), Darwin)
GHC += -optl -headerpad_max_install_names
endif

# flags for the haskell compiler RTS
#
# GHC's parallel --make compiles up to GHCJOBS modules concurrently in
# ONE process sharing ONE heap, and -A gives each job its own
# allocation area inside it.  A flat max-heap sized for one job
# therefore overflows intermittently as the number of GHC jobs
# increases, depending on which large modules the scheduler happens to
# compile at the same time.  Scale the cap with the job count: the
# single-job baseline (4G, the previous fixed value) plus 1G for each
# additional job.
GHCMAXHEAP ?= $(shell expr 3 + $(GHCJOBS))G
# -A256m sits on the measured allocation-area plateau for parallel
# builds (repeated-measures sweep, idle machine: -A64m costs 5-8%,
# -A128m 1-3%, and -A256m/-A512m/-A1g are within noise of each other
# at the default -j). Total nursery is -A x jobs; at the default cap
# of 16 jobs that is 4 GB, well under -M.
GHCRTSFLAGS ?= +RTS -M$(GHCMAXHEAP) -A256m -RTS

# flags for the haskell compile
GHCINCLUDES =  \
	-iapp \
	-iGHC/posix -iLibs \
	-i$(PARSEC_HS) \
	-i$(STP_HS) \
	-i$(YICES_HS) \
	-i$(HTCL_HS)
GHCTMP = '-tmpdir $(TMPDIR)'
# Default RTS flags for programs built with a Haskell main:
# 256MB heap, 1 second interval between heap profiles, and a -K
# stack cap.  The profiling build uses a much larger -K because
# -fprof-auto adds a cost-centre frame around every closure entry,
# which inflates peak stack usage by roughly an order of magnitude
# on the perf regression suite.
ifeq ($(BSC_BUILD),PROF)
RTSFLAGS = "-with-rtsopts=-H256m -K256m -i1"
else
RTSFLAGS = "-with-rtsopts=-H256m -K10m -i1"
endif
FVIA ?= -fasm
GHCFLAGS = \
	-hide-all-packages \
	$(FVIA) \
	$(GHCOBJDET) \
	-Wall \
	-fno-warn-orphans \
	-fno-warn-name-shadowing \
	-fno-warn-unused-matches \
	$(addprefix -package ,$(PACKAGES)) \
	$(GHCINCLUDES) \
	$(GHCTMP) \

# GHC will recompile a module if certain flags (such as -I) have changed.
# To avoid recompiling the shared modules each time we compile a tool,
# we provide the -I flags for all tools in every use of GHC.
GHCFLAGS += \
	$(STP_INC_FLAGS) \
	$(YICES_INC_FLAGS) \
	$(HTCL_INC_FLAGS) \
	$(TCL_INC_FLAGS) \

ifeq ($(OSTYPE), Linux)
# Some GHC installations may fail to include this automatically,
# and it's benign to include otherwise
GHCFLAGS += -lpthread
endif

# Get Haskell runtime to parse and filter +RTS ... -RTS args
# from command line arguments at program start
RTSFLAGS += -rtsopts

# Use -O2, except when a particular GHC version has a bug that
# needs working around, in which case, use the value set earlier
# for that version
GHCOPTLEVEL ?= -O2

GHCOPTFLAGS = $(GHCOPTLEVEL) $(GHCFLAGS)

GHCPROF = -prof $(GHCPROFAUTO) '-osuf p_o' '-hisuf p_hi'
GHCOPTPROFFLAGS = $(GHCOPTFLAGS) $(GHCPROF)

GHCDEBUG = -dcore-lint -debug '-osuf d_o' '-hisuf d_hi'
GHCOPTDEBUGFLAGS = $(GHCOPTFLAGS) $(GHCDEBUG)

# -----
# Targets

#clean build has no BuildVersion.hs
SOURCES_WO_EXTRA_BUILDVERSION = \
	*.hs *.lhs \
	Parser/*.hs Parser/BSV/*.lhs Parser/Classic/*.hs \
	Libs/*.hs \
	GHC/posix/*.hs \
	$(PARSEC_HS)/*.hs \
	$(STP_HS)/*.hs \
	$(YICES_HS)/*.hs \
	$(HTCL_HS)/*.hs

SOURCES = BuildVersion.hs BuildSystem.hs Warmup.hs $(SOURCES_WO_EXTRA_BUILDVERSION)

BSCEXES = bsc
TCLEXES = bluetcl
UTILEXES = bsc2bsv bsv2bsc dumpbo dumpba vcdcheck
SHOWRULESEXES = showrules

EXES = $(BSCEXES) $(TCLEXES) $(UTILEXES) $(SHOWRULESEXES)

# Every executable compiles into the same -odir, so two of them running at
# once race on the objects of the modules they share: one renames its
# temporary over the path the other is still writing, which surfaces as
# `renameFile: ... VCD.o.tmp to ... VCD.o: does not exist`. So this Makefile
# runs one target at a time, however the caller invoked make. Little is lost,
# because the objects are shared: after the first target the rest compile
# only their own main and link, and GHCJOBS still parallelises within each
# compile.
.NOTPARALLEL:

.PHONY: all
all: $(EXES)

BuildVersion.hs:
	./update-build-version.sh

# Regenerated on every build, since its contents follow $(GHC) and
# $(PACKAGES); the script leaves an unchanged file alone, so GHC
# recompiles nothing.
.PHONY: FORCE
FORCE:

Warmup.hs: FORCE
	./update-warmup.sh $(firstword $(GHC)) $(PACKAGES)

BuildSystem.hs:
	./update-build-system.sh

# Common among all targets
BUILDSTART = @echo $@ start `date`
BUILDDONE = @echo $@ done `date`; echo

PREBUILDCOMMAND = $(BUILDSTART); mkdir -p $(BUILDDIR)
BUILDCOMMAND = $(GHC) -hidir $(BUILDDIR) -odir $(BUILDDIR) -stubdir $(BUILDDIR)
POSTBUILDCOMMAND = $(BUILDDONE)

# While GHCFLAGS contains the sum of all -I flags for every tool
# (to avoid recompilation of modules because flags changed)
# we only provide the -L and -l flags for the specific tools that need them
# (to avoid creating binaries with unnecessary library requirements)
#
BSC_BUILDLIBS = \
	$(STP_LIB_FLAGS) \
	$(YICES_LIB_FLAGS) \
	$(SAT_RPATH_FLAGS) \

BLUETCL_BUILDLIBS = \
	$(BSC_BUILDLIBS) \
	$(TCL_LIB_FLAGS) \
	$(HTCL_LIB_FLAGS) \

# Choose prof/debug/normal based on environment variables
ifeq ($(BSC_BUILD),PROF)
$(info ----- Profiling build options -----)
BUILDFLAGS = $(GHCOPTPROFFLAGS) $(GHCMAKEFLAGS) $(GHCRTSFLAGS)
else
ifeq ($(BSC_BUILD),DEBUG)
$(info ----- Debug build options -----)
BUILDFLAGS = $(GHCOPTDEBUGFLAGS) $(GHCMAKEFLAGS) $(GHCRTSFLAGS)
else
ifeq ($(BSC_BUILD),NOOPT)
$(info ----- Unoptimized build options -----)
BUILDFLAGS = $(GHCFLAGS) $(GHCMAKEFLAGS) $(GHCRTSFLAGS)
else
$(info ----- Normal build options -----)
BUILDFLAGS = $(GHCOPTFLAGS) $(GHCMAKEFLAGS) $(GHCRTSFLAGS)
endif
endif
endif

.PHONY: bsc
bsc: $(SOURCES)
	$(PREBUILDCOMMAND)
        # to force updating of BuildVersion/BuildSystem when necessary
	./update-build-version.sh
	./update-build-system.sh
	$(BUILDCOMMAND) -main-is Main_$@ \
		$(BUILDFLAGS) $(RTSFLAGS) $(BSC_BUILDLIBS)
	$(POSTBUILDCOMMAND)

.PHONY: bsc2bsv
bsc2bsv: $(SOURCES)
	$(PREBUILDCOMMAND)
	$(BUILDCOMMAND) -main-is Main_$@ $(BUILDFLAGS) $(RTSFLAGS)
	$(POSTBUILDCOMMAND)

.PHONY: bsv2bsc
bsv2bsc: $(SOURCES)
	$(PREBUILDCOMMAND)
	$(BUILDCOMMAND) -main-is Main_$@ $(BUILDFLAGS) $(RTSFLAGS)
	$(POSTBUILDCOMMAND)

.PHONY: dumpbo
dumpbo: $(SOURCES)
	$(PREBUILDCOMMAND)
	$(BUILDCOMMAND) -main-is Main_$@ $(BUILDFLAGS) $(RTSFLAGS)
	$(POSTBUILDCOMMAND)

.PHONY: dumpba
dumpba: $(SOURCES)
	$(PREBUILDCOMMAND)
	$(BUILDCOMMAND) -main-is Main_$@ $(BUILDFLAGS) $(RTSFLAGS)
	$(POSTBUILDCOMMAND)

.PHONY: vcdcheck
vcdcheck: $(SOURCES)
	$(PREBUILDCOMMAND)
	$(BUILDCOMMAND) -main-is Main_$@ $(BUILDFLAGS) $(RTSFLAGS)
	$(POSTBUILDCOMMAND)

.PHONY: showrules
showrules: $(SOURCES)
	$(PREBUILDCOMMAND)
	$(BUILDCOMMAND) -main-is Main_$@ $(BUILDFLAGS) $(RTSFLAGS)
	$(POSTBUILDCOMMAND)

# bluetcl has a Haskell main that hands control to Tcl through a C shim, so
# the RTS comes up the ordinary way and there is one entry point to maintain.
.PHONY: bluetcl
bluetcl: app/bluetcl_Main.hs app/Bluetcl.hs app/bluetcl_shim.c $(SOURCES)
	$(PREBUILDCOMMAND)
	$(BUILDCOMMAND) $(BUILDFLAGS) $(RTSFLAGS) $(BLUETCL_BUILDLIBS) \
		app/bluetcl_shim.c
	$(POSTBUILDCOMMAND)

# -----
# GHC package info

# If BSC_BUILD_PKGINFO is non-empty,
# generate and install a LICENSES/LICENSE.ghc_pkgs file

ifeq ($(BSC_BUILD_PKGINFO),)
PKGINFO=
else
PKGINFO=$(LICDIR)/LICENSE.ghc_pkgs

# The ghc-pkg beside $(GHC), named like it (ghc-pkg-9.4.7 for ghc-9.4.7);
# set GHCPKG when the names differ.
GHCPKG ?= $(if $(findstring /,$(firstword $(GHC))),$(dir $(firstword $(GHC))))ghc-pkg$(patsubst ghc%,%,$(notdir $(firstword $(GHC))))

.PHONY: $(PKGINFO)
$(PKGINFO):
	mkdir -p -m 755 $(LICDIR)
	GHCPKG="$(GHCPKG)" ./make-ghc-pkg-info.sh $(PACKAGES) > $(PKGINFO)
endif

# -----
# Install targets

.PHONY: install
install: $(BSCEXES) $(TCLEXES) install-bsc install-bluetcl

.PHONY: install-extra
install-extra: $(UTILEXES) $(SHOWRULESEXES) install-utils install-showrules

$(BINDIR)/%: %
	mkdir -p -m 755 $(BINDIR)
	$(INSTALL) -m 755 $(@F) $(BINDIR)/$(@F)

.PHONY: install-bsc
install-bsc: $(addprefix $(BINDIR)/,$(BSCEXES))
install-bsc: $(PKGINFO)

.PHONY: install-bluetcl
install-bluetcl: $(addprefix $(BINDIR)/,$(TCLEXES))
install-bluetcl: $(PKGINFO)

.PHONY: install-utils
install-utils: $(addprefix $(BINDIR)/,$(UTILEXES))
install-utils: $(PKGINFO)

.PHONY: install-showrules
install-showrules: $(addprefix $(BINDIR)/,$(SHOWRULESEXES))
install-showrules: $(PKGINFO)

# ----
# Other targets

# Print the compile parallelism and RTS settings in effect.  The CI
# builds set both, so this is how CI checks the defaults.
.PHONY: show-ghc-settings
show-ghc-settings:
	@echo 'GHCJOBS=$(GHCJOBS)'
	@echo 'GHCRTSFLAGS=$(GHCRTSFLAGS)'

tags:   *hs */*hs bluewish.hs
	$(FIND) . $(PARSEC_HS) $(STP_HS) $(YICES_HS) $(HTCL_HS) \
		-type f -name \*hs | xargs hasktags
	mv tags tags.tmpfile
	sort tags.tmpfile > tags
	$(RM) tags.tmpfile

# -----
# Clean targets

.PHONY: clean
clean:
	$(RM) -rf $(EXES) $(BUILDDIR)

.PHONY: full_clean
full_clean: clean
	$(RM) -f BuildSystem.hs BuildVersion.hs Warmup.hs
	$(RM) tags TAGS

# -----
