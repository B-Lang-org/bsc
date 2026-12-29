# Deterministic BSC builds with Cabal

## 1. Determinism requirements

For the same commit, toolchain, dependencies, and build options, serial,
parallel, and relocated builds must produce identical binaries so that
compiler behavior does not depend on how it was built. A rebuild in place with
nothing changed and, on GHC >= 9.12, after an edit and revert must produce the
same bytes. The reproducible-build check (section 7) tests these requirements;
that section says what it compares and which files it edits.

To achieve this, the build:

- Compiles the compiler library once and links every executable against it (section 2).
- Loads the interfaces of the library's direct dependencies in a fixed order
  via `Warmup` (section 4).
- Enables `-fobject-determinism` on GHC >= 9.12, and compiles each package
  serially on older GHCs (section 5).
- Links solvers by name with relative runtime paths (`rpath`), avoiding solver
  build paths in link settings (section 3).
- Strips symbols matching `ghc_*` from Linux executables to remove temporary
  GHC link-stub filenames after linking (section 4).
- Tracks the selected version so incremental builds reflect Git metadata or
  an explicitly frozen version (section 4).

In the installed tree, the compiler stores the name of a file under its working
directory relative to that directory (and, in a `.ba` file, a path under the
installation relative to the installation), the Bluesim and VPI libraries map
the checkout out of their debug information (`-ffile-prefix-map`), and the STP
build compiles its MiniSat release objects without debug information. The
Yices library's version stamp carries the source's commit date, or `unknown`
where the source has no usable Git metadata, not the build day
(`make_source_version`).

## 2. Package layout

[`bsc.cabal`](../bsc.cabal) uses `build-type: Hooks`: one library containing
the compiler, vendored Parsec, and Tcl and solver bindings, plus eight
executables whose entry modules live under `src/comp/app`.

The library lists its modules in `exposed-modules`; `-Werror=missing-home-modules`
rejects any imported module missing from the list. The generated `Warmup` module is
listed in `autogen-modules`; `BuildVersion` is an ordinary module that the
build refreshes in `src/comp`.

Most of the file is Cabal's explicit inventory of modules, dependencies, and
components. Common stanzas share their settings; the module list and
dependency bounds need updating when those inputs change.

## 3. Building

After installing the [prerequisites](../INSTALL.md), build from the repository
root:

```bash
make install-src
```

This builds the vendored solvers, builds and installs `bsc` and `bluetcl` and
supporting libraries under `inst`. `make -C src/comp install-extra` builds and
installs the six utility executables, and `make -C src/comp bsc` builds a single
executable and symlinks it in `src/comp`. Pass the same `PREFIX`, `GHC`, and
`BSC_BUILD` flags across invocations.

`make install-bluehs` builds and installs the relocatable
[`bluehs`](../util/bluehs/README.md) script runtime under `inst/bluehs`
(requiring `python3`, `cpio`, and on Linux `patchelf`).

### Solvers

The normal Make build installs the vendored `stp` and `yices` under
`inst/lib/SAT` and passes that directory through `LIBRARY_PATH`. The Cabal
package links both libraries by name, keeping the solver build directory out
of the package registration. At runtime, executables locate the solvers via a
relative `rpath` (`../lib/SAT` relative to `bin/`) or standard system paths.

`make install-solvers` builds and installs just the solvers. For
`Missing (or bad) C libraries: stp, yices`, build the solvers with the same
`PREFIX` as the compiler build and retry the compiler target. Avoid Cabal's
suggested `--extra-lib-dirs`, which records the directory in the package
registration.

A relative `PREFIX` names a directory under the one where `make` starts, so
give an absolute path when the calls start in different directories. The
build tree keeps links to `PREFIX/lib/SAT` for programs run in place
(section 4), and only a rebuild of the library renews them: after a change
of `PREFIX`, run `make -C src/comp clean` first.

BSC can use system solver shared libraries with compatible names and ABIs.
The standard Make build still builds and installs the vendored copies; it
has no option to select only system libraries. At least one real solver is
required; [INSTALL.md](../INSTALL.md#optionally-avoiding-the-compile-of-stp-or-yices)
describes replacing one backend with a stub.

## 4. Build hooks and generated files

[`SetupHooks.hs`](../SetupHooks.hs) configures Tcl, generates `Warmup`,
refreshes `BuildVersion`, arranges solver lookup in the build tree, and performs the
Linux symbol cleanup. Its comments describe the implementation.

The library compiles the Tcl binding with the Tcl headers; only `bluetcl`
links libtcl, so the other programs do not depend on it at run time.
The shared library therefore has undefined Tcl symbols, which the dynamic
linker binds on first use: `ghci` loads the library, but not with eager
binding (`LD_BIND_NOW=1`).

The symbol cleanup is partial. The linker computes the build-id note of an
executable before the hook removes the symbols, so two builds whose stub
file names differ in length still differ in that note. The shared library
keeps its symbols.

Changing a configure hook does not make `cabal-install` reconfigure an
existing build tree; after editing `preConfComponent`, run `make -C src/comp
clean` (or `cabal clean`) before rebuilding.

`Warmup` works around observed GHC rewrite-rule nondeterminism caused by
external-interface load ordering.
It is separate from the object-code ordering addressed by
`-fobject-determinism`. Every root module in the library (one importing no
other library module) must `import Warmup ()`.
`src/comp/check-warmup-roots.sh` checks this invariant.

`Warmup` imports the exposed modules of the library's direct dependencies.
It cannot import a hidden module or a module of an indirect dependency; GHC
loads those interfaces when a module first needs them. An incremental build
does not compile `Warmup` again, so the first module that GHC recompiles
loads the interfaces. A module compiled with `-O0` would then drop their
unfoldings and rules for the rest of that run, unless its `OPTIONS_GHC`
pragma also sets `-fno-ignore-interface-pragmas`.

`src/comp/update-build-version.sh` maintains `src/comp/BuildVersion.hs` as
the version shared by the compiler and Bluesim. Make refreshes it before
invoking Cabal. The hook also runs the script, but a direct `cabal build`
can skip it when only Git metadata changes; use Make to keep the version
current. Set `NOUPDATEBUILDVERSION=1` to preserve a custom or frozen file.
The module is also listed in `extra-source-files`, so a changed version
rebuilds the package even when no other source changed.
See [Exporting the source code](../INSTALL.md#exporting-the-source-code)
for Git archives and frozen or custom versions.
`cabal sdist` packages the file, so it works only after a build. A tree
unpacked from the result has no Git metadata and keeps the file it has.

## 5. Project settings and variants

[`cabal.project`](../cabal.project) enables parallel module compilation on
GHC >= 9.12 with `-fobject-determinism` enabled for all packages.
`semaphore: True` shares a single job limit across
`cabal` and `ghc`. Older GHCs compile each package serially while still
building independent dependency packages in parallel. A serial compile of
the `bsc` package takes about four times as long as one with 12 jobs
(`src/comp/Makefile` has the measurement); GHC 9.12 or later keeps the
parallel compile.

`GHCJOBS` (default: the number of logical CPUs, at most 16, and fewer on a
machine with little memory; `src/comp/default-ghc-jobs.sh`) sets `cabal build -j`. The
project also sets `optimization: 2` and writes `.ghc.environment.*` files for
`ghci` and `runghc` (`src/comp/.ghci`). Any `ghc` started inside the
checkout reads that file and sees the build's package set.

`index-state` pins the Hackage snapshot used to resolve dependencies.
See [INSTALL.md](../INSTALL.md#haskell-libraries-via-cabal)
for the required Cabal version and index setup.
Dependencies are built into Cabal's shared store (the directory
`cabal path --store-dir` reports) rather than a per-checkout store, both to
avoid rebuilding dependencies across checkouts
and because the shared library's `rpath` references the store path.

Each build variant imports `cabal.project`:

| Make option | Project file | Change |
| --- | --- | --- |
| `BSC_BUILD=NOOPT` | `cabal.project.noopt` | Disable optimization. |
| `BSC_BUILD=DEBUG` | `cabal.project.debug` | Add `-dcore-lint -debug` to `bsc`. |
| `BSC_BUILD=PROF` | `cabal.project.prof` | Enable profiling (`all-functions`) and `-with-rtsopts=-H256m -K256m -i1`. |

For example, `make install-src BSC_BUILD=PROF`. Put local overrides in
`cabal.project.local`, or `cabal.project.<variant>.local` for a variant.
To increase the built programs' default stack cap from
10 MiB to 32 MiB while preserving their other normal RTS defaults, put this
in `cabal.project.local`:

```cabal
package bsc
  ghc-options: "-with-rtsopts=-H256m -K32m -i1"
```

For a profiling build, use `cabal.project.prof.local` instead and choose the
stack cap appropriate for that build (the profiling default is 256 MiB).
Make selects GHC with `GHC=`. Its `GHCRTSFLAGS` variable controls GHC's own
runtime while compiling BSC; it does not set the built programs' RTS defaults.

`Setup.hs` is provided only because `cabal check` requires it for
`build-type: Hooks`.

## 6. Adding modules and executables

Add library modules under one of the library's `hs-source-dirs` and list them
in `exposed-modules` in `bsc.cabal`. If a new module imports no other library
modules, add `import Warmup ()`.

Add executable entry modules under `src/comp/app` with `module Main_<name>` and
declare the stanza in `bsc.cabal`:

```cabal
executable example
  import: common_exes
  ghc-options: -main-is Main_example
  main-is: example.hs
```

Add the name to the matching list in `src/comp/Makefile` (`UTILEXES` for a
utility) so that `make` builds and installs it.

## 7. The reproducible-build check

`util/check-reproducible-build.sh run` tests build determinism across six fresh checkouts
of `HEAD` (`c-j1` as the reference, `a-j1`, `c-j16`, `c-j64`, `a-j64`, and
`d-j64`), building and installing each in its own directory at the `-j` count
in its name, hashing the build tree and the installed tree `inst`, and comparing every leg
against the reference. The serial legs (`c-j1`, `a-j1`) also rebuild in place
with no changes and, on GHC >= 9.12, after a comment edit and its revert. They
first edit one optimised module (`Libs/IOUtil.hs`). Then they build
`Parser/Classic/CParser.hs` with a temporary pragma
`-O0 -fno-ignore-interface-pragmas`, edit it together with four optimised
modules, one of which (`TclParseUtils.hs`) imports it and so is compiled after
it, and compare the revert with the build before that edit. Run
`util/check-reproducible-build.sh` with no arguments for subcommand and environment-variable
usage. `util/check-reproducible-build-test.sh` tests the script itself on small
made-up checkouts.

A leg gives its count to Cabal, and GHC takes its jobs from the project's job
semaphore, as in any build. Where the count is above the number of CPUs, the
leg also passes `-jN` to GHC itself, which then does not use the semaphore:
that keeps GHC at one capability a CPU, where under the semaphore it runs one,
each with its own allocation area, for every job it holds. `make` itself runs
one job a CPU on every leg. So the Bluespec libraries and the C and C++
libraries of the installed tree are compared across checkout paths and in-place
rebuilds, not across job counts.

Objects, archives, shared libraries, programs and installed files are compared
as bytes. An interface is compared as the text that `ghc --show-iface` prints
for it, without its `interface hash` line and its `flags: fingerprint` line
(`flag hash` up to GHC 9.12), so two interfaces that differ only in those
lines count as the same. The packages that the build depends on are built
once, by the reference leg, and the other legs take them from the Cabal
store: the check compares builds of this package, not of its dependencies.

`.github/workflows/cabal.yml` runs the check (one job per platform on
`ubuntu-24.04` and `macos-15`) on pull requests that touch build files,
nightly, and on manual dispatch (defaulting to GHC 9.14.1), uploading the hash
lists, toolchain records, and logs as an artifact. Source-only PRs skip this
workflow because `src/comp/check-warmup-roots.sh` already enforces the
`Warmup` root-import invariant on every PR. If the check fails, check for a
root module missing `import Warmup ()`, non-deterministic interface content, or
an executable entry module discrepancy. For a difference under `installed`,
look in the file for a checkout path, a date or an archive member time, for
example with `strings` or `readelf --debug-dump=info`.
