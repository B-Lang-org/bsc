#!/usr/bin/env bash

# The packages the bdw tests need: the list in bdw's own
# .github/workflows/install_dependencies_testsuite_ubuntu.sh at the commit
# checkout_possible_branch.sh pins. It is copied here so that no script
# from another repo runs as root. Compare the two lists again when that
# pin moves.

apt-get update

# NB itk depends on itcl, tk and tcl, so no need to install those separately.
# For the moment, bdw only works with itk3
apt-get install -y \
    ccache \
    build-essential \
    lld \
    tcsh \
    dejagnu \
    iverilog \
    itk3 \
    xvfb
