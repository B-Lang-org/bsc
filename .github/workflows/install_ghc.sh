#!/usr/bin/env bash

# Install GHC and cabal-install with ghcup, for this and later steps of a
# GitHub Actions job. Nothing runs unchecked: the ghcup binary must match
# the SHA-256 below, and ghcup checks the GHC and cabal bindists against
# the hashes in its metadata at the commit below. ghcup gets a directory
# of its own, so no ghcup config, cache or GHC from the runner image is
# used.
#
# To move to a newer ghcup, take the hashes from
# https://downloads.haskell.org/ghcup/<version>/SHA256SUMS; for newer
# metadata, take a commit of https://github.com/haskell/ghcup-metadata
# and the file name the ghcup version reads.
#
# Usage: install_ghc.sh <ghc-version> <cabal-version>

set -euo pipefail

if [ $# -ne 2 ]; then
    echo "Usage: $0 <ghc-version> <cabal-version>" >&2
    exit 1
fi
GHC_VERSION=$1
CABAL_VERSION=$2

GHCUP_VERSION=0.2.7.1
GHCUP_METADATA=https://raw.githubusercontent.com/haskell/ghcup-metadata/ae917931648dac21f7d205b0a600f0bf849ac02b/ghcup-0.1.0.yaml

case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
        GHCUP_PLATFORM=x86_64-linux
        GHCUP_SHA256=d083ff040b5113d65189f2ee1e86d71ce6561c12d270cddb225a4d788a79d0cc ;;
    Linux-aarch64)
        GHCUP_PLATFORM=aarch64-linux
        GHCUP_SHA256=0b0645c5b5008e1ee86b1f4cf416b4439521694ab79dd80e871b7fc7affd9c76 ;;
    Darwin-arm64)
        GHCUP_PLATFORM=aarch64-apple-darwin
        GHCUP_SHA256=da6d0c9aa71ddb99eacd0c6a0465dae8a68c6641c5a9361eb591ceb61331e1ac ;;
    Darwin-x86_64)
        GHCUP_PLATFORM=x86_64-apple-darwin
        GHCUP_SHA256=618a76a59ffe7a08cfc9ab1ce588edaca0c5c26eeac0d37335df14e530c059b5 ;;
    *)
        echo "No pinned ghcup for $(uname -s) $(uname -m)" >&2
        exit 1 ;;
esac

if ! [[ $GHC_VERSION =~ ^[0-9]+(\.[0-9]+)+$ ]]; then
    echo "GHC version must be a version number such as 9.6.7, not '$GHC_VERSION'" >&2
    exit 1
fi

# ghcup ignores GHCUP_INSTALL_BASE_PREFIX when this is set
if [ -n "${GHCUP_USE_XDG_DIRS+set}" ]; then
    echo "GHCUP_USE_XDG_DIRS is set, so ghcup would not use its own directory" >&2
    exit 1
fi

export GHCUP_INSTALL_BASE_PREFIX="${RUNNER_TEMP:?}/ghcup"
mkdir "$GHCUP_INSTALL_BASE_PREFIX"
bindir="$GHCUP_INSTALL_BASE_PREFIX/.ghcup/bin"
mkdir -p "$bindir"

curl -sSfL -o "$bindir/ghcup.unchecked" \
    "https://downloads.haskell.org/ghcup/$GHCUP_VERSION/$GHCUP_PLATFORM-ghcup-$GHCUP_VERSION"
sha256=$(shasum -a 256 "$bindir/ghcup.unchecked" | cut -d ' ' -f 1)
if [ "$sha256" != "$GHCUP_SHA256" ]; then
    echo "ghcup $GHCUP_VERSION for $GHCUP_PLATFORM has SHA-256 $sha256, expected $GHCUP_SHA256" >&2
    exit 1
fi
chmod 755 "$bindir/ghcup.unchecked"
mv "$bindir/ghcup.unchecked" "$bindir/ghcup"
export PATH="$bindir:$PATH"

# Fetch the metadata on every run (meta-cache 0) and fail if that fails
# (Strict), so ghcup never reads a cached copy in its place
ghcup config set "{\"url-source\": {\"OwnSource\": \"$GHCUP_METADATA\"}, \"meta-mode\": \"Strict\", \"meta-cache\": 0}"

ghcup install ghc --set "$GHC_VERSION"
ghcup install cabal --set "$CABAL_VERSION"

installed=$(ghc --numeric-version)
if [ "$installed" != "$GHC_VERSION" ]; then
    echo "Asked for GHC $GHC_VERSION, but ghc is $installed" >&2
    exit 1
fi
echo "ghcup $GHCUP_VERSION, metadata $GHCUP_METADATA"
echo "ghc $installed at $(command -v ghc)"
echo "cabal $(cabal --numeric-version) at $(command -v cabal)"

echo "GHCUP_INSTALL_BASE_PREFIX=$GHCUP_INSTALL_BASE_PREFIX" >> "${GITHUB_ENV:?}"
echo "$bindir" >> "${GITHUB_PATH:?}"
