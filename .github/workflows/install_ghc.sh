#!/usr/bin/env bash

# Install GHC and cabal-install with ghcup, for this and later steps of a
# GitHub Actions job. Nothing runs unchecked: the ghcup binary and the
# ghcup metadata must match the SHA-256s below, and ghcup checks the GHC
# and cabal bindists against the hashes in that metadata. ghcup gets a
# directory of its own, so no ghcup config, cache or GHC from the runner
# image is used.
#
# To move to a newer ghcup, take the hashes from
# https://downloads.haskell.org/ghcup/<version>/SHA256SUMS; for newer
# metadata, take a commit of https://github.com/haskell/ghcup-metadata,
# the file name the ghcup version reads, and the SHA-256 of that file.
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
GHCUP_METADATA_SHA256=b18877df4deaf9ed90ca64d3969472e79cc994159a0b1513639558bf892ce05f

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

# Download URL $1 to file $2, trying a failed transfer again, and fail
# unless the SHA-256 of the result is $3
fetch_checked () {
    local sha256
    curl -sSfL --retry 5 --retry-all-errors -o "$2.unchecked" "$1"
    sha256=$(shasum -a 256 "$2.unchecked" | cut -d ' ' -f 1)
    if [ "$sha256" != "$3" ]; then
        echo "$1 has SHA-256 $sha256, expected $3" >&2
        exit 1
    fi
    mv "$2.unchecked" "$2"
}

export GHCUP_INSTALL_BASE_PREFIX="${RUNNER_TEMP:?}/ghcup"
mkdir "$GHCUP_INSTALL_BASE_PREFIX"
bindir="$GHCUP_INSTALL_BASE_PREFIX/.ghcup/bin"
mkdir -p "$bindir"

fetch_checked "https://downloads.haskell.org/ghcup/$GHCUP_VERSION/$GHCUP_PLATFORM-ghcup-$GHCUP_VERSION" \
    "$bindir/ghcup" "$GHCUP_SHA256"
chmod 755 "$bindir/ghcup"
export PATH="$bindir:$PATH"

# Every ghcup command of the job reads this checked copy of the metadata, so
# none of them downloads it again or fails because that download failed
metadata="$GHCUP_INSTALL_BASE_PREFIX/${GHCUP_METADATA##*/}"
fetch_checked "$GHCUP_METADATA" "$metadata" "$GHCUP_METADATA_SHA256"
ghcup config set "{\"url-source\": {\"OwnSource\": \"file://$metadata\"}}"

ghcup install ghc --set "$GHC_VERSION"
ghcup install cabal --set "$CABAL_VERSION"

# The runner image's own ghc and cabal stay further along PATH
for tool in ghc cabal; do
    found=$(command -v "$tool" || true)
    if [ "$found" != "$bindir/$tool" ]; then
        echo "$tool is '$found', expected $bindir/$tool" >&2
        exit 1
    fi
done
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
