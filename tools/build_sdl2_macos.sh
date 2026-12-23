#!/usr/bin/env bash
# The standalone app links SDL2 statically. Homebrew's sdl2 alias can
# resolve to sdl2-compat, which requires an external SDL3 runtime.
set -euo pipefail

version=2.32.10
sha256=5f5993c530f084535c65a6879e9b26ad441169b3e25d789d83287040a9ca5165
prefix="$PWD/.lake/sdl2"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"

curl -fsSL --retry 3 "https://github.com/libsdl-org/SDL/releases/download/release-$version/SDL2-$version.tar.gz" -o SDL2.tar.gz
echo "$sha256  SDL2.tar.gz" | shasum -a 256 -c -
tar -xzf SDL2.tar.gz
cd "SDL2-$version"
./configure --prefix="$prefix" --enable-static --disable-shared
make -j"$(sysctl -n hw.ncpu)"
make install
test -s "$prefix/lib/libSDL2.a"
