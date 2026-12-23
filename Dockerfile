# Build the Linux x86-64 archive from any host with amd64 Docker support.
FROM debian:bookworm-slim AS toolchain
RUN test "$(dpkg --print-architecture)" = amd64 && apt-get update && \
    apt-get install -y --no-install-recommends \
      build-essential ca-certificates curl libsdl2-dev pkg-config python3 zstd && \
    rm -rf /var/lib/apt/lists/*

WORKDIR /src
COPY lean-toolchain ./
# Check the pinned Linux archive before extracting any executables.
RUN version="$(sed -n 's|^leanprover/lean4:v||p' lean-toolchain)" && \
    curl -fsSL --retry 3 "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-linux.tar.zst" -o /tmp/lean.tar.zst && \
    echo 'dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1  /tmp/lean.tar.zst' | sha256sum -c - && \
    mkdir /opt/lean && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean && \
    rm /tmp/lean.tar.zst
ENV PATH="/opt/lean/bin:${PATH}"
RUN lean --version

FROM toolchain AS player
ENV LEAN_NUM_THREADS=4
COPY lake-manifest.json *.lean ./
COPY AssetCompiler/ AssetCompiler/
COPY Second/ Second/
COPY assets/ assets/
COPY timing/ timing/
COPY native/ native/
RUN lake build second

FROM player AS build
COPY LICENSE ./
COPY notices/ notices/
COPY tools/ tools/
RUN lake run app

FROM build AS test
RUN lake build tests
RUN python3 -B tools/check_sdl.py
RUN lake test

FROM scratch AS archive
COPY --from=build /src/.lake/build/*.tar.gz /
