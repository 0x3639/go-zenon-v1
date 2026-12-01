# Reproducible, SHA-256 pinned Bend 2.0.40 runtime image for go-zenon-v1 formal verification.
# Used for offline (--network none, :ro mount) Step 0/1/3 checks when BEND_MODE=docker
# (or as the base image for Dockerfile.verdict).

FROM debian:bookworm-slim

ARG BEND_VERSION=2.0.40
ARG BEND_SHA_ARM64=2f42a6fa34ecdaa71ae105e5fa734f9a07e129d333e45448ab6d2ff03a837570
ARG BEND_SHA_X64=c9ff8d67bd903fb6ad9a26b43d8a62c01021de82a44d55ce4a3dcd4732113d6b

RUN apt-get update \
  && apt-get install -y --no-install-recommends ca-certificates curl \
  && rm -rf /var/lib/apt/lists/*

RUN set -eu; \
  case "$(uname -m)" in \
    aarch64|arm64) arch=arm64; sum="${BEND_SHA_ARM64}";; \
    x86_64|amd64)  arch=x64;   sum="${BEND_SHA_X64}";; \
    *) echo "unsupported CPU architecture: $(uname -m)" >&2; exit 1;; \
  esac; \
  name="bend-${BEND_VERSION}-linux-${arch}.tar.gz"; \
  curl --proto '=https' --tlsv1.2 -fsSL -o "/tmp/${name}" \
    "https://github.com/bendlang/bend/releases/download/v${BEND_VERSION}/${name}"; \
  echo "${sum}  /tmp/${name}" | sha256sum -c -; \
  mkdir -p /opt && tar -xzf "/tmp/${name}" -C /opt && rm "/tmp/${name}"

ENV BEND_NO_TELEMETRY=1 \
    PATH="/opt/bend/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    HOME=/tmp

RUN useradd -m -u 10001 bend

USER bend
WORKDIR /work
ENTRYPOINT ["bend"]
