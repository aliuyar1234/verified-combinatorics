#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
URL="https://github.com/aliuyar1234/edge-folkman-652/releases/download/v2026.12-lean4/triangular652-certificates.tar.zst"
EXPECTED_SHA256="f719d0b8c8b30d8cc5eb873733503ce40999f2fb9c7a9e6e1db5a57bbd454c24"
DEST_DIR="$ROOT/certificates"
TARGET_DIR="$DEST_DIR/triangular652"

if [ -d "$TARGET_DIR" ] && [ "$(find "$TARGET_DIR" -maxdepth 1 -name '*.bin' | wc -l | tr -d ' ')" -eq 103 ]; then
  echo "certificates/triangular652/ already present (103 binary witness files)."
  exit 0
fi

command -v curl >/dev/null 2>&1 || { echo "Error: curl is required." >&2; exit 1; }
command -v zstd >/dev/null 2>&1 || { echo "Error: zstd is required to decompress triangular652-certificates.tar.zst." >&2; exit 1; }

mkdir -p "$DEST_DIR"
TMP_ARCHIVE="$(mktemp "$DEST_DIR/.triangular652.XXXXXX.tar.zst")"
trap 'rm -f "$TMP_ARCHIVE"' EXIT

echo "Downloading triangular652-certificates.tar.zst from GitHub Release v2026.12-lean4..."
curl -fL --retry 3 --retry-delay 2 -o "$TMP_ARCHIVE" "$URL"

if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL_SHA256="$(sha256sum "$TMP_ARCHIVE" | awk '{print $1}')"
elif command -v shasum >/dev/null 2>&1; then
  ACTUAL_SHA256="$(shasum -a 256 "$TMP_ARCHIVE" | awk '{print $1}')"
else
  echo "Error: sha256sum or shasum is required to verify the archive checksum." >&2
  exit 1
fi

if [ "$ACTUAL_SHA256" != "$EXPECTED_SHA256" ]; then
  echo "Error: SHA-256 mismatch!" >&2
  echo "  expected: $EXPECTED_SHA256" >&2
  echo "  actual:   $ACTUAL_SHA256" >&2
  exit 1
fi

echo "SHA-256 verified ($EXPECTED_SHA256). Extracting to $TARGET_DIR ..."
rm -rf "$TARGET_DIR"
zstd -dc "$TMP_ARCHIVE" | tar -C "$DEST_DIR" -xf -

COUNT="$(find "$TARGET_DIR" -maxdepth 1 -name '*.bin' | wc -l | tr -d ' ')"
if [ "$COUNT" -ne 103 ]; then
  echo "Error: expected 103 .bin files in $TARGET_DIR, found $COUNT." >&2
  exit 1
fi

echo "Done: $TARGET_DIR contains $COUNT binary witness files (696,915,924 bytes)."
