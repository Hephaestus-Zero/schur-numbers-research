#!/usr/bin/env bash
# Run from lean/ on an x86_64 Linux runner.
set -euo pipefail

archive="$RUNNER_TEMP/elan.tar.gz"
curl --fail --silent --show-error --location \
  --connect-timeout 15 --max-time 90 --retry 4 --retry-all-errors \
  --retry-max-time 240 --output "$archive" \
  https://github.com/leanprover/elan/releases/download/v4.2.3/elan-x86_64-unknown-linux-gnu.tar.gz
echo "df0b2b3a439961ffcbb3985214365ffe40f49bc871df04dff268c7d8e21ca8b2  $archive" | sha256sum -c -
tar -xzf "$archive" -C "$RUNNER_TEMP" elan-init
"$RUNNER_TEMP/elan-init" -y --no-modify-path --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"

# Install exactly the repository toolchain, with a second attempt for
# transient release-download failures. Each attempt has a time limit.
toolchain="$(cat lean-toolchain)"
if ! timeout 10m "$HOME/.elan/bin/elan" toolchain install "$toolchain"; then
  timeout 10m "$HOME/.elan/bin/elan" toolchain install "$toolchain"
fi
"$HOME/.elan/bin/lean" --version
"$HOME/.elan/bin/lake" --version
