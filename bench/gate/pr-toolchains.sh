#!/usr/bin/env bash
# Install the two toolchains that the checkout pins on a fresh GitHub-hosted runner.
set -euo pipefail
cd elab
rustup show active-toolchain
echo "RUSTUP_TOOLCHAIN=$(rustup show active-toolchain | cut -d' ' -f1)" >> "$GITHUB_ENV"
cd lean-meta
curl --fail --silent --show-error --location --retry 3 \
  https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o "$RUNNER_TEMP/elan.tar.gz"
echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $RUNNER_TEMP/elan.tar.gz" | sha256sum -c -
tar -xzf "$RUNNER_TEMP/elan.tar.gz" -C "$RUNNER_TEMP" elan-init
"$RUNNER_TEMP/elan-init" -y --no-modify-path --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
"$HOME/.elan/bin/elan" toolchain install "$(cat lean-toolchain)"
