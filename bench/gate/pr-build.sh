#!/usr/bin/env bash
# Use the release's data only. Each revision builds its own executable and native library.
set -euo pipefail
git worktree add --detach "$RUNNER_TEMP/base" "$BASE"
tag=4.36-0.6
name=leap-$tag-linux-x86_64
key=b22df80dae8f0bc24f3d0f8e4017c3a5481499115ba6038763b4ebf0f1303b62
for rev in "$BASE" HEAD; do
  if [[ $(python3 bench/remote/leapmeta-key.py dir "$rev") != "$key" ]]; then
    echo "::error::The $tag toolchain data is incompatible with $rev. Compare with freshly built dependency sets using the internal gate."
    exit 1
  fi
done
export SCRATCH="$RUNNER_TEMP/data"
export LEAP_TOOLCHAIN="$SCRATCH/deps/leap/$key"
mkdir -p "$LEAP_TOOLCHAIN"
curl -fsSL --retry 3 "https://leap.mitscha-baude.at/releases/4.36.0/$tag/$name.tar.gz" -o "$RUNNER_TEMP/set.tar.gz"
echo "2b125fd738239d3057bbd4e25a0bea3512843157a5219995eee6c73cb4884834  $RUNNER_TEMP/set.tar.gz" | sha256sum -c -
tar -xzf "$RUNNER_TEMP/set.tar.gz" -C "$LEAP_TOOLCHAIN" --strip-components=2 "$name/toolchain"
rm "$RUNNER_TEMP/set.tar.gz"
printf 'SCRATCH=%s\nLEAP_TOOLCHAIN=%s\n' "$SCRATCH" "$LEAP_TOOLCHAIN" >> "$GITHUB_ENV"
for tree in "$RUNNER_TEMP/base" "$GITHUB_WORKSPACE"; do
  (
    cd "$tree/elab"
    echo "Building $(git rev-parse HEAD)"
    cargo build --locked --release --bin leap-elab
    ./native.sh
    ln -s leap-elab target/release/leap
  )
done
