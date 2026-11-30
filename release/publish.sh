#!/usr/bin/env bash
# release/publish.sh DIST ROOT: publish the release that release/build.sh made in DIST into the web root ROOT:
# ROOT/releases/TAG/ (the tarball, SHA256SUMS, metadata.json), ROOT/install.sh (this directory's), and ROOT/latest, the
# newest published tag by version order. A tag is published once: its files never change after.
set -euo pipefail
dist=$(realpath "$1")
root=$(realpath -m "$2")
here=$(cd "$(dirname "$0")" && pwd)
tag=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["tag"])' "$dist/metadata.json")
name=leap-$tag-linux-x86_64
(cd "$dist" && sha256sum -c --quiet SHA256SUMS)
[ ! -e "$root/releases/$tag" ] || { echo "release/publish.sh: $tag is published already" >&2; exit 1; }
mkdir -p "$root/releases"
rm -rf "$root/releases/$tag.tmp"
mkdir "$root/releases/$tag.tmp"
cp "$dist/$name.tar.gz" "$dist/SHA256SUMS" "$dist/metadata.json" "$root/releases/$tag.tmp/"
chmod -R a+rX "$root/releases/$tag.tmp"
mv "$root/releases/$tag.tmp" "$root/releases/$tag"
install -m 644 "$here/install.sh" "$root/install.sh.tmp" && mv "$root/install.sh.tmp" "$root/install.sh"
ls "$root/releases" | grep -E '^v[0-9]' | grep -v '\.tmp$' | sort -V | tail -1 > "$root/latest.tmp"
chmod 644 "$root/latest.tmp" && mv "$root/latest.tmp" "$root/latest"
echo "release/publish.sh: $tag published in $root (latest: $(cat "$root/latest"))"
