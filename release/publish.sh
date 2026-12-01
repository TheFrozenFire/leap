#!/usr/bin/env bash
# release/publish.sh DIST ROOT: publish the release that release/build.sh made in DIST into the web root ROOT:
# ROOT/releases/TAG/ (the tarball, SHA256SUMS, metadata.json), its binary cache into ROOT/cache/FORMAT/ (release/cache.sh's
# DIST/cache), then the site's own files from this directory:
# ROOT/install.sh, ROOT/README.md with ROOT/index.html rendering it (pandoc), and ROOT/latest, the newest published tag
# by version order. A tag's files never change: publishing a published tag checks that they are the same, and
# refreshes the site's files.
set -euo pipefail
dist=$(realpath "$1")
root=$(realpath -m "$2")
here=$(cd "$(dirname "$0")" && pwd)
tag=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["tag"])' "$dist/metadata.json")
name=leap-$tag-linux-x86_64
(cd "$dist" && sha256sum -c --quiet SHA256SUMS)
if [ -e "$root/releases/$tag" ]; then
  cmp -s "$dist/SHA256SUMS" "$root/releases/$tag/SHA256SUMS" && cmp -s "$dist/metadata.json" "$root/releases/$tag/metadata.json" ||
    { echo "release/publish.sh: $tag is published with other files" >&2; exit 1; }
else
  mkdir -p "$root/releases"
  rm -rf "$root/releases/$tag.tmp"
  mkdir "$root/releases/$tag.tmp"
  cp "$dist/$name.tar.gz" "$dist/SHA256SUMS" "$dist/metadata.json" "$root/releases/$tag.tmp/"
  chmod -R a+rX "$root/releases/$tag.tmp"
  mv "$root/releases/$tag.tmp" "$root/releases/$tag"
fi

# The release's binary cache (release/cache.sh's DIST/cache/FORMAT/KEY.tar.zst and .sha256) into ROOT/cache/FORMAT/,
# each archive checked, written beside its place and renamed into it, its .sha256 last (the client reads an archive
# only with it). A key published already stays as it is. ROOT/cache/FORMAT/index.txt lists the keys.
for dir in "$dist"/cache/*/; do
  [ -d "$dir" ] || continue
  format=$(basename "$dir")
  mkdir -p "$root/cache/$format"
  for sum in "$dir"*.tar.zst.sha256; do
    [ -e "$sum" ] || continue
    archive=${sum%.sha256}
    key=$(basename "$archive" .tar.zst)
    [ ! -e "$root/cache/$format/$key.tar.zst.sha256" ] || continue
    (cd "$dir" && sha256sum -c --quiet "$(basename "$sum")")
    cp "$archive" "$root/cache/$format/$key.tar.zst.tmp" && chmod 644 "$root/cache/$format/$key.tar.zst.tmp"
    mv "$root/cache/$format/$key.tar.zst.tmp" "$root/cache/$format/$key.tar.zst"
    cp "$sum" "$root/cache/$format/$key.tar.zst.sha256.tmp" && chmod 644 "$root/cache/$format/$key.tar.zst.sha256.tmp"
    mv "$root/cache/$format/$key.tar.zst.sha256.tmp" "$root/cache/$format/$key.tar.zst.sha256"
  done
  (cd "$root/cache/$format" && ls | sed -n 's/\.tar\.zst\.sha256$//p' | sort) > "$root/cache/$format/index.txt.tmp"
  chmod 644 "$root/cache/$format/index.txt.tmp" && mv "$root/cache/$format/index.txt.tmp" "$root/cache/$format/index.txt"
done

# Each site file is written beside its place and renamed into it.
put() { chmod 644 "$root/$1.tmp" && mv "$root/$1.tmp" "$root/$1"; }
cp "$here/install.sh" "$root/install.sh.tmp" && put install.sh
cp "$here/README.md" "$root/README.md.tmp" && put README.md
pandoc --standalone --from gfm --to html5 --metadata title=leap --metadata pagetitle=leap \
  --include-in-header=<(cat <<'STYLE'
<style>
body { max-width: 46rem; margin: 2rem auto; padding: 0 1rem; font: 16px/1.55 system-ui, sans-serif; color: #1f2328; background: #fff; }
header#title-block-header { display: none; }
pre, code { font: 14px/1.45 ui-monospace, monospace; background: #f6f8fa; }
pre { padding: .8rem 1rem; overflow-x: auto; border-radius: 6px; }
code { padding: .1em .3em; border-radius: 4px; }
pre code { padding: 0; }
a { color: #0969da; }
@media (prefers-color-scheme: dark) {
  body { color: #e6edf3; background: #0d1117; }
  pre, code { background: #161b22; }
  a { color: #4493f8; }
}
</style>
STYLE
) "$here/README.md" -o "$root/index.html.tmp" && put index.html
ls "$root/releases" | grep -E '^v[0-9]' | grep -v '\.tmp$' | sort -V | tail -1 > "$root/latest.tmp" && put latest
echo "release/publish.sh: $tag published in $root (latest: $(cat "$root/latest"))"
