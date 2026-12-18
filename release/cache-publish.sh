#!/usr/bin/env bash
# release/cache-publish.sh OUT CACHE: the binary caches that release/cache-package.sh packed into OUT/LEAN/FORMAT/ onto
# the server's directory CACHE/LEAN/FORMAT/, which it serves as https://leap.mitscha-baude.at/cache/. Each archive is
# checked, its files (KEY.tar.zst and the ones the pack writes beside it) written beside their place and renamed into it,
# its .sha256 last: a client reads an archive only with it. A key published already stays as it is.
# CACHE/LEAN/FORMAT/index.txt lists the keys.
set -euo pipefail
out=$(realpath "$1")
cache=$(realpath "$2")
put() { cp "$1" "$2.tmp" && chmod 644 "$2.tmp" && mv "$2.tmp" "$2"; }
for dir in "$out"/*/*/; do
  [ -d "$dir" ] || continue
  format=$(realpath --relative-to="$out" "$dir")
  mkdir -p "$cache/$format"
  chmod a+rX "$cache/${format%/*}" "$cache/$format"
  for sum in "$dir"*.tar.zst.sha256; do
    [ -e "$sum" ] || continue
    key=$(basename "$sum" .tar.zst.sha256)
    [ ! -e "$cache/$format/$key.tar.zst.sha256" ] || continue
    (cd "$dir" && sha256sum -c --quiet "$key.tar.zst.sha256")
    for f in "$dir$key".*; do
      [ "$f" = "$sum" ] || put "$f" "$cache/$format/${f##*/}"
    done
    put "$sum" "$cache/$format/$key.tar.zst.sha256"
    echo "release/cache-publish.sh: $format/$key"
  done
  (cd "$cache/$format" && ls | sed -n 's/\.tar\.zst\.sha256$//p' | sort) > "$cache/$format/index.txt.tmp"
  chmod 644 "$cache/$format/index.txt.tmp" && mv "$cache/$format/index.txt.tmp" "$cache/$format/index.txt"
done
