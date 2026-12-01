#!/bin/sh
# install.sh [TAG]: install leap, the release TAG (the latest one by default), into $LEAP_HOME (~/.leap):
#   curl -fsSL https://leap.mitscha-baude.at/install.sh | sh
#   curl -fsSL https://leap.mitscha-baude.at/install.sh | sh -s -- v0.1.0
# It downloads the release's tarball, checks it against the release's SHA256SUMS, unpacks it into
# $LEAP_HOME/releases/TAG, makes it $LEAP_HOME/current, links its toolchain set where leap reads it
# (~/.cache/leap/toolchains/leanprover--lean4---v4.35.0), puts `leap` in $LEAP_HOME/bin and that directory on PATH in
# new shells (the user's POSIX shell profiles, and fish's conf.d), and, with elan installed and a release that has
# `lean` and `lake`, links it as the elan toolchain `leap`. Then `leap build` in a Lean 4.35 project builds it, as
# `lake build` does.
# leap needs Linux on x86_64 with AVX2 (x86-64-v3), git, a C compiler (`cc`, for projects with C code) and `nm`.
set -eu
url=${LEAP_RELEASE_URL:-https://leap.mitscha-baude.at}
home=${LEAP_HOME:-$HOME/.leap}
toolchain=leanprover--lean4---v4.35.0

fail() { echo "install.sh: $*" >&2; exit 1; }
[ "$(uname -s)" = Linux ] && [ "$(uname -m)" = x86_64 ] || fail "leap runs on Linux x86_64 only"
grep -qw avx2 /proc/cpuinfo || fail "leap needs a CPU with AVX2 (x86-64-v3)"
for tool in curl tar sha256sum git cc nm; do
  command -v "$tool" > /dev/null || fail "leap needs $tool; install it first"
done

tag=${1:-$(curl -fsSL "$url/latest")}
case $tag in v[0-9]*) ;; *) fail "not a release tag: $tag" ;; esac
name=leap-$tag-linux-x86_64
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "Downloading leap $tag"
curl -fSL --progress-bar -o "$tmp/$name.tar.gz" "$url/releases/$tag/$name.tar.gz"
echo "Verifying and extracting leap $tag..."
curl -fsSL -o "$tmp/SHA256SUMS" "$url/releases/$tag/SHA256SUMS"
(cd "$tmp" && sha256sum -c --quiet SHA256SUMS) || fail "the download does not match the release's SHA256SUMS"

mkdir -p "$home/releases" "$home/bin"
rm -rf "$home/releases/$tag.tmp"
mkdir "$home/releases/$tag.tmp"
tar -C "$home/releases/$tag.tmp" -xzf "$tmp/$name.tar.gz"
rm -rf "$home/releases/$tag"
mv "$home/releases/$tag.tmp/$name" "$home/releases/$tag"
rmdir "$home/releases/$tag.tmp"
ln -sfn "releases/$tag" "$home/current"
ln -sfn ../current/bin/leap "$home/bin/leap"
mkdir -p "$HOME/.cache/leap/toolchains"
ln -sfn "$home/current/toolchain" "$HOME/.cache/leap/toolchains/$toolchain"

# leap's bin on PATH in new shells: a line in each POSIX shell profile the user has (~/.profile only when there is no
# other profile and no fish), and fish's own conf.d file when fish is the login shell or configured.
line="export PATH=\"$home/bin:\$PATH\""
changed=
for profile in "$HOME/.bash_profile" "$HOME/.bashrc" "$HOME/.zshrc" "$HOME/.profile"; do
  [ -e "$profile" ] || continue
  grep -qxF "$line" "$profile" || printf '\n# leap\n%s\n' "$line" >> "$profile"
  changed="$changed ~/${profile#"$HOME/"}"
done
fish=
case ${SHELL:-} in *fish) fish=1 ;; esac
[ -d "$HOME/.config/fish" ] && fish=1
if [ -n "$fish" ]; then
  mkdir -p "$HOME/.config/fish/conf.d"
  printf '# leap\nfish_add_path %s\n' "$home/bin" > "$HOME/.config/fish/conf.d/leap.fish"
  changed="$changed ~/.config/fish/conf.d/leap.fish"
fi
if [ -z "$changed" ]; then
  printf '\n# leap\n%s\n' "$line" >> "$HOME/.profile"
  changed=" ~/.profile"
fi
case ${SHELL:-} in *fish) now="fish_add_path $home/bin" ;; *) now=$line ;; esac

# A release with `lean` and `lake` is an elan toolchain: linked as `leap`, so that editors run leap's language server
# in a project whose active elan toolchain is `leap`.
elan=$(command -v elan 2> /dev/null || true)
if [ -z "$elan" ] && [ -x "${ELAN_HOME:-$HOME/.elan}/bin/elan" ]; then
  elan="${ELAN_HOME:-$HOME/.elan}/bin/elan"
fi
if [ -n "$elan" ] && [ -x "$home/current/bin/lean" ]; then
  # An earlier install's link (an upgrade, a re-run) is replaced: elan refuses to link over one.
  "$elan" toolchain uninstall leap > /dev/null 2>&1 || true
  "$elan" toolchain link leap "$home/current" > /dev/null
  echo "Linked it as the elan toolchain \`leap\`: \`elan override set leap\` in a project makes its editor use leap."
fi
echo "Installed leap $tag in $home/releases/$tag: \`leap build\` in a Lean 4.35 project builds it."
echo "Added leap to PATH for new shells in$changed; for this shell, run: $now"
