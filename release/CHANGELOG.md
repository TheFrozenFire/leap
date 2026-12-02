# Changelog

## v0.1.4

- `leap build` reuses stock Lean 4.35.0's builds: each `.olean` file Lake takes as up to date (built by stock Lean or fetched by `lake exe cache get`) is converted once, checked by leap's kernel and kept in `~/.cache/leap`, instead of building its module. A file leap cannot verify is skipped with the reason printed, and its module is built from source. All of Mathlib converts.
- `leap build --no-olean` takes no stock `.olean` file: leap builds every module itself.
- A build that runs leap again inside it (a package's build programs) no longer crashes.
- The binary cache is read from the release server's directory of the binary's Lean version (`/cache/4.35.0`).

## v0.1.3

- Binary cache hits across checkouts of the same project, with download progress and one cached/built summary line.
- A no-op build after a build takes the cached plan; `leap cache status` counts each file once.
- A build of all of Mathlib no longer hangs.
- Language server: completion, a faster first open of a file, and `lean --help`, `lean FILE` and `lake env` in the toolchain shims.

## v0.1.2

- Quiet Lake-style progress, Lake-compatible flags and log levels, and the `lean-toolchain` check.
- `leap update` (alias `leap self-update`), with update hints.
- File paths and custom Lake targets as build targets, `--targets-file`, and `leap cache status` / `leap cache clean`.
- The installer replaces an earlier install's elan link; language-server restart fixes.

## v0.1.1

- Mathlib's dependencies download from the release server's binary cache instead of building from source.
- Editor support: a language server for VS Code and other LSP clients, with `lean` and `lake` entry points and the elan toolchain link.
- Live build progress, `leap --version` and `--help`; executables written to Lake's `.lake/build/bin`.

## v0.1.0

- First release: `leap build`, `leap exe` and `leap lean` build Lean 4.35 projects (all of Mathlib, CompPoly, CompStark, the Aeneas library, Clean and veil) from source, with nothing from stock Lean, checked by leap's own kernel.
