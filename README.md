# leap

Leap is a Lean 4 toolchain written from scratch in Rust, with its own independent type-checking kernel ([`leap-kernel`](kernel/)). It includes a native parser, elaborator, metaprogramming runtime, Lake-compatible build driver, and language server, and runs directly on existing Lean 4 projects without modifying `lean-toolchain` or replacing your Lean installation.

[Release notes](https://leap.mitscha-baude.at/CHANGELOG.md) · [Published Lean versions](https://leap.mitscha-baude.at/versions.txt) · [Full installation and CLI guide](https://leap.mitscha-baude.at/#install)

## Install

Leap supports **Linux x86-64 with AVX2 (`x86-64-v3`)**. You need `curl`, `tar`, `sha256sum`, `git`, a C compiler (`cc`), `nm`, and `flock`; you do not need Lean, `elan`, or Rust installed.

```sh
curl -fsSL https://leap.mitscha-baude.at/install.sh | sh
```

The installer verifies the release checksum and installs Leap under `~/.leap`. Open a new terminal or add `~/.leap/bin` to your `PATH`:

```sh
export PATH="$HOME/.leap/bin:$PATH"
```

Keep your project's `lean-toolchain` file as it is. Leap selects the toolchain matching `lean-toolchain` and downloads the published release on first use. Use `leap update` to upgrade installed toolchains, `leap toolchain list|install|remove` to manage Lean versions, and `leap cache status|clean` to inspect or clear `~/.cache/leap`.

## Using Leap with Lake

From any Lake project directory (containing `lakefile.lean` or `lakefile.toml`), use `leap` in place of `lake`:

```sh
leap build
```

Leap reads your lakefile and `lake-manifest.json` directly, downloads prebuilt dependency caches when available, converts up-to-date stock `.olean` files, and elaborates the remaining modules from source. Every module built from source or converted from stock `.olean` is checked by `leap-kernel`. Leap stores its compiled Lake configuration under `.lake/leap/config`, leaving stock Lake's `.lake/config` intact.

Common commands:

- `leap build [TARGET…]`: build the project's default targets or named libraries, executables, modules, facets, custom Lake targets, or `.lean` files. Pass `--no-olean` to build without reusing stock `.olean` files, `--wfail` to fail on warnings, or `-j N` to limit concurrent workers.
- `leap exe NAME [ARG…]`: build executable `NAME` and run it with arguments.
- `leap lean [OPTIONS] FILE`: check a workspace module or standalone `.lean` file with Lake's `leanOptions` and `-D` overrides.
- `leap env lean [OPTIONS] FILE`: run `lean` with Lean's defaults plus explicit flags and stock-compatible output, skipping cached dependency warnings.
- `leap -d DIR …`: run a command in another project directory.

## Language server

Leap ships a Lean 4 language server and `lean`/`lake` entry points that work with the standard VS Code extension (`leanprover.lean4`) and other LSP clients, supporting diagnostics, progress reporting, Infoview goals and widgets, hover, go-to-definition, completions, symbols, references, rename, and incremental re-elaboration.

1. Link Leap as an `elan` toolchain (`install.sh` does this automatically when `elan` is present):

   ```sh
   elan toolchain link leap ~/.leap/front
   ```

2. Build the project once so Leap's module artifacts for its imports are ready:

   ```sh
   leap build
   ```

3. Enable the `leap` toolchain for the project without editing `lean-toolchain`:

   ```sh
   elan override set leap
   ```

4. Open the project in VS Code (if it is already open, run **Lean 4: Restart Server**).

To switch a project back to stock Lean, run `elan override unset` and restart the language server. Because `elan` links `leap` to `~/.leap/front`, upgrade Leap with `leap update` rather than `elan update`.

## Compatibility

- **Platform and Lean versions**: Linux x86-64 with AVX2; see [published Lean versions](https://leap.mitscha-baude.at/versions.txt) for supported releases.
- **Projects and libraries**: Compatible with Lake projects (`lakefile.lean` and `lakefile.toml`), Lean core and its compiled IR, Mathlib, software-verification libraries (including CompPoly, CompStark, Aeneas, Clean, and Veil), precompiled modules, `extern_lib`, `moreLinkObjs`, and executables.
- **Stock `.olean` interoperability**: Leap reuses up-to-date stock `.olean` files (such as those fetched by `lake exe cache get`), checking each converted module with `leap-kernel` before caching it and falling back to source elaboration if conversion declines a module. Leap writes its own `.oleap` artifacts rather than `.olean` files, so stock Lean and Lake do not consume Leap's build outputs.
- **Not yet supported**: macOS and other non-Linux platforms, Lean versions outside the published list, and general Lake subcommands such as `lake script` (use stock `lake` for scripts).

## Speed and memory

> **Placeholder:** benchmark numbers to be filled from the release benchmark matrix.

| Workload | Metric | Stock Lean | Leap | Ratio |
| --- | --- | ---: | ---: | ---: |
| Full project build (cold) | Wall time | TBD | TBD | TBD |
| Full project build (cold) | Peak memory | TBD | TBD | TBD |
| Incremental proof edit | Wall time | TBD | TBD | TBD |
| Editor open / edit loop | Wall time | TBD | TBD | TBD |
| Dependency build (Mathlib) | Wall time / peak memory | TBD | TBD | TBD |

_Benchmark environment, Lean version, project revisions, and command lines: TBD._

## Repository layout

| Path | Contents |
| --- | --- |
| [`elab/`](elab/) | Rust Lean 4 parser, elaborator, `lean-rt` metaprogramming runtime, `leap` CLI, and language server |
| [`kernel/`](kernel/) | `leap-kernel`, the independent Rust Lean 4 kernel, and its Lean soundness verification |
| [`release/`](release/) | Release packaging, installer (`install.sh`), version launcher (`front.sh`), cache scripts, and changelog |
| [`bench/`](bench/) | CI gates, validation lanes, remote VM runner, benchmarks, and regressions |
| [`lab/`](lab/) | Design notes, literature references, discussions, prototypes, one-off measurement write-ups, and exploratory work |

See [`CONTRIBUTING.md`](CONTRIBUTING.md) for pull request checks.
