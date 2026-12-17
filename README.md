# leap

Leap is a Lean 4 toolchain written from scratch in Rust, with its own independent type-checking kernel ([`leap-kernel`](kernel/)). It includes a native parser, elaborator, metaprogramming runtime, Lake-compatible build driver, and language server, and runs directly on existing Lean 4 projects without modifying `lean-toolchain` or replacing your Lean installation.

[Changelog](CHANGELOG.md) · [Published Lean versions](https://leap.mitscha-baude.at/versions.txt) · [Release list](https://leap.mitscha-baude.at/tags.txt)

## Install

Leap supports **Linux x86-64 with AVX2 (`x86-64-v3`)**. You need `curl`, `tar`, `sha256sum`, `git`, a C compiler (`cc`), `nm`, and `flock`; you do not need Lean, `elan`, or Rust installed.

```sh
curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh
```

To pin a specific release tag from [the release list](https://leap.mitscha-baude.at/tags.txt), pass the tag to the installer:

```sh
curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh -s -- <TAG>
```

The installer verifies the release download against its checksum and installs Leap under `~/.leap`. Open a new terminal or add `~/.leap/bin` to your `PATH`:

```sh
export PATH="$HOME/.leap/bin:$PATH"
```

Keep your project's `lean-toolchain` file as it is. Leap reads `lean-toolchain` and downloads the matching published toolchain on first use if it is not installed yet.

### Upgrading, toolchains, and troubleshooting

- `leap update` (alias `leap self-update`): installs the newest release for each installed Lean version (`--check` checks without installing, `--prune` removes older releases, `leap update <TAG>` installs a specific release).
- `leap toolchain list|install VERSION|remove VERSION`: lists installed and published toolchains, installs a toolchain for a Lean version, or removes one.
- `leap cache status` / `leap cache clean`: inspects or clears cached build data under `~/.cache/leap` while keeping installed toolchains.
- **`leap: command not found`?** Open a new terminal, export `~/.leap/bin` on `PATH`, or run `"$HOME/.leap/bin/leap" toolchain list`.
- **No release for your Lean version?** Compare `cat lean-toolchain` with [published Lean versions](https://leap.mitscha-baude.at/versions.txt); if the version is not listed, use stock Lean for that project.
- **Uninstall:** remove `~/.leap`, `~/.cache/leap`, and the `PATH` line added to your shell profile.

## Using Leap with Lake

From any Lake project directory (containing `lakefile.lean` or `lakefile.toml`), run `leap` in place of `lake`:

```sh
leap build
```

Leap reads your lakefile and `lake-manifest.json` directly, downloads prebuilt dependency caches when available, converts up-to-date stock `.olean` files, and elaborates the remaining modules from source. Every module built from source or converted from stock `.olean` is checked by `leap-kernel`. Leap stores its compiled Lake configuration under `.lake/leap/config`, leaving stock Lake's `.lake/config` intact.

Common commands:

- `leap build [TARGET…]`: builds the project's default targets or named libraries, executables, modules, facets, custom Lake targets, or `.lean` files. Pass `--no-olean` to build without reusing stock `.olean` files, `--wfail` to fail on warnings (including cached warnings replayed from imported dependencies), or `-j N` to cap concurrent workers.
- `leap exe NAME [ARG…]`: builds executable `NAME` and runs it with arguments.
- `leap lean [OPTIONS] FILE`: builds a workspace module or standalone `.lean` file with Lake's `moreLeanArgs`, your `-D` flags, and `leanOptions` (later values win; `weakLeanArgs` applies to imported dependencies, matching Lake).
- `leap env lean [OPTIONS] FILE`: runs `lean` with Lean's defaults plus your explicit flags and stock-compatible output, skipping cached dependency warnings.
- `leap -d DIR …`: runs the command in another project directory.

## Language server

Leap ships a Lean 4 language server and `lean`/`lake` entry points that work with the standard VS Code extension (`leanprover.lean4`) and other LSP clients, supporting diagnostics, progress reporting, Infoview goals and widgets, hover, go-to-definition (including Lean core sources), completions, symbols, references, rename, and incremental re-elaboration.

1. Link Leap as an `elan` toolchain (`install.sh` does this automatically when `elan` is present):

   ```sh
   elan toolchain link leap ~/.leap/front
   ```

2. Build the project once so Leap's module artifacts for its imports are ready:

   ```sh
   leap build
   ```

3. Switch the project to the `leap` toolchain without editing `lean-toolchain`:

   ```sh
   elan override set leap
   ```

4. Open the project in VS Code (if it is already open, run **Lean 4: Restart Server**).

To switch a project back to stock Lean, run `elan override unset` and restart the language server. Because `elan` links `leap` to `~/.leap/front`, upgrade Leap with `leap update` rather than `elan update`.

## Compatibility

- **Platform and Lean versions**: Linux x86-64 with AVX2; see [published Lean versions](https://leap.mitscha-baude.at/versions.txt) for supported releases.
- **Projects and libraries**: Compatible with Lake projects (`lakefile.lean` and `lakefile.toml`), Lean core and its compiled IR, Mathlib, software-verification libraries (including CompPoly, CompStark, Aeneas, Clean, and Veil), precompiled modules, `extern_lib`, `moreLinkObjs`, and native executables.
- **Stock `.olean` interoperability**: Leap reuses up-to-date stock `.olean` files (such as those fetched by `lake exe cache get`), checking each converted module with `leap-kernel` before caching it and falling back to source elaboration if conversion declines a module. Leap writes its own `.oleap` artifacts rather than `.olean` files, so stock Lean and Lake do not consume Leap's build outputs.
- **Known differences from stock Lean**: A proof can time out in `leap-kernel` at the same heartbeat limit when comparing applications of the same function with repeated arguments; check the unchanged file with stock Lean before raising the limit. If a metaprogram catches a type mismatch after a declaration check has used part of its heartbeat budget, Leap can give recovery a fresh budget and install a named axiom where stock leaves the name unavailable (use `#print axioms` to check dependencies). Leap rejects conflicting definitions of the same name even when one enters through a private import. Diagnostic wording and warning counts can differ slightly from stock Lean.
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

If a parallel build runs out of memory, use `leap -j 2 build` to limit concurrent workers.

## Goals

1. **Fast building and checking.** Individual users and agents build Lean and verify Lean proofs much faster than currently possible, especially during ongoing development.
2. **Zero-knowledge proofs in Lean.** Prove properties of closed-source software to the outside world: the statement is Lean, the proof is hidden and replaced by a zk proof that anyone can check cheaply.
3. **Scaling Lean for end-to-end software verification.** Toward verification at the assembly level and formally verified compilers.
4. **Developer tooling and agent skills.** "Bun, but for Lean": a formatter, fast package and build tooling, skills that make agents better at Lean.
5. **The formal theory of Lean itself.** Beyond formalized kernels: an end-to-end formalized Lean compiler.
6. **Formal verification beyond Lean.** Bring formal verification to a wider set of languages and ecosystems.

## Repository layout

| Path | Contents |
| --- | --- |
| [`leap/`](leap/) | Rust Lean 4 parser, elaborator, `lean-rt` metaprogramming runtime, `leap` CLI, and language server |
| [`kernel/`](kernel/) | `leap-kernel`, the independent Rust Lean 4 kernel, and its Lean soundness verification |
| [`release/`](release/) | Release packaging, version launcher (`front.sh`), binary cache scripts, and publishing scripts |
| [`bench/`](bench/) | CI gates, validation lanes, remote VM runner, benchmarks, and regressions |
| [`lab/`](lab/) | Design notes, literature references, discussions, prototypes, one-off measurement write-ups, and exploratory work |

See [`CHANGELOG.md`](CHANGELOG.md) for release notes, [`install.sh`](install.sh) for the installer, and [`CONTRIBUTING.md`](CONTRIBUTING.md) for pull request checks.
