# leap

Leap is a Lean 4 toolchain written in Rust. Use `leap build` in place of `lake build` in an existing project. This is a preview.

## Install

**Linux x86-64 with AVX2 (x86-64-v3).** You need `curl`, `tar`, `sha256sum`, `git`, a C compiler (`cc`), `nm` and `flock`. You don't need Lean, elan or Rust. [Check which Lean versions are published](https://leap.mitscha-baude.at/versions.txt).

```sh
curl -fsSL https://leap.mitscha-baude.at/install.sh | sh
```

The installer verifies the download against the release checksum and installs it under `~/.leap`. Open a new terminal, or use the PATH command printed by the installer. In Bash or Zsh with the default install location:

```sh
export PATH="$HOME/.leap/bin:$PATH"
```

### Build your first project

From the directory containing your project's `lakefile.lean` or `lakefile.toml`, run:

```sh
leap toolchain list
leap build
```

The first command lists installed and published toolchains. The second builds the default targets. **Keep your existing `lean-toolchain` file.** For example, a project pinned to `leanprover/lean4:v4.36.0` selects Lean 4.36.0. Leap downloads the matching release on first use if it is published but not installed. No editor changes are needed for command-line builds.

The first build can take longer because Leap downloads or builds dependencies and prepares local caches. For a sense of disk usage, release @TAG@ downloads @COMPRESSED@ and takes @UNPACKED@ installed. Its first build of a project using the matching Mathlib cache downloads another @DOWNLOAD@ and leaves @CACHE@ in `~/.cache/leap`.

### Upgrade and troubleshoot

- **Already installed?** Run `leap update`, then `leap toolchain list`. If your installation predates the `leap toolchain` command, rerun the installer above.
- **`leap: command not found`?** Open a new terminal or apply the PATH command above. Run `"$HOME/.leap/bin/leap" toolchain list` to check a default installation directly.
- **No release for your Lean version?** Compare `cat lean-toolchain` with the [published versions](https://leap.mitscha-baude.at/versions.txt). If the version isn't listed, use stock Lean for that project. If it is listed, you can install it explicitly, for example `leap toolchain install 4.36.0` for Lean 4.36.0.
- **Want to pin a release?** Choose a tag from [the release list](https://leap.mitscha-baude.at/tags.txt) and pass it to the installer, for example `curl -fsSL https://leap.mitscha-baude.at/install.sh | sh -s -- @TAG@`.

See [editor setup](#editor) for VS Code and [releases and upgrades](#releases-and-upgrades) for cleanup and removal.

## Use

In a project using a supported Lean version:

- `leap build [TARGET…]` builds the project's default targets or the libraries, executables, modules, custom Lake targets or Lean files you name. Leap uses its prebuilt dependency cache when available, converts up-to-date stock `.olean` files and builds the remaining modules from source. Use `leap build --no-olean` to skip stock modules and cached results that depend on them. A failed module makes the command exit with status 1.
- `leap exe NAME [ARG…]`: builds the executable NAME and runs it with the arguments.
- `leap lean FILE`: builds a workspace module or standalone `.lean` file and prints its messages.
- `leap update` (alias `leap self-update`): installs the newest release for each Lean version installed and for the latest release's, and reports each version change (`--check` checks without installing, `--prune` removes the releases older than their Lean version's newest, `leap update @TAG@` installs a specific release).
- `leap toolchain list|install VERSION|remove VERSION`: lists the installed toolchains and the Lean versions leap has releases for, installs the toolchain for a Lean version, or removes one.
- `leap cache status` / `leap cache clean`: inspect or clear cached build data under `~/.cache/leap` (keeping installed toolchains).
- `leap -d DIR …`: runs the command in the project at DIR instead of the current directory.

Keep `lean-toolchain` as it is. leap reads the project's lakefile and manifest the way Lake does.

To check one file with a 20,000-heartbeat limit and treat warnings as errors, run `leap lean -DmaxHeartbeats=20000 -DwarningAsError=true File.lean`. The flags apply to that file. Imported modules keep their own build settings. For a project-wide policy, set both options in the lakefile’s `leanOptions` and run `leap build`.

For the requested file, `leap lean` applies `-D` flags from `moreLeanArgs` first, then your command-line flags, then `leanOptions`. Later values win. A scoped `set_option` can override the result. Scratch files outside declared libraries use the root package’s settings. As in Lake, `weakLeanArgs` applies to builds and imported dependencies, but `leap lean` skips it for the requested file.

To check a file with explicit flags even when the lakefile sets the same options, run `leap env lean -DmaxHeartbeats=20000 -DwarningAsError=true File.lean`. This uses Lean’s defaults plus your flags for that file. Imported modules keep their Lake settings.

`leap build` and `leap lean` replay cached warnings from imported dependencies. Use `--wfail` to fail on these warnings too. For a single file, `leap env lean` shows the file's own diagnostics and skips cached dependency warnings.

A new Mathlib project: `lake new NAME math` takes Mathlib's master, which may need a newer Lean than 4.36, so its `lake exe cache get` can fail. Pin Mathlib to a supported release in `lakefile.toml`, in its `[[require]]` entry: `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"` (Mathlib v4.36.0) with `lean-toolchain` set to `leanprover/lean4:v4.36.0` (or `rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"` with `leanprover/lean4:v4.35.0`), and run `lake update`.

## Editor

leap ships `lean` and `lake` entry points and a Lean 4 language server for each supported Lean version that works with the standard VS Code extension (`leanprover.lean4` / `vscode-lean4`) and other LSP clients.

1. **Link leap as an elan toolchain.** If `elan` is installed when you run `install.sh`, the installer links `~/.leap/front` as the `leap` toolchain automatically: its `lean` and `lake` run the leap toolchain of the project's Lean version. If you installed `elan` later, link it once:

   ```sh
   elan toolchain link leap ~/.leap/front
   ```

2. **Build the project once with leap** so leap's module artifacts for the project's imports are ready:

   ```sh
   leap build
   ```

3. **Switch the project to the `leap` toolchain** without modifying `lean-toolchain`:

   ```sh
   elan override set leap
   ```

4. **Open the project in VS Code** with the `leanprover.lean4` extension installed. If VS Code was already open on the project, run `Lean 4: Restart Server` from the command palette. Diagnostics, file progress, Infoview goals/widgets, hover, go-to-definition (including Lean core sources), completions, symbols, references, rename and incremental re-elaboration run on leap.

To switch a project back to stock Lean:

```sh
elan override unset
```

Then run `Lean 4: Restart Server` in VS Code.

Because `elan` links `leap` to `~/.leap/front`, `elan update` does not update leap; run `leap update` instead (then `Lean 4: Restart Server` if VS Code is open).

## What works

- Leap's kernel checks proofs in source builds. The nightly suite builds Mathlib, CompPoly, CompStark, the Aeneas library, Clean and Veil and compares their results with stock Lean.
- Lean core with its compiled IR, and Lean's test suite (all of it runs; a handful of tests are recorded deviations from stock).
- Projects with native code: `extern_lib`, `moreLinkObjs` and precompiled modules; executables.
- Leap's kernel checks converted stock modules before caching them. If a module fails conversion, Leap tries to build it from source. Leap stores its compiled Lake configuration in `.lake/leap/config`, so stock Lake can keep using `.lake/config`.
- Every release must pass CI and the full nightly suite on the same revision of main.

## Speed and memory

A first build can spend much of its time downloading, converting or compiling dependencies. To measure your edit cycle, run `leap build` again with no changes, then edit a proof and repeat the command. An edit to a shared module can rebuild many more files than an edit to a leaf module. Keep the same targets, CPU allocation and dependency setup when comparing with `lake build`.

If a parallel build runs out of memory, try `leap -j 2 build` to limit the number of concurrent workers. A single large module can still exceed the available memory.

## Proof checks and known differences

- A proof can time out in Leap's kernel even when stock Lean accepts it at the same heartbeat limit. This can happen when comparing applications of the same function with repeated arguments. Check the unchanged file with stock Lean before increasing the limit.
- If a metaprogram catches a type mismatch after a declaration check has used part of its heartbeat budget, Leap can give recovery a fresh budget and introduce a named axiom. Stock Lean can leave that name unavailable. Use `#print axioms MyTheorem` to check a downstream theorem's dependencies.
- Leap can reject conflicting definitions with the same name when one is visible only through a private import. Stock Lean can accept that import graph.
- Diagnostic wording and warning counts can differ between Leap and stock Lean.

## Not yet

- macOS and other platforms; Lean versions other than 4.35 and 4.36.
- Prebuilt dependencies exist only for Mathlib's v4.36.0 (fc4f59e577) and v4.35.0 (56a005855e) and the packages below them: a project on another Mathlib converts its stock `.olean` files when `lake exe cache get` fetched them, and otherwise builds it from source on its first build.
- Handing builds back to stock: leap writes its own module artifacts, not `.olean` files, so stock Lean and Lake can't use what leap built (leap does reuse stock's `.olean` files, see What works).
- General support for Lake commands such as `lake script`. Use stock Lake for scripts.

## Releases and upgrades

Run `leap update` (or `leap update --prune` to also remove older versions from `~/.leap/toolchains`) to upgrade to the latest release in place; your `elan` `leap` toolchain link and editor setup stay connected. Each release records its artifact format in `metadata.json` next to its tarball, and `CHANGELOG.md` says what each release changed. Artifacts built by a release with a different format are rebuilt on first use. To uninstall, delete `~/.leap`, `~/.cache/leap` and the PATH line the installer added to your shell profile.
