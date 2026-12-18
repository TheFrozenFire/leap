# Fast first build from the leap cache

A fresh project that imports Mathlib builds from the leap cache with `leap cache get` then `leap build`. This note is about making that first build much faster than stock's `lake exe cache get` then `lake build`, with lower peak memory.

## Where the time and the bytes go

Measured on an Intel Core Ultra 5 235 (14 cores) with leap 4.36-0.9 and Mathlib fc4f59e577fe, with a fresh home, using the `run-cache.sh` harness (medians of two ABBA rounds) and profiling runs.

| | Stock | Leap |
| --- | ---: | ---: |
| First build, wall | 27.5 s | 65.3 s |
| Peak anonymous memory | 0.53 GiB | 1.22 GiB |
| Peak PSS | 7.21 GiB | 2.97 GiB |
| Bytes downloaded | 461 MB (9117 `.ltar`, 6.8 GB unpacked) | 891 MB (one archive, 6.11 GB unpacked) |

Leap's 65 s:

- `leap cache get`, 32–34 s: one curl download of the 891 MB mathlib archive into a file (27.8 s at 32 MB/s), then its SHA-256, a single-threaded zstd decode and untar, and artifact verification, in sequence.
- `leap build`, 29–30 s, mostly serial (24 s user, 12 s system CPU):
  - building native libraries: 4.7 s
  - workspace plan: 2 s
  - the kernel image: 22.8 s, replaying 9117 modules into the kernel and writing a 1.36 GB image plus a 240 MB dependency snapshot
  - the project itself: under 0.5 s

The link is the bound for the download: the archive comes at 32 MB/s whether over one HTTP stream or 4, 8 or 16 range requests. Without fewer bytes, the download alone takes about as long as stock's whole first build.

The archive by artifact section:

| Section | Raw | zstd-3 | Share of compressed | Read by the first build | Read by a later build |
| --- | ---: | ---: | ---: | ---: | ---: |
| Constants | 2.71 GB | 576 MB | 49% | 1.45 GB | 0.18 GB |
| ColdEntries | 0.93 GB | 229 MB | 20% | 0.36 GB | 0.04 GB |
| Kernel | 0.79 GB | 189 MB | 16% | all | none |
| Entries | 0.42 GB | 90 MB | 8% | 0.32 GB | 0.21 GB |
| Ir | 0.28 GB | 59 MB | 5% | 0.27 GB | 0.11 GB |
| Module, Records | 0.11 GB | 22 MB | 2% | all | little |
| Headers | 0.88 GB | 8 MB | 1% | | |

"Read" is the artifacts' resident page-cache bytes after evicting them and building. It is page-granular with readahead, so it overcounts. The first build reads most of everything because it makes the kernel image and the dependency snapshot. A later build, which has them, reads well under a tenth of the archive. The zstd window does not matter: 2^27 and 2^29 compress the archive's tar to the same size.

What the first build derives:

| Derived | Raw | zstd-19 | Cost to make |
| --- | ---: | ---: | ---: |
| Kernel image | 1.36 GB | 465 MB | about 20 s of replay |
| Dependency snapshot | 240 MB | 27 MB | a few seconds |

## Direction

Being much faster than stock on this link means about 400 MB or less on the wire, with the remaining local work hidden under the download. Four parts follow from the measurements, in order of what each needs.

1. **Streaming get.** Decode, untar, hash and verify while the archive downloads, so that `leap cache get` takes the download's time. This needs no format change.
2. **Get prepares the build.** Once its artifacts are in, `leap cache get` makes the dependency snapshot, the kernel image and the native libraries a build of the workspace needs. Ideally it starts while later artifacts are still arriving, with the archive ordered so that a module's imports come before it. `leap build` then finds them made. This needs no format change.
3. **A lean import archive and a lazy tier.** The archive a project downloads holds only what importing needs: headers, Module, Records, Entries, the dependency snapshot and the kernel environment. Constants, Ir and ColdEntries live server-side in a packed file with an index. The build fetches a module's sections by HTTP range request the first time it touches them, and puts them in the user's cache. A later build, or another project on the same dependencies, finds them there. This changes how artifacts reach the store, but not the artifact format.
4. **A kernel environment without imported proofs.** The kernel image is 465 MB compressed: too much to ship as it is, and too slow to replay. An importer's kernel never needs an imported theorem's proof. By proof irrelevance, defeq of propositions never unfolds one, and a module is not re-checked when it is imported. A kernel environment that keeps theorems' types and drops their values, shipped in the import archive or replayed from a proof-free kernel section, could be a fraction of the size. This changes the kernel's image and possibly the Kernel section, so it is the kernel team's and the artifact format's to decide.

## Open questions

- How much of the Kernel and Constants sections is theorem values? This decides the gain from part 4.
- Does anything in a dependency build read an imported theorem's value: the kernel, `#print`, `simp`'s or `rfl`'s use of `theorem` bodies, `@[implemented_by]`, decidability instances, the IR? Each such path needs the lazy tier to supply it.
- Are the kernel image and the dependency snapshot byte-identical across homes and machines for a given binary and dependency set? Only then can they ship.
- How many range requests does a typical project's first build make, and how long do they take on a slow link? The lazy tier should batch them per module and prefetch along the import order.
- What peak memory does each part leave? Stock's is 0.53 GiB anonymous.
- Each part should land separately, with a `run-cache.sh` measurement.
