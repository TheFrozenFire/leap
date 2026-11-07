# Library models and remaining boundaries

`Model/Library.lean` defines tuple/Box/String/Vec hash delegation, Box/String/Cow formatting delegation, forward/reverse byte search, checked ToPrimitive conversion, raw string ranges, allocation layouts, Vec reserve contents, constrained Arc mutable borrows and Vec capacity, stable sorting for pure lawful keys, and the program-restricted OnceLock projection. Its lemmas state the callback, size, ordering and cache-coherence premises explicitly. `Model/FxHash.lean` defines rustc-hash 2.1.3 byte writes and finalization for the kernel's pinned x86-64 ABI. `Model/FxHashSpec.lean` checks independent Rust reference vectors at short-input, bulk-loop and write boundaries.

The inventory below includes every explicit axiom in the external/model modules, plus the four process contracts in `Shell.lean`. Imported Aeneas/library axioms are outside this inventory. An unresolved extraction boundary is a missing refinement obligation, not a claim that Rust itself has unspecified behavior. No proof should use unconstrained output at such a boundary as evidence of Rust behavior.

## Interfaces that prevent deterministic definitions

`Aeneas.Std.core.hash.Hasher` retains only `write` and `finish`; Rust also dispatches `write_u8/u32/u64/u128/isize/usize`, `write_str` and `write_length_prefix`. `Hash` retains `hash` but erases `hash_slice`, whose primitive implementations write a packed byte slice rather than repeatedly hashing each element. Two Rust implementations may agree on all retained fields and disagree on an erased method. In particular rustc-hash's primitive writes are not byte writes. Repair requires retaining these methods in the extracted dictionaries and updating their implementations. Defining primitive hashes through byte writes would silently pick the wrong Rust behavior.

The two specialized Bool::then and two Iterator::all signatures omit their closure dictionaries. The generated callback bodies appear after, and depend on, the recursive functions using these operations. A definition cannot refer to those later bodies from `FunsExternal`. Repair requires higher-order extraction or one shared recursive component, rather than a fresh opaque callback axiom.

`size_of` receives only a Lean Type. Rust layouts cannot be recovered from it because translation identifies types with different layouts, such as Arc<T> and T. Its callers are `Store.size` and parser/accounting diagnostics; size also controls cache clearing in the process shell. A layout dictionary or monomorphized size constants must be preserved. `Result::from_iter` additionally needs the shared error slot used by Rust's short-circuit adapter: the imported arbitrary FromIterator returns neither iterator state nor that slot. Eagerly scanning everything would mis-model a collector that stops early. Its only direct generated reference is the implementation dictionary wrapper.

`core.fmt.Arguments` and `core.fmt.rt.Argument` are Unit in the imported library, and the constructors erase literal pieces and values. Thus every `alloc.fmt.format` call receives the same argument; an axiom at that signature cannot recover distinct strings such as `u1` and `u2`. The output is verdict-relevant: `Environment.intern_name` formats escaped and numeric components before inserting `name_map`; `append_after` concatenates a component and suffix; `inductive.fresh_universe` constructs `uN`; `Nested.recursor_names` constructs `rec_N`; and `Nested.auxiliary_name` formats numeric suffixes. These names are compared and tested for collisions. Diagnostic-only uses include Checker/Engine show functions, JSON/checker error messages, error context, stderr and reader-thread I/O errors. Full verdict refinement needs preserved formatting arguments or verified concrete name-construction models; it cannot classify all formatting as error-only.

## Stateful and nondeterministic operations

Vec capacity and allocation identity are absent from the content model. `reserve_contents_spec` proves content preservation under the requested count bound, following the allocation abstraction used by Aeneas containers; it does not specify a growth policy or establish cross-call capacity coherence. The capacity boundary asserts only the universal lower bound for one observed capacity. Arc reference counts and weak pointers are likewise erased. Its boundary specifies both possible mutable-borrow outcomes and the valid backward-borrow updates without selecting a branch for a proof.

Rust sort_by_key leaves the key-call count and order unspecified. For a pure state-preserving extractor and a total, transitive key comparison with coherent Ord::cmp and PartialOrd::lt, `SortWitness` fixes the ordering independently of that schedule. The model returns List.mergeSort's stable sorted permutation and proves permutation, sortedness and stability through `mergeSort_zipIdx`. Its effectful/unlawful domain remains opaque. The kernel's only sort_by_key call is the constructor-position sort in inductive.add; connecting its generated dictionary to SortWitness remains a bridge obligation. No sort_unstable function occurs among these external declarations.

OnceLock tokens erase cell identity and state. The projection recomputes the initializer and is restricted to this program: native.authorized owns a private three-cell LOADED static, and its only access is LOADED[i].get_or_init(|| Reference::load(REFERENCES[i])). Each cell is initialized only with its associated immutable include_str! reference. These facts are checked at kernel/src/native.rs:27–34,318–324. `CacheCoherent` requires the associated initializer to return one successful pure value and the cell to be empty or contain that value; `once_recompute_refines` proves the cached and recomputed results agree under that premise. Proving successful loading of each pinned reference and insensitivity of observed reference contents to allocation/hash-table layout remains necessary for the concrete program bridge. The projection is not a general OnceLock model and does not preserve allocation identity or initializer work.

## Explicit axiom inventory

### Remaining function boundaries (21)

- `core.bool.Bool.thenVspine_typeclosure` — spine-type callback is omitted and belongs to a later recursive component; deterministic extraction obligation.
- `core.bool.Bool.thenU32recursor_rules_preserve_typesclosureclosure` — recursor callback is omitted and depends on the later generated checker; deterministic extraction obligation.
- `core.io.error.Error.Insts.CoreFmtDisplay.fmt` — reader-thread diagnostic sink, outside sequential semantic roots.
- `core.iter.traits.iterator.Iterator.all0T0exprclosurePairShared7U32Shared8U32.default` — matcher callback/backward borrow is omitted from the specialized signature; deterministic extraction obligation.
- `core.iter.traits.iterator.Iterator.all0T0kindclosurePairShared7RuleShared8Rule.default` — rule-matcher callback/backward borrow is omitted from the specialized signature; deterministic extraction obligation.
- `core.mem.size_of` — Rust layout identity is erased by translation to Lean Type; deterministic extraction obligation.
- `core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter` — generic collector loses the adapter’s shared error slot; deterministic extraction obligation.
- `std.env.var_os` — process environment is external and may contain arbitrary bytes.
- `std.io.stdio._eprint` — stderr I/O and sink outcomes are external.
- `std.sync.mpsc.SyncSender.send` — reader-thread channel scheduling and failure are process behavior.
- `std.sync.mpsc.Receiver.try_recv` — reader-thread channel readiness and failure depend on scheduling.
- `alloc.io.read.Read.read.default` — reader input and I/O failure are external.
- `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc` — allocator ABI and allocation failure are external; not called from sequential semantic roots.
- `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc_zeroed` — allocator ABI and allocation failure are external; not called from sequential semantic roots.
- `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.dealloc` — allocator ABI and allocation failure are external; not called from sequential semantic roots.
- `mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.realloc` — allocator ABI and allocation failure are external; not called from sequential semantic roots.
- `parse.Input.finish` — process-level completion contract, interpreted by Shell.finish_spec.
- `ingest.lines` — process-level input contract, interpreted by Shell.lines_spec.
- `ingest.linesT0readclosure` — reader-closure shell contract, interpreted by Shell.read_lines_spec.
- `main` — whole-process entry point; environment, I/O and threads are external.
- `parse.Input.submit` — process-level scheduling contract, interpreted by Shell.submit_spec.

### Process types (3)

- `std.thread.join_handle.JoinHandle` — opaque thread handle interpreted by the sequential shell model.
- `std.sync.mpsc.Receiver` — opaque process channel endpoint.
- `std.sync.mpsc.SyncSender` — opaque process channel endpoint.

### Erased hashing interfaces (9)

- `U32.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `U64.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `U128.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `Isize.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `Bool.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `Str.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `Slice.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `core.option.Option.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.
- `num_bigint.biguint.BigUint.Insts.CoreHashHash.hash` — erased primitive/str/length/hash_slice dispatch prevents a deterministic definition from this dictionary.

### Opaque formatting interfaces (13)

- `core.fmt.Formatter.debug_tuple_field2_finish` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `core.fmt.Formatter.debug_tuple_field3_finish` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `Str.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `Str.Insts.CoreFmtDisplay.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `Pair.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `TupleWVUT.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `Slice.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `core.option.Option.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `core.result.Result.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `alloc.fmt.format` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.
- `alloc.string.ToString.Blanket.to_string` — format arguments/formatter state are erased; the semantic-name and diagnostic reachability above applies.

### Big integer boundaries (2)

- `num_bigint.Model.padUnsignedDecimal` — formatter flags and user sink state/outcomes are opaque; decimal digits are concrete.
- `num_bigint.Model.debugParseError` — formatter builder and user sink state/outcomes are opaque; error variant text is concrete.

### Collection choices and universal guarantees (6)

- `Kernel.Model.mapCapacity` — allocation/growth policy is unspecified; the separate bound axiom is universal.
- `Kernel.Model.mapCapacity_bound` — every successful growth preserves capacity and covers the requested count.
- `Kernel.Model.mapOrder` — Rust hash-table traversal order is unspecified.
- `Kernel.Model.mapOrder_perm` — every map traversal yields each stored entry exactly once.
- `Kernel.Model.setOrder` — Rust hash-set traversal order is unspecified.
- `Kernel.Model.setOrder_perm` — every set traversal yields each stored member exactly once.

### Allocation/reference-count/key-schedule choices (3)

- `Kernel.Model.arcGetMut` — erased strong/weak counts select the borrow outcome; the subtype constrains every valid outcome and backward update.
- `Kernel.Model.vectorCapacity` — erased allocation state determines capacity; the subtype asserts the universal element-count lower bound.
- `LibraryModel.effectfulSort` — Rust leaves key-call scheduling unspecified outside the pure lawful SortWitness domain.

### Process contracts (4)

- `Kernel.Shell.lines_spec` — universal process input-line contract against the sequential reader model.
- `Kernel.Shell.read_lines_spec` — universal specialized reader-closure contract against the sequential model.
- `Kernel.Shell.finish_spec` — universal process completion/join contract against the sequential shell.
- `Kernel.Shell.submit_spec` — universal process submit/scheduling contract against the sequential shell.

Total: 61 explicit axioms in this inventory (57 external/model declarations and four existing Shell contracts).
