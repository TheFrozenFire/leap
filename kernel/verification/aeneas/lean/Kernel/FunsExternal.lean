-- External functions not provided by Aeneas. Library models are imported below; the functions left here are opaque.
module
public import Aeneas
public import Kernel.Types
public import Kernel.HashExternal
public import Kernel.Model.BigUint
public import Kernel.Model.Std
public import Kernel.Model.Collections
public import Kernel.Model.Library
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open Kernel

/-- Trusted I/O formatting in the reader thread; no call from the sequential semantic roots.

    [core::io::error::{impl core::fmt::Display for core::io::error::Error}::fmt]:
    Source: '/rustc/library/core/src/io/error.rs', lines 521:4-521:62
    Name pattern: [core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt"]
axiom core.io.error.Error.Insts.CoreFmtDisplay.fmt
  :
  core.io.error.Error → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- Rust layout is erased: distinct Rust types can have the same Lean representation (Arc T and T, for example) and different sizes. A general layout function cannot be defined from this Type argument alone. Calls occur in Store.size and diagnostic accounting; Store.size also controls cache clearing in the shell.

    [core::mem::size_of]:
    Source: '/rustc/library/core/src/mem/mod.rs', lines 375:0-375:34
    Name pattern: [core::mem::size_of]
    Visibility: public -/
@[rust_fun "core::mem::size_of"]
axiom core.mem.size_of (T : Type _) : Result Std.Usize

/-- [core::num::nonzero::{core::num::nonzero::NonZero<usize, core::num::niche_types::NonZeroUsizeInner>}::MIN]
    Source: '/rustc/library/core/src/num/nonzero.rs', lines 1612:8-1612:27; this code is generated from a macro invocation at: '/rustc/library/core/src/num/nonzero.rs', lines 2512:0-2522:1
    Name pattern: [core::num::nonzero::{core::num::nonzero::NonZero<usize, core::num::niche_types::NonZeroUsizeInner>}::MIN]
    Visibility: public -/
@[rust_const
  "core::num::nonzero::{core::num::nonzero::NonZero<usize, core::num::niche_types::NonZeroUsizeInner>}::MIN"]
def core.num.nonzero.NonZeroUsizeNonZeroUsizeInner.MIN
  :
  Result (core.num.nonzero.NonZero Std.Usize
    core.num.niche_types.NonZeroUsizeInner) :=
  ok ⟨⟨1#usize, by simp⟩⟩

/-- Trusted process I/O: diagnostic flags are reachable from native matching, Input.read and check_jobs; their values are unspecified.

    [std::env::var_os]:
    Source: '/rustc/library/std/src/env.rs', lines 264:0-264:58
    Name pattern: [std::env::var_os]
    Visibility: public -/
@[rust_fun "std::env::var_os"]
axiom std.env.var_os
  {K : Type _} (coreconvertAsRefKOsStrInst : core.convert.AsRef K
  std.ffi.os_str.OsStr) :
  K → Result (Option std.ffi.os_str.OsString)

/-- [std::io::stdio::_eprint]:
    Source: '/rustc/library/std/src/io/stdio.rs', lines 1326:0-1326:40
    Name pattern: [std::io::stdio::_eprint]
    Visibility: public -/
@[rust_fun "std::io::stdio::_eprint"]
axiom std.io.stdio._eprint : core.fmt.Arguments → Result Unit

/-- Trusted reader-thread I/O, hidden behind the ingest.lines shell contract.

    [std::sync::mpsc::{std::sync::mpsc::SyncSender<T>}::send]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 709:4-709:56
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send"]
axiom std.sync.mpsc.SyncSender.send
  {T : Type _} :
  std.sync.mpsc.SyncSender T → T → Result (core.result.Result Unit
    (std.sync.mpsc.SendError T))

/-- Trusted reader-thread I/O, hidden behind the ingest.lines shell contract.

    [std::sync::mpsc::{std::sync::mpsc::Receiver<T>}::try_recv]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 830:4-830:53
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv"]
axiom std.sync.mpsc.Receiver.try_recv
  {T : Type _} :
  std.sync.mpsc.Receiver T → Result (core.result.Result T
    std.sync.mpsc.TryRecvError)

/-- [alloc::io::read::Read::read]:
    Source: '/rustc/library/alloc/src/io/read.rs', lines 167:4-167:55
    Name pattern: [alloc::io::read::Read::read]
    Visibility: public -/
@[trait_default, rust_fun "alloc::io::read::Read::read"]
axiom alloc.io.read.Read.read.default
  {Self : Type _} (ReadInst : alloc.io.read.Read Self) :
  Self → Slice Std.U8 → Result ((core.result.Result Std.Usize
    core.io.error.Error) × Self × (Slice Std.U8))

/-- Trusted allocator ABI (mimalloc 0.1.52); no translated semantic function calls the allocator wrappers. Allocation is abstracted by the Aeneas container models.

    [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 50:4-50:53
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- Trusted allocator ABI (mimalloc 0.1.52); no translated semantic function calls the allocator wrappers. Allocation is abstracted by the Aeneas container models.

    [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc_zeroed]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 55:4-55:60
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc_zeroed
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- Trusted allocator ABI (mimalloc 0.1.52); no translated semantic function calls the allocator wrappers. Allocation is abstracted by the Aeneas container models.

    [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::dealloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 60:4-60:59
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.dealloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Result Unit

/-- Trusted allocator ABI (mimalloc 0.1.52); no translated semantic function calls the allocator wrappers. Allocation is abstracted by the Aeneas container models.

    [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::realloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 65:4-65:86
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.realloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Std.Usize →
    Result (MutRawPtr Std.U8)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::chain]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::chain] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::chain"]
noncomputable def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.chain
  {A : Type _} {Clause0_Item : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (ArrayInst : smallvec.Array A Clause0_Item)
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  smallvec.IntoIter A Clause0_Item → U → Result (core.iter.adapters.chain.Chain
    (smallvec.IntoIter A Clause0_Item) Clause0_IntoIter) :=
  fun it other => core.iter.traits.iterator.Iterator.chain.default
    { next := smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next ArrayInst } coreitertraitscollectIntoIteratorInst it other

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::filter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::filter] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::filter"]
noncomputable def smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.filter
  {A : Type _} {Clause0_Item : Type _} {P : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → P → Result
    (core.iter.adapters.filter.Filter (smallvec.IntoIter A Clause0_Item) P) :=
  fun it p => core.iter.traits.iterator.Iterator.filter.default
    { next := smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next ArrayInst } coreopsfunctionFnMutPTupleSharedClause0_ItemBoolInst it p

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::finish]:
    Source: 'src/parse.rs', lines 766:4-780:5 -/
axiom parse.Input.finish
  :
  parse.Input → Result ((core.result.Result Unit error_ast.Error) ×
    parse.Input)

/-- [leap_kernel::ingest::lines]:
    Source: 'src/ingest.rs', lines 364:0-398:1
    Visibility: public -/
axiom ingest.lines
  {T0 : Type _} {T1 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (coreopsfunctionFnMutT1PairU64SharedSliceU8ResultUsizeErrorInst :
  core.ops.function.FnMut T1 (Std.U64 × (Slice Std.U8)) (core.result.Result
  Std.Usize error_ast.Error)) :
  T0 → T1 → Result (core.result.Result Unit error_ast.Error)

/-- [leap_kernel::ingest::lines::<_, leap_kernel::parse::{leap_kernel::parse::Input}::read_inner::{closure}<_, _, _, _>>]:
    Source: 'src/ingest.rs', lines 363:0-397:1
    Visibility: public -/
axiom ingest.linesT0read_innerclosure
  {T0 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (allocioreadReadInst1 : alloc.io.read.Read T0) :
  T0 → parse.Input.read_inner.closure T0 → Result ((core.result.Result Unit
    error_ast.Error) × (parse.Input.read_inner.closure T0) ×
    (parse.Input.read_inner.closure T0) × (parse.Input.read_inner.closure T0))

/-- [leap_kernel::ingest::lines::<_, leap_kernel::parse::trusted::{leap_kernel::parse::Input}::read_trusted_inner::{closure}<_, _, _>>]:
    Source: 'src/ingest.rs', lines 363:0-397:1
    Visibility: public -/
axiom ingest.linesT0read_trusted_innerclosure
  {T0 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (allocioreadReadInst1 : alloc.io.read.Read T0) :
  T0 → parse.trusted.Input.read_trusted_inner.closure T0 → Result
    ((core.result.Result Unit error_ast.Error) ×
    (parse.trusted.Input.read_trusted_inner.closure T0) ×
    (parse.trusted.Input.read_trusted_inner.closure T0))

/-- [leap_kernel::main]:
    Source: 'src/main.rs', lines 49:0-96:1 -/
axiom main : Result Unit

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::submit]:
    Source: 'src/parse.rs', lines 785:4-851:5 -/
axiom parse.Input.submit
  :
  parse.Input → Result ((core.result.Result Unit error_ast.Error) ×
    parse.Input)

/-- Packed-page lookup returns the fixed sequence's indexed value. Its result
does not depend on which pages have been initialized. Out-of-range lookup
panics. The Rust image/decoder/cache implementation must refine this model. -/
@[rust_fun "leap_kernel::storage::packed::{leap_kernel::storage::packed::Pages<@T>}::get"]
def Kernel.storage.packed.Pages.get {T : Type _}
    (pages : Kernel.storage.packed.Pages T) (i : Std.Usize) : Result T :=
  match (show List T from pages)[i.val]? with
  | some value => ok value
  | none => fail .panic

@[rust_fun "leap_kernel::storage::packed::{leap_kernel::storage::packed::MappedArtifactRows}::name"]
def Kernel.storage.packed.MappedArtifactRows.name
    (rows : Kernel.storage.packed.MappedArtifactRows) (i : Std.Usize) :
    Result (Option Std.U32) :=
  ok (rows.names[i.val]?.getD none)

@[rust_fun "leap_kernel::storage::packed::{leap_kernel::storage::packed::MappedArtifactRows}::level"]
def Kernel.storage.packed.MappedArtifactRows.level
    (rows : Kernel.storage.packed.MappedArtifactRows) (i : Std.Usize) :
    Result (Option (Std.U32 × Bool)) :=
  ok (rows.levels[i.val]?.getD none)

@[rust_fun "leap_kernel::storage::packed::{leap_kernel::storage::packed::MappedArtifactRows}::term"]
def Kernel.storage.packed.MappedArtifactRows.term
    (rows : Kernel.storage.packed.MappedArtifactRows) (i : Std.Usize) :
    Result (Option Std.U32) :=
  ok (rows.terms[i.val]?.getD none)

@[rust_fun "leap_kernel::storage::packed::{leap_kernel::storage::packed::MappedArtifactRows}::declaration"]
def Kernel.storage.packed.MappedArtifactRows.declaration
    (rows : Kernel.storage.packed.MappedArtifactRows) (i : Std.Usize) :
    Result (Option Std.U32) :=
  ok (rows.declarations[i.val]?.map Prod.fst)

@[rust_fun "leap_kernel::storage::packed::{leap_kernel::storage::packed::MappedArtifactRows}::address"]
def Kernel.storage.packed.MappedArtifactRows.address
    (rows : Kernel.storage.packed.MappedArtifactRows) (i : Std.Usize) :
    Result (Option (Array Std.U8 32#usize × Std.U32)) :=
  ok (rows.declarations[i.val]?.map Prod.snd)

/-- Whole-map enumeration belongs to trusted snapshot production. It returns
all visible entries, with local values shadowing base values and removed keys
absent. No declaration-checking function calls this operation. -/
@[rust_fun "leap_kernel::storage::producer::{leap_kernel::storage::Map<@K, @V>}::iter"]
axiom Kernel.storage.producer.Map.iter
    {K : Type _} {V : Type _} (hashInst : core.hash.Hash K)
    (eqInst : core.cmp.Eq K) (stableHashInst : storage.StableHash K) :
    storage.Map K V → Result (alloc.vec.into_iter.IntoIter (K × V))
