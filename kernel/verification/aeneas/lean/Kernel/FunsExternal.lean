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

/-- Specialized closure extraction boundary: the callback dictionary is omitted and its body is generated after the functions that call this operation. Defining the operation requires higher-order extraction or a shared fixpoint; no closure equation is assumed here.

    [core::bool::{bool}::then::<leap_kernel::nbe::V, leap_kernel::nbe::{leap_kernel::nbe::Engine<'a>}::spine_type::{closure}<_, _, _, _, _>>]:
    Source: '/rustc/library/core/src/bool.rs', lines 65:4-65:94
    Name pattern: [core::bool::{bool}::then]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then"]
axiom core.bool.Bool.thenVspine_typeclosure
  :
  Bool → nbe.Engine.spine_type.closure → Result ((Option nbe.V) ×
    nbe.Engine.spine_type.closure)

/-- Specialized closure extraction boundary: the callback dictionary is omitted and its body is generated after the functions that call this operation. Defining the operation requires higher-order extraction or a shared fixpoint; no closure equation is assumed here.

    [core::bool::{bool}::then::<u32, leap_kernel::inductive::recursor_rules_preserve_types::{closure}::{closure}<_, _, _>>]:
    Source: '/rustc/library/core/src/bool.rs', lines 65:4-65:94
    Name pattern: [core::bool::{bool}::then]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then"]
axiom core.bool.Bool.thenU32recursor_rules_preserve_typesclosureclosure
  :
  Bool → inductive.recursor_rules_preserve_types.closure.closure → Result
    ((Option Std.U32) ×
    inductive.recursor_rules_preserve_types.closure.closure)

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

/-- Specialized closure extraction boundary: the stateful callback dictionary and backward borrow are omitted from this interface, and their generated bodies depend on the calling recursive matcher.

    [core::iter::traits::iterator::Iterator::all::<_, _, leap_kernel::native::{leap_kernel::native::Match<'_0>}::expr::{closure}<_, _, _, _, _, _>, (&_ u32, &_ u32)>]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2840:4-2843:64
    Name pattern: [core::iter::traits::iterator::Iterator::all]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::all"]
axiom
  core.iter.traits.iterator.Iterator.all0T0exprclosurePairShared7U32Shared8U32.default
  {T0 : Type _} (IteratorT0PairShared7U32Shared8U32Inst :
  core.iter.traits.iterator.Iterator T0 (Std.U32 × Std.U32)) :
  T0 → native.Match.expr.closure → Result (Bool × T0 ×
    native.Match.expr.closure)

/-- Specialized closure extraction boundary: the stateful callback dictionary and backward borrow are omitted from this interface, and their generated bodies depend on the calling recursive matcher.

    [core::iter::traits::iterator::Iterator::all::<_, _, leap_kernel::native::{leap_kernel::native::Match<'_0>}::kind::{closure}<_, _, _, _, _, _>, (&_ leap_kernel::env::Rule, &_ leap_kernel::env::Rule)>]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2840:4-2843:64
    Name pattern: [core::iter::traits::iterator::Iterator::all]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::all"]
axiom
  core.iter.traits.iterator.Iterator.all0T0kindclosurePairShared7RuleShared8Rule.default
  {T0 : Type _} (IteratorT0PairShared7RuleShared8RuleInst :
  core.iter.traits.iterator.Iterator T0 (env.Rule × env.Rule)) :
  T0 → native.Match.kind.closure → Result (Bool × T0 ×
    native.Match.kind.closure)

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

/-- Rust Result collection uses a shared error slot while an arbitrary FromIterator consumes the fallible iterator. The imported rank-polymorphic collector returns no iterator state or error slot. Eagerly traversing the whole iterator is unsound for a collector that stops early. This implementation dictionary has no direct generated call outside its trait wrapper.

    [core::result::{impl core::iter::traits::collect::FromIterator<core::result::Result<T, E>> for core::result::Result<V, E>}::from_iter]:
    Source: '/rustc/library/core/src/result.rs', lines 2158:4-2158:79
    Name pattern: [core::result::{core::iter::traits::collect::FromIterator<core::result::Result<@V, @E>, core::result::Result<@T, @E>>}::from_iter]
    Visibility: public -/
@[rust_fun
  "core::result::{core::iter::traits::collect::FromIterator<core::result::Result<@V, @E>, core::result::Result<@T, @E>>}::from_iter"]
axiom
  core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter
  {T : Type _} {E : Type _} {V : Type _} {I : Type _} {Clause1_IntoIter :
  Type _} (itertraitscollectFromIteratorInst :
  core.iter.traits.collect.FromIterator V T)
  (itertraitscollectIntoIteratorIResultClause1_IntoIterInst :
  core.iter.traits.collect.IntoIterator I (core.result.Result T E)
  Clause1_IntoIter) :
  I → Result (core.result.Result V E)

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

/-- [leap_kernel::ingest::lines::<_, leap_kernel::parse::{leap_kernel::parse::Input}::read::{closure}<_, _, _, _>>]:
    Source: 'src/ingest.rs', lines 364:0-398:1
    Visibility: public -/
axiom ingest.linesT0readclosure
  {T0 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (allocioreadReadInst1 : alloc.io.read.Read T0) :
  T0 → parse.Input.read.closure T0 → Result ((core.result.Result Unit
    error_ast.Error) × (parse.Input.read.closure T0) ×
    (parse.Input.read.closure T0) × (parse.Input.read.closure T0))

/-- [leap_kernel::main]:
    Source: 'src/main.rs', lines 49:0-96:1 -/
axiom main : Result Unit

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::submit]:
    Source: 'src/parse.rs', lines 785:4-851:5 -/
axiom parse.Input.submit
  :
  parse.Input → Result ((core.result.Result Unit error_ast.Error) ×
    parse.Input)
