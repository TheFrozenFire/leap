-- [leap_kernel]: the external functions the translation leaves opaque, as
-- axioms. Aeneas generates them in FunsExternal_Template.lean.
module
public import Aeneas
public import Kernel.Types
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

/-- [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]:
    Source: '/rustc/library/core/src/alloc/layout.rs', lines 156:4-156:96
    Name pattern: [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]
    Visibility: public -/
@[rust_fun
  "core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked"]
axiom core.alloc.layout.Layout.from_size_alignment_unchecked
  : Std.Usize → core.mem.alignment.Alignment → Result core.alloc.layout.Layout

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for &'_0 [T]}::ne]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 90:4-90:40
    Name pattern: [core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::ne]
    Visibility: public -/
@[rust_fun
  "core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::ne"]
axiom Shared0Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool

/-- [core::iter::traits::iterator::Iterator::sum]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 3689:4-3692:35
    Name pattern: [core::iter::traits::iterator::Iterator::sum]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::sum"]
axiom core.iter.traits.iterator.Iterator.sum.default
  {Self : Type _} {S : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item) (accumSumInst :
  core.iter.traits.accum.Sum S Clause0_Item) :
  Self → Result S

/-- [core::iter::traits::iterator::Iterator::position]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 3146:4-3149:37
    Name pattern: [core::iter::traits::iterator::Iterator::position]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::position"]
axiom core.iter.traits.iterator.Iterator.position.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) :
  Self → P → Result ((Option Std.Usize) × Self)

/-- [core::iter::traits::iterator::Iterator::find]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2971:4-2974:38
    Name pattern: [core::iter::traits::iterator::Iterator::find]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::find"]
axiom core.iter.traits.iterator.Iterator.find.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut
  P Clause0_Item Bool) :
  Self → P → Result ((Option Clause0_Item) × Self)

/-- [core::iter::traits::iterator::Iterator::any]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2897:4-2900:37
    Name pattern: [core::iter::traits::iterator::Iterator::any]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::any"]
axiom core.iter.traits.iterator.Iterator.any.default
  {Self : Type _} {F : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  Self → F → Result (Bool × Self)

/-- [core::iter::traits::iterator::Iterator::all]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2840:4-2843:64
    Name pattern: [core::iter::traits::iterator::Iterator::all]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::all"]
axiom core.iter.traits.iterator.Iterator.all.default
  {Self : Type _} {F : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  Self → F → Result (Bool × Self)

/-- [core::iter::traits::iterator::Iterator::filter]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 966:4-969:38
    Name pattern: [core::iter::traits::iterator::Iterator::filter]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::filter"]
axiom core.iter.traits.iterator.Iterator.filter.default
  {Self : Type _} {P : Type _} {Clause0_Item : Type _} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) :
  Self → P → Result (core.iter.adapters.filter.Filter Self P)

/-- [core::iter::traits::iterator::Iterator::map]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 845:4-848:34
    Name pattern: [core::iter::traits::iterator::Iterator::map]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::map"]
axiom core.iter.traits.iterator.Iterator.map.default
  {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B) :
  Self → F → Result (core.iter.adapters.map.Map Self F)

/-- [core::iter::traits::iterator::Iterator::chain]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 524:4-527:51
    Name pattern: [core::iter::traits::iterator::Iterator::chain]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::chain"]
axiom core.iter.traits.iterator.Iterator.chain.default
  {Self : Type _} {U : Type _} {Clause0_Item : Type _} {Clause1_IntoIter :
  Type _} (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (collectIntoIteratorInst : core.iter.traits.collect.IntoIterator U
  Clause0_Item Clause1_IntoIter) :
  Self → U → Result (core.iter.adapters.chain.Chain Self Clause1_IntoIter)

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::next]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 245:4-245:44
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next]
    Visibility: public -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {N : Std.Usize} :
  core.array.iter.IntoIter T N → Result ((Option T) × (core.array.iter.IntoIter
    T N))

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::chain]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::chain] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::chain"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.chain
  {T : Type _} {U : Type _} {Clause0_IntoIter : Type _} {N : Std.Usize}
  (itertraitscollectIntoIteratorInst : core.iter.traits.collect.IntoIterator U
  T Clause0_IntoIter) :
  core.array.iter.IntoIter T N → U → Result (core.iter.adapters.chain.Chain
    (core.array.iter.IntoIter T N) Clause0_IntoIter)

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::map]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::map] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::map"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.map
  {T : Type _} {B : Type _} {F : Type _} {N : Std.Usize}
  (opsfunctionFnMutFTupleTBInst : core.ops.function.FnMut F T B) :
  core.array.iter.IntoIter T N → F → Result (core.iter.adapters.map.Map
    (core.array.iter.IntoIter T N) F)

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::filter]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::filter] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::filter"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.filter
  {T : Type _} {P : Type _} {N : Std.Usize}
  (opsfunctionFnMutPTupleSharedTBoolInst : core.ops.function.FnMut P T Bool) :
  core.array.iter.IntoIter T N → P → Result (core.iter.adapters.filter.Filter
    (core.array.iter.IntoIter T N) P)

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::all]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::all] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::all"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
  {T : Type _} {F : Type _} {N : Std.Usize} (opsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.array.iter.IntoIter T N → F → Result (Bool × (core.array.iter.IntoIter T
    N))

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::any]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::any] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::any"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.any
  {T : Type _} {F : Type _} {N : Std.Usize} (opsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.array.iter.IntoIter T N → F → Result (Bool × (core.array.iter.IntoIter T
    N))

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::find]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::find] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::find"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.find
  {T : Type _} {P : Type _} {N : Std.Usize}
  (opsfunctionFnMutPTupleShared0TBoolInst : core.ops.function.FnMut P T Bool) :
  core.array.iter.IntoIter T N → P → Result ((Option T) ×
    (core.array.iter.IntoIter T N))

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::position]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::position] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::position"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.position
  {T : Type _} {P : Type _} {N : Std.Usize} (opsfunctionFnMutPTupleTBoolInst :
  core.ops.function.FnMut P T Bool) :
  core.array.iter.IntoIter T N → P → Result ((Option Std.Usize) ×
    (core.array.iter.IntoIter T N))

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::sum]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 241:0-241:51
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::sum] -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::sum"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.sum
  {T : Type _} {S : Type _} {N : Std.Usize} (itertraitsaccumSumInst :
  core.iter.traits.accum.Sum S T) :
  core.array.iter.IntoIter T N → Result S

/-- [core::array::iter::{impl core::iter::traits::collect::IntoIterator<T, core::array::iter::IntoIter<T, N>> for [T; N]}::into_iter]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 59:4-59:40
    Name pattern: [core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
axiom Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {N : Std.Usize} :
  Array T N → Result (core.array.iter.IntoIter T N)

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::all]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 304:12-307:45; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all"]
axiom core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × (core.slice.iter.Iter T))

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::find]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 338:12-341:46; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::find]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::find"]
axiom core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
  {T : Type _} {P : Type _} (opsfunctionFnMutPTupleSharedASharedATBoolInst :
  core.ops.function.FnMut P T Bool) :
  core.slice.iter.Iter T → P → Result ((Option T) × (core.slice.iter.Iter T))

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 321:12-324:45; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
axiom core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
  {T : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBoolInst :
  core.ops.function.FnMut F T Bool) :
  core.slice.iter.Iter T → F → Result (Bool × (core.slice.iter.Iter T))

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::position]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 372:12-374:45; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::position]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::position"]
axiom
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
  {T : Type _} {P : Type _} (opsfunctionFnMutPTupleSharedATBoolInst :
  core.ops.function.FnMut P T Bool) :
  core.slice.iter.Iter T → P → Result ((Option Std.Usize) ×
    (core.slice.iter.Iter T))

/-- [core::array::{[T; N]}::map]:
    Source: '/rustc/library/core/src/array/mod.rs', lines 609:4-613:28
    Name pattern: [core::array::{[@T; @N]}::map]
    Visibility: public -/
@[rust_fun "core::array::{[@T; @N]}::map"]
axiom core.array.Array.map
  {T : Type _} {F : Type _} {U : Type _} {N : Std.Usize}
  (opsfunctionFnMutFTupleTUInst : core.ops.function.FnMut F T U) :
  Array T N → F → Result (Array U N)
axiom_closure_mono core.array.Array.map


/-- [core::bool::{bool}::then_some]:
    Source: '/rustc/library/core/src/bool.rs', lines 36:4-36:72
    Name pattern: [core::bool::{bool}::then_some]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then_some"]
axiom core.bool.Bool.then_some {T : Type _} : Bool → T → Result (Option T)

/-- [core::bool::{bool}::then::<(), leap_kernel::ingest::{leap_kernel::ingest::Exact<'a>}::literal::{closure}<_, _, _, _>>]:
    Source: '/rustc/library/core/src/bool.rs', lines 65:4-65:94
    Name pattern: [core::bool::{bool}::then]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then"]
axiom core.bool.Bool.thenTupleliteralclosure
  :
  Bool → ingest.Exact.literal.closure → Result ((Option Unit) ×
    ingest.Exact.literal.closure)

/-- [core::bool::{bool}::then::<leap_kernel::nbe::V, leap_kernel::nbe::{leap_kernel::nbe::Engine<'a>}::spine_type::{closure}<_, _, _, _, _>>]:
    Source: '/rustc/library/core/src/bool.rs', lines 65:4-65:94
    Name pattern: [core::bool::{bool}::then]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then"]
axiom core.bool.Bool.thenVspine_typeclosure
  :
  Bool → nbe.Engine.spine_type.closure → Result ((Option nbe.V) ×
    nbe.Engine.spine_type.closure × (nbe.Engine.spine_type.closure →
    nbe.Engine.spine_type.closure))

/-- [core::bool::{bool}::then::<u32, leap_kernel::inductive::check_recursor_rules::{closure}::{closure}<_, _, _>>]:
    Source: '/rustc/library/core/src/bool.rs', lines 65:4-65:94
    Name pattern: [core::bool::{bool}::then]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then"]
axiom core.bool.Bool.thenU32check_recursor_rulesclosureclosure
  :
  Bool → inductive.check_recursor_rules.closure.closure → Result ((Option
    Std.U32) × inductive.check_recursor_rules.closure.closure ×
    (inductive.check_recursor_rules.closure.closure →
    inductive.check_recursor_rules.closure.closure))

/-- [core::borrow::{impl core::borrow::Borrow<T> for T}::borrow]:
    Source: '/rustc/library/core/src/borrow.rs', lines 214:4-214:26
    Name pattern: [core::borrow::{core::borrow::Borrow<@T, @T>}::borrow]
    Visibility: public -/
@[rust_fun "core::borrow::{core::borrow::Borrow<@T, @T>}::borrow"]
axiom core.borrow.Borrow.Blanket.borrow {T : Type _} : T → Result T

/-- [core::char::convert::{impl core::convert::From<u8> for char}::from]:
    Source: '/rustc/library/core/src/char/convert.rs', lines 229:4-229:26
    Name pattern: [core::char::convert::{core::convert::From<char, u8>}::from]
    Visibility: public -/
@[rust_fun "core::char::convert::{core::convert::From<char, u8>}::from"]
axiom Char.Insts.CoreConvertFromU8.from : Std.U8 → Result Char

/-- [core::char::methods::{char}::from_u32]:
    Source: '/rustc/library/core/src/char/methods.rs', lines 202:4-202:49
    Name pattern: [core::char::methods::{char}::from_u32]
    Visibility: public -/
@[rust_fun "core::char::methods::{char}::from_u32"]
axiom core.char.methods.Char.from_u32 : Std.U32 → Result (Option Char)

/-- [core::cmp::impls::{impl core::cmp::PartialEq<bool> for bool}::ne]:
    Source: '/rustc/library/core/src/cmp.rs', lines 2188:16-2188:50; this code is generated from a macro invocation at: '/rustc/library/core/src/cmp.rs', lines 2193:4-2195:5
    Name pattern: [core::cmp::impls::{core::cmp::PartialEq<bool, bool>}::ne]
    Visibility: public -/
@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<bool, bool>}::ne"]
axiom Bool.Insts.CoreCmpPartialEqBool.ne : Bool → Bool → Result Bool

/-- [core::convert::{impl core::convert::AsRef<U> for &'_0 T}::as_ref]:
    Source: '/rustc/library/core/src/convert/mod.rs', lines 719:4-719:26
    Name pattern: [core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref]
    Visibility: public -/
@[rust_fun "core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref"]
axiom Shared0T.Insts.CoreConvertAsRef.as_ref
  {T : Type _} {U : Type _} (AsRefInst : core.convert.AsRef T U) : T → Result U

/-- [core::convert::num::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for u32}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 383:12-383:64; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 479:0-479:49
    Name pattern: [core::convert::num::{core::convert::TryFrom<u32, u64, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u32, u64, core::num::error::TryFromIntError>}::try_from"]
axiom U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  :
  Std.U64 → Result (core.result.Result Std.U32 core.num.error.TryFromIntError)

/-- [core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for usize}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 341:12-341:68; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 571:4-571:52
    Name pattern: [core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
axiom Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  :
  Std.U64 → Result (core.result.Result Std.Usize
    core.num.error.TryFromIntError)

/-- [core::default::{impl core::default::Default for ()}::default]:
    Source: '/rustc/library/core/src/default.rs', lines 157:12-157:30; this code is generated from a macro invocation at: '/rustc/library/core/src/default.rs', lines 164:0-164:61
    Name pattern: [core::default::{core::default::Default<()>}::default]
    Visibility: public -/
@[rust_fun "core::default::{core::default::Default<()>}::default"]
axiom Tuple.Insts.CoreDefaultDefault.default : Result Unit

/-- [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2627:4-2632:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish"]
axiom core.fmt.Formatter.debug_tuple_field2_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2644:4-2650:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish"]
axiom core.fmt.Formatter.debug_tuple_field3_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Dyn (fun _dyn => core.fmt.Debug _dyn) →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Display for &'_0 T}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2872:12-2872:58; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 2882:0-2882:83
    Name pattern: [core::fmt::{core::fmt::Display<&'0 @T>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Display<&'0 @T>}::fmt"]
axiom Shared0T.Insts.CoreFmtDisplay.fmt
  {T : Type _} (DisplayInst : core.fmt.Display T) :
  T → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2917:4-2917:50
    Name pattern: [core::fmt::{core::fmt::Debug<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
axiom Str.Insts.CoreFmtDebug.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Display for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2965:4-2965:50
    Name pattern: [core::fmt::{core::fmt::Display<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Display<str>}::fmt"]
axiom Str.Insts.CoreFmtDisplay.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for (U, T)}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3094:16-3094:62; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 3123:0-3123:46
    Name pattern: [core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt"]
axiom Pair.Insts.CoreFmtDebug.fmt
  {U : Type _} {T : Type _} (DebugInst : core.fmt.Debug U) (DebugInst1 :
  core.fmt.Debug T) :
  (U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for (W, V, U, T)}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3094:16-3094:62; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 3123:0-3123:46
    Name pattern: [core::fmt::{core::fmt::Debug<(@W, @V, @U, @T)>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@W, @V, @U, @T)>}::fmt"]
axiom TupleWVUT.Insts.CoreFmtDebug.fmt
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (DebugInst :
  core.fmt.Debug W) (DebugInst1 : core.fmt.Debug V) (DebugInst2 :
  core.fmt.Debug U) (DebugInst3 : core.fmt.Debug T) :
  (W × V × U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::fmt::{impl core::fmt::Debug for [T]}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3127:4-3127:50
    Name pattern: [core::fmt::{core::fmt::Debug<[@T]>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<[@T]>}::fmt"]
axiom Slice.Insts.CoreFmtDebug.fmt
  {T : Type _} (DebugInst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::hash::impls::{impl core::hash::Hash for u32}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<u32>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u32>}::hash"]
axiom U32.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U32 → H → Result H

/-- [core::hash::impls::{impl core::hash::Hash for u64}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<u64>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u64>}::hash"]
axiom U64.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U64 → H → Result H

/-- [core::hash::impls::{impl core::hash::Hash for u128}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<u128>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u128>}::hash"]
axiom U128.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U128 → H → Result H

/-- [core::hash::impls::{impl core::hash::Hash for isize}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<isize>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<isize>}::hash"]
axiom Isize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.Isize → H → Result H

/-- [core::hash::impls::{impl core::hash::Hash for bool}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 849:8-849:48
    Name pattern: [core::hash::impls::{core::hash::Hash<bool>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<bool>}::hash"]
axiom Bool.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Bool → H → Result H

/-- [core::hash::impls::{impl core::hash::Hash for str}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 865:8-865:48
    Name pattern: [core::hash::impls::{core::hash::Hash<str>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<str>}::hash"]
axiom Str.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Str → H → Result H

/-- [core::hash::impls::{impl core::hash::Hash for (T, B)}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 894:20-894:60; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 919:4-919:28
    Name pattern: [core::hash::impls::{core::hash::Hash<(@T, @B)>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B)>}::hash"]
axiom Pair.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {S : Type _} (HashInst : core.hash.Hash T)
  (HashInst1 : core.hash.Hash B) (HasherInst : core.hash.Hasher S) :
  (T × B) → S → Result S

/-- [core::hash::impls::{impl core::hash::Hash for (T, B, C)}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 894:20-894:60; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 920:4-920:30
    Name pattern: [core::hash::impls::{core::hash::Hash<(@T, @B, @C)>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B, @C)>}::hash"]
axiom TupleTBC.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {C : Type _} {S : Type _} (HashInst :
  core.hash.Hash T) (HashInst1 : core.hash.Hash B) (HashInst2 : core.hash.Hash
  C) (HasherInst : core.hash.Hasher S) :
  (T × B × C) → S → Result S

/-- [core::hash::impls::{impl core::hash::Hash for (T, B, C, D)}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 894:20-894:60; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 921:4-921:32
    Name pattern: [core::hash::impls::{core::hash::Hash<(@T, @B, @C, @D)>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B, @C, @D)>}::hash"]
axiom TupleTBCD.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {C : Type _} {D : Type _} {S : Type _} (HashInst :
  core.hash.Hash T) (HashInst1 : core.hash.Hash B) (HashInst2 : core.hash.Hash
  C) (HashInst3 : core.hash.Hash D) (HasherInst : core.hash.Hasher S) :
  (T × B × C × D) → S → Result S

/-- [core::hash::impls::{impl core::hash::Hash for [T]}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 934:8-934:48
    Name pattern: [core::hash::impls::{core::hash::Hash<[@T]>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<[@T]>}::hash"]
axiom Slice.Insts.CoreHashHash.hash
  {T : Type _} {H : Type _} (HashInst : core.hash.Hash T) (HasherInst :
  core.hash.Hasher H) :
  Slice T → H → Result H

/-- [core::hint::must_use]:
    Source: '/rustc/library/core/src/hint.rs', lines 613:0-613:39
    Name pattern: [core::hint::must_use]
    Visibility: public -/
@[rust_fun "core::hint::must_use"]
axiom core.hint.must_use {T : Type _} : T → Result T

/-- [core::io::error::{impl core::fmt::Display for core::io::error::Error}::fmt]:
    Source: '/rustc/library/core/src/io/error.rs', lines 521:4-521:62
    Name pattern: [core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::io::error::{core::fmt::Display<core::io::error::Error>}::fmt"]
axiom core.io.error.Error.Insts.CoreFmtDisplay.fmt
  :
  core.io.error.Error → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 165:4-167:38
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::find]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::find"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.find
  {A : Type _} {B : Type _} {P : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut
  P Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → P → Result ((Option Clause0_Item) ×
    (core.iter.adapters.chain.Chain A B))

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::next]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 81:4-81:41
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::next]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::next"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
  {A : Type _} {B : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause0_Item) :
  core.iter.adapters.chain.Chain A B → Result ((Option Clause0_Item) ×
    (core.iter.adapters.chain.Chain A B))

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::chain] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::chain"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.chain
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {U : Type _}
  {Clause0_IntoIter : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause0_Item) (traitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  core.iter.adapters.chain.Chain A B → U → Result
    (core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain A B)
    Clause0_IntoIter)

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::map] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::map"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.map
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {B1 : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B1) :
  core.iter.adapters.chain.Chain A B → F → Result (core.iter.adapters.map.Map
    (core.iter.adapters.chain.Chain A B) F)

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::filter] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::filter"]
axiom
  core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.filter
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → P → Result
    (core.iter.adapters.filter.Filter (core.iter.adapters.chain.Chain A B) P)

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::all] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::all"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.all
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → F → Result (Bool ×
    (core.iter.adapters.chain.Chain A B))

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::any] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::any"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.any
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → F → Result (Bool ×
    (core.iter.adapters.chain.Chain A B))

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::position] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::position"]
axiom
  core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.position
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) :
  core.iter.adapters.chain.Chain A B → P → Result ((Option Std.Usize) ×
    (core.iter.adapters.chain.Chain A B))

/-- [core::iter::adapters::chain::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::chain::Chain<A, B>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 73:0-76:32
    Name pattern: [core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::sum] -/
@[rust_fun
  "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::sum"]
axiom core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.sum
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {S : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause0_Item) (traitsaccumSumInst :
  core.iter.traits.accum.Sum S Clause0_Item) :
  core.iter.adapters.chain.Chain A B → Result S

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::next]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 97:4-97:41
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::next]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::next"]
axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
  {I : Type _} {P : Type _} {Clause0_Item : Type _} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst : core.ops.function.FnMut
  P Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → Result ((Option Clause0_Item) ×
    (core.iter.adapters.filter.Filter I P))

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::chain] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::chain"]
axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.chain
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {U : Type _}
  {Clause0_IntoIter : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) (traitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  core.iter.adapters.filter.Filter I P → U → Result
    (core.iter.adapters.chain.Chain (core.iter.adapters.filter.Filter I P)
    Clause0_IntoIter)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::map] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::map"]
axiom core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.map
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {B : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B) :
  core.iter.adapters.filter.Filter I P → F → Result (core.iter.adapters.map.Map
    (core.iter.adapters.filter.Filter I P) F)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::filter] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::filter"]
axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.filter
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst1 : core.ops.function.FnMut
  P1 Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result
    (core.iter.adapters.filter.Filter (core.iter.adapters.filter.Filter I P)
    P1)

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::all] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::all"]
axiom core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.all
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → F → Result (Bool ×
    (core.iter.adapters.filter.Filter I P))

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::any] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::any"]
axiom core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.any
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {F : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutFTupleClause0_ItemBoolInst : core.ops.function.FnMut F
  Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → F → Result (Bool ×
    (core.iter.adapters.filter.Filter I P))

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::find] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::find"]
axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.find
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst1 : core.ops.function.FnMut
  P1 Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result ((Option Clause0_Item) ×
    (core.iter.adapters.filter.Filter I P))

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::position] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::position"]
axiom
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.position
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {P1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool)
  (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P1
  Clause0_Item Bool) :
  core.iter.adapters.filter.Filter I P → P1 → Result ((Option Std.Usize) ×
    (core.iter.adapters.filter.Filter I P))

/-- [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 90:0-92:31
    Name pattern: [core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::sum] -/
@[rust_fun
  "core::iter::adapters::filter::{core::iter::traits::iterator::Iterator<core::iter::adapters::filter::Filter<@I, @P>, @Clause0_Item>}::sum"]
axiom core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.sum
  {I : Type _} {P : Type _} {Clause0_Item : Type _} {S : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) (traitsaccumSumInst :
  core.iter.traits.accum.Sum S Clause0_Item) :
  core.iter.adapters.filter.Filter I P → Result S

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::next]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 106:4-106:35
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next]
    Visibility: public -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) :
  core.iter.adapters.map.Map I F → Result ((Option B) ×
    (core.iter.adapters.map.Map I F))

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::chain] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::chain"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.chain
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {U : Type _}
  {Clause0_IntoIter : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B) (traitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U B Clause0_IntoIter) :
  core.iter.adapters.map.Map I F → U → Result (core.iter.adapters.chain.Chain
    (core.iter.adapters.map.Map I F) Clause0_IntoIter)

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::map] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::map"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.map
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {B1 : Type _}
  {F1 : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B) (opsfunctionFnMutFTupleBBInst : core.ops.function.FnMut F1 B
  B1) :
  core.iter.adapters.map.Map I F → F1 → Result (core.iter.adapters.map.Map
    (core.iter.adapters.map.Map I F) F1)

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::filter] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::filter"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.filter
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B)
  (opsfunctionFnMutPTupleSharedBBoolInst : core.ops.function.FnMut P B Bool) :
  core.iter.adapters.map.Map I F → P → Result (core.iter.adapters.filter.Filter
    (core.iter.adapters.map.Map I F) P)

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::all] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::all"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.all
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {F1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutFTupleBBoolInst :
  core.ops.function.FnMut F1 B Bool) :
  core.iter.adapters.map.Map I F → F1 → Result (Bool ×
    (core.iter.adapters.map.Map I F))

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::any] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::any"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.any
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {F1 : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutFTupleBBoolInst :
  core.ops.function.FnMut F1 B Bool) :
  core.iter.adapters.map.Map I F → F1 → Result (Bool ×
    (core.iter.adapters.map.Map I F))

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::find] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::find"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.find
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B)
  (opsfunctionFnMutPTupleShared0BBoolInst : core.ops.function.FnMut P B Bool) :
  core.iter.adapters.map.Map I F → P → Result ((Option B) ×
    (core.iter.adapters.map.Map I F))

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::position] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::position"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.position
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {P : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (opsfunctionFnMutPTupleBBoolInst :
  core.ops.function.FnMut P B Bool) :
  core.iter.adapters.map.Map I F → P → Result ((Option Std.Usize) ×
    (core.iter.adapters.map.Map I F))

/-- [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/map.rs', lines 99:0-101:27
    Name pattern: [core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::sum] -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::sum"]
axiom core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.sum
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _} {S : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) (traitsaccumSumInst :
  core.iter.traits.accum.Sum S B) :
  core.iter.adapters.map.Map I F → Result S

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::chain]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::chain] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::chain"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.chain
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {U
  : Type _} {Clause0_IntoIter : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause1_Item) (traitscollectIntoIteratorUPairClause0_IntoIterInst :
  core.iter.traits.collect.IntoIterator U (Clause0_Item × Clause1_Item)
  Clause0_IntoIter) :
  core.iter.adapters.zip.Zip A B → U → Result (core.iter.adapters.chain.Chain
    (core.iter.adapters.zip.Zip A B) Clause0_IntoIter)

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::map]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::map] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::map"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.map
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {B1
  : Type _} {F : Type _} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator A Clause0_Item)
  (traitsiteratorIteratorInst1 : core.iter.traits.iterator.Iterator B
  Clause1_Item) (opsfunctionFnMutFTuplePairBInst : core.ops.function.FnMut F
  (Clause0_Item × Clause1_Item) B1) :
  core.iter.adapters.zip.Zip A B → F → Result (core.iter.adapters.map.Map
    (core.iter.adapters.zip.Zip A B) F)

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::filter]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::filter] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::filter"]
axiom
  core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.filter
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {P
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutPTupleSharedPairBoolInst : core.ops.function.FnMut P
  (Clause0_Item × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → P → Result (core.iter.adapters.filter.Filter
    (core.iter.adapters.zip.Zip A B) P)

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::all]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::all] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::all"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.all
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {F
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutFTuplePairBoolInst : core.ops.function.FnMut F (Clause0_Item
  × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → F → Result (Bool ×
    (core.iter.adapters.zip.Zip A B))

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::any]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::any] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::any"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.any
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {F
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutFTuplePairBoolInst : core.ops.function.FnMut F (Clause0_Item
  × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → F → Result (Bool ×
    (core.iter.adapters.zip.Zip A B))

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::find]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::find] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::find"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.find
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {P
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutPTupleShared0PairBoolInst : core.ops.function.FnMut P
  (Clause0_Item × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → P → Result ((Option (Clause0_Item ×
    Clause1_Item)) × (core.iter.adapters.zip.Zip A B))

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::position]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::position] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::position"]
axiom
  core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.position
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {P
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item)
  (opsfunctionFnMutPTuplePairBoolInst : core.ops.function.FnMut P (Clause0_Item
  × Clause1_Item) Bool) :
  core.iter.adapters.zip.Zip A B → P → Result ((Option Std.Usize) ×
    (core.iter.adapters.zip.Zip A B))

/-- [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::sum]:
    Source: '/rustc/library/core/src/iter/adapters/zip.rs', lines 74:0-77:16
    Name pattern: [core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::sum] -/
@[rust_fun
  "core::iter::adapters::zip::{core::iter::traits::iterator::Iterator<core::iter::adapters::zip::Zip<@A, @B>, (@Clause0_Item, @Clause1_Item)>}::sum"]
axiom core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.sum
  {A : Type _} {B : Type _} {Clause0_Item : Type _} {Clause1_Item : Type _} {S
  : Type _} (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item) (traitsaccumSumSPairInst :
  core.iter.traits.accum.Sum S (Clause0_Item × Clause1_Item)) :
  core.iter.adapters.zip.Zip A B → Result S

/-- [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<usize> for usize}::sum]:
    Source: '/rustc/library/core/src/iter/traits/accum.rs', lines 51:12-51:59; this code is generated from a macro invocation at: '/rustc/library/core/src/iter/traits/accum.rs', lines 206:0-206:76
    Name pattern: [core::iter::traits::accum::{core::iter::traits::accum::Sum<usize, usize>}::sum]
    Visibility: public -/
@[rust_fun
  "core::iter::traits::accum::{core::iter::traits::accum::Sum<usize, usize>}::sum"]
axiom Usize.Insts.CoreIterTraitsAccumSumUsize.sum
  {I : Type _} (iteratorIteratorIUsizeInst : core.iter.traits.iterator.Iterator
  I Std.Usize) :
  I → Result Std.Usize

/-- [core::iter::traits::iterator::Iterator::all::<_, _, leap_kernel::native::{leap_kernel::native::Match<'_0>}::expr::{closure}<_, _, _, _, _, _>, (&_ u32, &_ u32)>]:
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

/-- [core::iter::traits::iterator::Iterator::all::<_, _, leap_kernel::native::{leap_kernel::native::Match<'_0>}::kind::{closure}<_, _, _, _, _, _>, (&_ leap_kernel::env::Rule, &_ leap_kernel::env::Rule)>]:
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

/-- [core::mem::size_of]:
    Source: '/rustc/library/core/src/mem/mod.rs', lines 375:0-375:34
    Name pattern: [core::mem::size_of]
    Visibility: public -/
@[rust_fun "core::mem::size_of"]
axiom core.mem.size_of (T : Type _) : Result Std.Usize

/-- [core::mem::take]:
    Source: '/rustc/library/core/src/mem/mod.rs', lines 894:0-894:56
    Name pattern: [core::mem::take]
    Visibility: public -/
@[rust_fun "core::mem::take"]
axiom core.mem.take
  {T : Type _} (defaultDefaultInst : core.default.Default T) :
  T → Result (T × T)

/-- [core::mem::drop::<leap_kernel::check::Checker<_>>]:
    Source: '/rustc/library/core/src/mem/mod.rs', lines 1045:0-1047:24
    Name pattern: [core::mem::drop]
    Visibility: public -/
@[rust_fun "core::mem::drop"]
axiom core.mem.dropChecker : check.Checker → Result check.Checker

/-- [core::num::error::{impl core::fmt::Debug for core::num::error::TryFromIntError}::fmt]:
    Source: '/rustc/library/core/src/num/error.rs', lines 8:9-8:14
    Name pattern: [core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
axiom core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
  :
  core.num.error.TryFromIntError → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::num::{u8}::is_ascii_digit]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 964:4-964:46
    Name pattern: [core::num::{u8}::is_ascii_digit]
    Visibility: public -/
@[rust_fun "core::num::{u8}::is_ascii_digit"]
axiom core.num.U8.is_ascii_digit : Std.U8 → Result Bool

/-- [core::num::{u8}::{impl core::ops::function::FnMut<(&'_0 u8,), bool> for for<'_0_1> core::num::{u8}::is_ascii_digit<'_0_1>}::call_mut]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 964:4-964:46
    Name pattern: [core::num::{u8}::{core::ops::function::FnMut<@, (&'0 u8), bool>}::call_mut]
    Visibility: public -/
@[rust_fun
  "core::num::{u8}::{core::ops::function::FnMut<@, (&'0 u8), bool>}::call_mut"]
axiom
  core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
  : Unit → Std.U8 → Result (Bool × Unit)

/-- [core::num::{u8}::{impl core::ops::function::FnOnce<(&'_0 u8,), bool> for for<'_0_1> core::num::{u8}::is_ascii_digit<'_0_1>}::call_once]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 964:4-964:46
    Name pattern: [core::num::{u8}::{core::ops::function::FnOnce<@, (&'0 u8), bool>}::call_once]
    Visibility: public -/
@[rust_fun
  "core::num::{u8}::{core::ops::function::FnOnce<@, (&'0 u8), bool>}::call_once"]
axiom
  core.num.U8.is_ascii_digit.Insts.CoreOpsFunctionFnOnceTupleShared0U8Bool.call_once
  : Unit → Std.U8 → Result Bool

/-- [core::num::{u64}::trailing_zeros]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 177:8-177:48; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1324:4-1348:5
    Name pattern: [core::num::{u64}::trailing_zeros]
    Visibility: public -/
@[rust_fun "core::num::{u64}::trailing_zeros"]
axiom core.num.U64.trailing_zeros : Std.U64 → Result Std.U32

/-- [core::num::{u64}::count_ones]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 84:8-84:44; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1324:4-1348:5
    Name pattern: [core::num::{u64}::count_ones]
    Visibility: public -/
@[rust_fun "core::num::{u64}::count_ones"]
axiom core.num.U64.count_ones : Std.U64 → Result Std.U32

/-- [core::num::{usize}::trailing_zeros]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 177:8-177:48; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1454:4-1478:5
    Name pattern: [core::num::{usize}::trailing_zeros]
    Visibility: public -/
@[rust_fun "core::num::{usize}::trailing_zeros"]
axiom core.num.Usize.trailing_zeros : Std.Usize → Result Std.U32

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u64}::from_str]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1632:12-1632:68; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1869:0-1869:57
    Name pattern: [core::num::{core::str::traits::FromStr<u64, core::num::error::ParseIntError>}::from_str]
    Visibility: public -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u64, core::num::error::ParseIntError>}::from_str"]
axiom U64.Insts.CoreStrTraitsFromStrParseIntError.from_str
  : Str → Result (core.result.Result Std.U64 core.num.error.ParseIntError)

/-- [core::num::{u32}::from_str_radix]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1683:12-1683:96; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1869:0-1869:57
    Name pattern: [core::num::{u32}::from_str_radix]
    Visibility: public -/
@[rust_fun "core::num::{u32}::from_str_radix"]
axiom core.num.U32.from_str_radix
  :
  Str → Std.U32 → Result (core.result.Result Std.U32
    core.num.error.ParseIntError)

/-- [core::ops::arith::{impl core::ops::arith::Add<&'_0 usize, usize> for &'_1 usize}::add]:
    Source: '/rustc/library/core/src/internal_macros.rs', lines 49:12-49:68; this code is generated from a macro invocation at: '/rustc/library/core/src/ops/arith.rs', lines 113:0-113:82
    Name pattern: [core::ops::arith::{core::ops::arith::Add<&'1 usize, &'0 usize, usize>}::add]
    Visibility: public -/
@[rust_fun
  "core::ops::arith::{core::ops::arith::Add<&'1 usize, &'0 usize, usize>}::add"]
axiom Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add
  : Std.Usize → Std.Usize → Result Std.Usize

/-- [core::ops::arith::{impl core::ops::arith::Add<&'_0 usize, usize> for usize}::add]:
    Source: '/rustc/library/core/src/internal_macros.rs', lines 38:12-38:68; this code is generated from a macro invocation at: '/rustc/library/core/src/ops/arith.rs', lines 113:0-113:82
    Name pattern: [core::ops::arith::{core::ops::arith::Add<usize, &'0 usize, usize>}::add]
    Visibility: public -/
@[rust_fun
  "core::ops::arith::{core::ops::arith::Add<usize, &'0 usize, usize>}::add"]
axiom Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add
  : Std.Usize → Std.Usize → Result Std.Usize

/-- [core::ops::bit::{impl core::ops::bit::Shl<&'_0 u32, u64> for u64}::shl]:
    Source: '/rustc/library/core/src/internal_macros.rs', lines 38:12-38:68; this code is generated from a macro invocation at: '/rustc/library/core/src/ops/bit.rs', lines 518:0-518:69
    Name pattern: [core::ops::bit::{core::ops::bit::Shl<u64, &'0 u32, u64>}::shl]
    Visibility: public -/
@[rust_fun "core::ops::bit::{core::ops::bit::Shl<u64, &'0 u32, u64>}::shl"]
axiom U64.Insts.CoreOpsBitShlShared0U32U64.shl
  : Std.U64 → Std.U32 → Result Std.U64

/-- [core::ops::range::{core::ops::range::Range<Idx>}::contains]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 127:4-130:44
    Name pattern: [core::ops::range::{core::ops::range::Range<@Idx>}::contains]
    Visibility: public -/
@[rust_fun "core::ops::range::{core::ops::range::Range<@Idx>}::contains"]
axiom core.ops.range.Range.contains
  {Idx : Type _} {U : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U) (cmpPartialOrdInst2 :
  core.cmp.PartialOrd U Idx) :
  core.ops.range.Range Idx → U → Result Bool

/-- [core::ops::range::{core::ops::range::RangeInclusive<Idx>}::contains]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 539:4-542:44
    Name pattern: [core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains]
    Visibility: public -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
axiom core.ops.range.RangeInclusive.contains
  {Idx : Type _} {U : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U) (cmpPartialOrdInst2 :
  core.cmp.PartialOrd U Idx) :
  core.ops.range.RangeInclusive Idx → U → Result Bool

/-- [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeFrom<T>}::end_bound]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 1089:4-1089:36
    Name pattern: [core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::end_bound]
    Visibility: public -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::end_bound"]
axiom core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound
  {T : Type _} : core.ops.range.RangeFrom T → Result (core.ops.range.Bound T)

/-- [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeFrom<T>}::start_bound]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 1086:4-1086:38
    Name pattern: [core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::start_bound]
    Visibility: public -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeFrom<@T>, @T>}::start_bound"]
axiom core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
  {T : Type _} : core.ops.range.RangeFrom T → Result (core.ops.range.Bound T)

/-- [core::option::{impl core::fmt::Debug for core::option::Option<T>}::fmt]:
    Source: '/rustc/library/core/src/option.rs', lines 592:15-592:20
    Name pattern: [core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt"]
axiom core.option.Option.Insts.CoreFmtDebug.fmt
  {T : Type _} (fmtDebugInst : core.fmt.Debug T) :
  Option T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [core::option::{impl core::hash::Hash for core::option::Option<T>}::hash]:
    Source: '/rustc/library/core/src/option.rs', lines 592:22-592:26
    Name pattern: [core::option::{core::hash::Hash<core::option::Option<@T>>}::hash]
    Visibility: public -/
@[rust_fun "core::option::{core::hash::Hash<core::option::Option<@T>>}::hash"]
axiom core.option.Option.Insts.CoreHashHash.hash
  {T : Type _} {__H : Type _} (hashHashInst : core.hash.Hash T) (hashHasherInst
  : core.hash.Hasher __H) :
  Option T → __H → Result __H

/-- [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq]:
    Source: '/rustc/library/core/src/option.rs', lines 2441:4-2441:38
    Name pattern: [core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq]
    Visibility: public -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
axiom core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool

/-- [core::option::Option::Some]:
    Source: '/rustc/library/core/src/option.rs', lines 606:4-606:8
    Name pattern: [core::option::Option::Some] -/
@[rust_fun "core::option::Option::Some"]
axiom core.option.Option.Some.constructor {T : Type _} : T → Result (Option T)

/-- [core::option::Option::{impl core::ops::function::FnOnce<(T,), core::option::Option<T>> for core::option::Option::Some<T>}::call_once]:
    Source: '/rustc/library/core/src/option.rs', lines 606:4-606:8
    Name pattern: [core::option::Option::{core::ops::function::FnOnce<@, (@T), core::option::Option<@T>>}::call_once] -/
@[rust_fun
  "core::option::Option::{core::ops::function::FnOnce<@, (@T), core::option::Option<@T>>}::call_once"]
axiom core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once
  {T : Type _} : Unit → T → Result (Option T)

/-- [core::option::{core::option::Option<T>}::is_none_or]:
    Source: '/rustc/library/core/src/option.rs', lines 708:4-708:95
    Name pattern: [core::option::{core::option::Option<@T>}::is_none_or]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::is_none_or"]
axiom core.option.Option.is_none_or
  {T : Type _} {T1 : Type _} (opsfunctionFnOnceT1TupleTBoolInst :
  core.ops.function.FnOnce T1 T Bool) :
  Option T → T1 → Result Bool

/-- [core::option::{core::option::Option<T>}::map_or]:
    Source: '/rustc/library/core/src/option.rs', lines 1224:4-1227:28
    Name pattern: [core::option::{core::option::Option<@T>}::map_or]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::map_or"]
axiom core.option.Option.map_or
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTUInst :
  core.ops.function.FnOnce F T U) :
  Option T → U → F → Result U

/-- [core::option::{core::option::Option<T>}::ok_or_else]:
    Source: '/rustc/library/core/src/option.rs', lines 1361:4-1363:52
    Name pattern: [core::option::{core::option::Option<@T>}::ok_or_else]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
axiom core.option.Option.ok_or_else
  {T : Type _} {E : Type _} {F : Type _} (opsfunctionFnOnceFTupleEInst :
  core.ops.function.FnOnce F Unit E) :
  Option T → F → Result (core.result.Result T E)

/-- [core::option::{core::option::Option<T>}::as_deref]:
    Source: '/rustc/library/core/src/option.rs', lines 1388:4-1390:25
    Name pattern: [core::option::{core::option::Option<@T>}::as_deref]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_deref"]
axiom core.option.Option.as_deref
  {T : Type _} {Clause0_Target : Type _} (opsderefDerefInst :
  core.ops.deref.Deref T Clause0_Target) :
  Option T → Result (Option Clause0_Target)

/-- [core::option::{core::option::Option<T>}::and_then]:
    Source: '/rustc/library/core/src/option.rs', lines 1539:4-1541:61
    Name pattern: [core::option::{core::option::Option<@T>}::and_then]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
axiom core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTOptionInst :
  core.ops.function.FnOnce F T (Option U)) :
  Option T → F → Result (Option U)

/-- [core::option::{core::option::Option<T>}::filter]:
    Source: '/rustc/library/core/src/option.rs', lines 1576:4-1579:28
    Name pattern: [core::option::{core::option::Option<@T>}::filter]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::filter"]
axiom core.option.Option.filter
  {T : Type _} {P : Type _} (opsfunctionFnOncePTupleSharedTBoolInst :
  core.ops.function.FnOnce P T Bool) :
  Option T → P → Result (Option T)

/-- [core::option::{core::option::Option<T>}::or]:
    Source: '/rustc/library/core/src/option.rs', lines 1619:4-1621:28
    Name pattern: [core::option::{core::option::Option<@T>}::or]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::or"]
axiom core.option.Option.or
  {T : Type _} : Option T → Option T → Result (Option T)

/-- [core::option::{core::option::Option<&'_0 T>}::copied]:
    Source: '/rustc/library/core/src/option.rs', lines 2135:4-2137:16
    Name pattern: [core::option::{core::option::Option<&'0 @T>}::copied]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
axiom core.option.OptionShared0T.copied
  {T : Type _} (markerCopyInst : core.marker.Copy T) :
  Option T → Result (Option T)

/-- [core::option::{core::option::Option<&'_0 T>}::cloned]:
    Source: '/rustc/library/core/src/option.rs', lines 2162:4-2164:17
    Name pattern: [core::option::{core::option::Option<&'0 @T>}::cloned]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<&'0 @T>}::cloned"]
axiom core.option.OptionShared0T.cloned
  {T : Type _} (cloneCloneInst : core.clone.Clone T) :
  Option T → Result (Option T)

/-- [core::option::{core::option::Option<core::result::Result<T, E>>}::transpose]:
    Source: '/rustc/library/core/src/option.rs', lines 2239:4-2239:56
    Name pattern: [core::option::{core::option::Option<core::result::Result<@T, @E>>}::transpose]
    Visibility: public -/
@[rust_fun
  "core::option::{core::option::Option<core::result::Result<@T, @E>>}::transpose"]
axiom core.option.OptionResult.transpose
  {T : Type _} {E : Type _} :
  Option (core.result.Result T E) → Result (core.result.Result (Option T) E)

/-- [core::option::{impl core::clone::Clone for core::option::Option<T>}::clone]:
    Source: '/rustc/library/core/src/option.rs', lines 2278:4-2278:27
    Name pattern: [core::option::{core::clone::Clone<core::option::Option<@T>>}::clone]
    Visibility: public -/
@[rust_fun
  "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
axiom core.option.Option.Insts.CoreCloneClone.clone
  {T : Type _} (cloneCloneInst : core.clone.Clone T) :
  Option T → Result (Option T)

/-- [core::option::{impl core::cmp::PartialOrd<core::option::Option<T>> for core::option::Option<T>}::partial_cmp]:
    Source: '/rustc/library/core/src/option.rs', lines 2462:4-2462:64
    Name pattern: [core::option::{core::cmp::PartialOrd<core::option::Option<@T>, core::option::Option<@T>>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "core::option::{core::cmp::PartialOrd<core::option::Option<@T>, core::option::Option<@T>>}::partial_cmp"]
axiom core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
  {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd T T) :
  Option T → Option T → Result (Option Ordering)

/-- [core::option::{impl core::cmp::Ord for core::option::Option<T>}::cmp]:
    Source: '/rustc/library/core/src/option.rs', lines 2476:4-2476:48
    Name pattern: [core::option::{core::cmp::Ord<core::option::Option<@T>>}::cmp]
    Visibility: public -/
@[rust_fun "core::option::{core::cmp::Ord<core::option::Option<@T>>}::cmp"]
axiom core.option.Option.Insts.CoreCmpOrd.cmp
  {T : Type _} (cmpOrdInst : core.cmp.Ord T) :
  Option T → Option T → Result Ordering

/-- [core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch]:
    Source: '/rustc/library/core/src/option.rs', lines 2875:4-2875:64
    Name pattern: [core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch]
    Visibility: public -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
axiom core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} :
  Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)

/-- [core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual]:
    Source: '/rustc/library/core/src/option.rs', lines 2889:4-2889:49
    Name pattern: [core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual]
    Visibility: public -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
axiom
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) : Option Never → Result (Option T)

/-- [core::result::{impl core::fmt::Debug for core::result::Result<T, E>}::fmt]:
    Source: '/rustc/library/core/src/result.rs', lines 553:15-553:20
    Name pattern: [core::result::{core::fmt::Debug<core::result::Result<@T, @E>>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::result::{core::fmt::Debug<core::result::Result<@T, @E>>}::fmt"]
axiom core.result.Result.Insts.CoreFmtDebug.fmt
  {T : Type _} {E : Type _} (fmtDebugInst : core.fmt.Debug T) (fmtDebugInst1 :
  core.fmt.Debug E) :
  core.result.Result T E → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::result::{core::result::Result<T, E>}::is_ok_and]:
    Source: '/rustc/library/core/src/result.rs', lines 620:4-624:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::is_ok_and]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_ok_and"]
axiom core.result.Result.is_ok_and
  {T : Type _} {E : Type _} {F : Type _} (opsfunctionFnOnceFTupleTBoolInst :
  core.ops.function.FnOnce F T Bool) :
  core.result.Result T E → F → Result Bool

/-- [core::result::{core::result::Result<T, E>}::is_err]:
    Source: '/rustc/library/core/src/result.rs', lines 647:4-647:38
    Name pattern: [core::result::{core::result::Result<@T, @E>}::is_err]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err"]
axiom core.result.Result.is_err
  {T : Type _} {E : Type _} : core.result.Result T E → Result Bool

/-- [core::result::{core::result::Result<T, E>}::ok]:
    Source: '/rustc/library/core/src/result.rs', lines 709:4-712:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::ok]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
axiom core.result.Result.ok
  {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T)

/-- [core::result::{core::result::Result<T, E>}::as_ref]:
    Source: '/rustc/library/core/src/result.rs', lines 769:4-769:48
    Name pattern: [core::result::{core::result::Result<@T, @E>}::as_ref]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::as_ref"]
axiom core.result.Result.as_ref
  {T : Type _} {E : Type _} :
  core.result.Result T E → Result (core.result.Result T E)

/-- [core::result::{core::result::Result<T, E>}::map]:
    Source: '/rustc/library/core/src/result.rs', lines 832:4-834:53
    Name pattern: [core::result::{core::result::Result<@T, @E>}::map]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::map"]
axiom core.result.Result.map
  {T : Type _} {E : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTUInst : core.ops.function.FnOnce F T U) :
  core.result.Result T E → F → Result (core.result.Result U E)

/-- [core::result::{core::result::Result<T, E>}::unwrap_or_default]:
    Source: '/rustc/library/core/src/result.rs', lines 1264:4-1267:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::unwrap_or_default]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_default"]
axiom core.result.Result.unwrap_or_default
  {T : Type _} {E : Type _} (defaultDefaultInst : core.default.Default T) :
  core.result.Result T E → Result T

/-- [core::result::{core::result::Result<T, E>}::and_then]:
    Source: '/rustc/library/core/src/result.rs', lines 1485:4-1487:64
    Name pattern: [core::result::{core::result::Result<@T, @E>}::and_then]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::and_then"]
axiom core.result.Result.and_then
  {T : Type _} {E : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTResultInst : core.ops.function.FnOnce F T
  (core.result.Result U E)) :
  core.result.Result T E → F → Result (core.result.Result U E)

/-- [core::result::{core::result::Result<T, E>}::and_then::<leap_kernel::ingest::Record, leap_kernel::error_ast::Error, (), leap_kernel::parse::{leap_kernel::parse::Input}::read::{closure#1}::{closure#2}<_, _>>]:
    Source: '/rustc/library/core/src/result.rs', lines 1485:4-1487:64
    Name pattern: [core::result::{core::result::Result<@T, @E>}::and_then]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::and_then"]
axiom core.result.Result.and_thenRecordErrorTuplereadclosure_1closure_2
  {T0 : Type _} (allocioreadReadInst : alloc.io.read.Read T0) :
  core.result.Result ingest.Record error_ast.Error →
    parse.Input.read.closure_1.closure_2 T0 → Result ((core.result.Result Unit
    error_ast.Error) × (parse.Input.read.closure_1.closure_2 T0))

/-- [core::result::{impl core::iter::traits::collect::FromIterator<core::result::Result<T, E>> for core::result::Result<V, E>}::from_iter]:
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

/-- [core::slice::{[T]}::first]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 157:4-157:43
    Name pattern: [core::slice::{[@T]}::first]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::first"]
axiom core.slice.Slice.first {T : Type _} : Slice T → Result (Option T)

/-- [core::slice::{[T]}::last]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 283:4-283:42
    Name pattern: [core::slice::{[@T]}::last]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::last"]
axiom core.slice.Slice.last {T : Type _} : Slice T → Result (Option T)

/-- [core::slice::{[T]}::starts_with]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 2632:4-2634:21
    Name pattern: [core::slice::{[@T]}::starts_with]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::starts_with"]
axiom core.slice.Slice.starts_with
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Slice T → Slice T → Result Bool

/-- [core::str::converts::from_utf8]:
    Source: '/rustc/library/core/src/str/converts.rs', lines 89:0-89:59
    Name pattern: [core::str::converts::from_utf8]
    Visibility: public -/
@[rust_fun "core::str::converts::from_utf8"]
axiom core.str.converts.from_utf8
  : Slice Std.U8 → Result (core.result.Result Str core.str.error.Utf8Error)

/-- [core::str::error::{impl core::fmt::Debug for core::str::error::Utf8Error}::fmt]:
    Source: '/rustc/library/core/src/str/error.rs', lines 45:37-45:42
    Name pattern: [core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt"]
axiom core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt
  :
  core.str.error.Utf8Error → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [core::str::iter::{impl core::iter::traits::double_ended::DoubleEndedIterator<char> for core::str::iter::Chars<'a>}::next_back]:
    Source: '/rustc/library/core/src/str/iter.rs', lines 125:4-125:43
    Name pattern: [core::str::iter::{core::iter::traits::double_ended::DoubleEndedIterator<core::str::iter::Chars<'a>, char>}::next_back]
    Visibility: public -/
@[rust_fun
  "core::str::iter::{core::iter::traits::double_ended::DoubleEndedIterator<core::str::iter::Chars<'a>, char>}::next_back"]
axiom
  core.str.iter.Chars.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorChar.next_back
  : core.str.iter.Chars → Result ((Option Char) × core.str.iter.Chars)

/-- [core::str::iter::{impl core::iter::traits::iterator::Iterator<u8> for core::str::iter::Bytes<'_0>}::all]:
    Source: '/rustc/library/core/src/str/iter.rs', lines 316:4-318:37
    Name pattern: [core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::all]
    Visibility: public -/
@[rust_fun
  "core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::all"]
axiom core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all
  {F : Type _} (opsfunctionFnMutFTupleU8BoolInst : core.ops.function.FnMut F
  Std.U8 Bool) :
  core.str.iter.Bytes → F → Result (Bool × core.str.iter.Bytes)

/-- [core::str::{str}::len]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 155:4-155:36
    Name pattern: [core::str::{str}::len]
    Visibility: public -/
@[rust_fun "core::str::{str}::len"]
axiom core.str.Str.len : Str → Result Std.Usize

/-- [core::str::{str}::is_empty]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 175:4-175:40
    Name pattern: [core::str::{str}::is_empty]
    Visibility: public -/
@[rust_fun "core::str::{str}::is_empty"]
axiom core.str.Str.is_empty : Str → Result Bool

/-- [core::str::{str}::as_bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 514:4-514:41
    Name pattern: [core::str::{str}::as_bytes]
    Visibility: public -/
@[rust_fun "core::str::{str}::as_bytes"]
axiom core.str.Str.as_bytes : Str → Result (Slice Std.U8)

/-- [core::str::{str}::bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 1159:4-1159:36
    Name pattern: [core::str::{str}::bytes]
    Visibility: public -/
@[rust_fun "core::str::{str}::bytes"]
axiom core.str.Str.bytes : Str → Result core.str.iter.Bytes

/-- [core::str::{str}::parse]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 2781:4-2781:56
    Name pattern: [core::str::{str}::parse]
    Visibility: public -/
@[rust_fun "core::str::{str}::parse"]
axiom core.str.Str.parse
  {F : Type _} {Clause0_Err : Type _} (traitsFromStrInst :
  core.str.traits.FromStr F Clause0_Err) :
  Str → Result (core.result.Result F Clause0_Err)

/-- [core::str::traits::{impl core::cmp::PartialOrd<str> for str}::partial_cmp]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 48:4-48:58
    Name pattern: [core::str::traits::{core::cmp::PartialOrd<str, str>}::partial_cmp]
    Visibility: public -/
@[rust_fun "core::str::traits::{core::cmp::PartialOrd<str, str>}::partial_cmp"]
axiom Str.Insts.CoreCmpPartialOrdStr.partial_cmp
  : Str → Str → Result (Option Ordering)

/-- [core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 29:4-29:37
    Name pattern: [core::str::traits::{core::cmp::PartialEq<str, str>}::eq]
    Visibility: public -/
@[rust_fun "core::str::traits::{core::cmp::PartialEq<str, str>}::eq"]
axiom Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool

/-- [core::str::traits::{impl core::cmp::Ord for str}::cmp]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 20:4-20:42
    Name pattern: [core::str::traits::{core::cmp::Ord<str>}::cmp]
    Visibility: public -/
@[rust_fun "core::str::traits::{core::cmp::Ord<str>}::cmp"]
axiom Str.Insts.CoreCmpOrd.cmp : Str → Str → Result Ordering

/-- [core::str::traits::{impl core::ops::index::Index<I, Clause0_Output> for str}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 62:4-62:43
    Name pattern: [core::str::traits::{core::ops::index::Index<str, @I, @Clause0_Output>}::index]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::ops::index::Index<str, @I, @Clause0_Output>}::index"]
axiom Str.Insts.CoreOpsIndexIndex.index
  {I : Type _} {Clause0_Output : Type _}
  (sliceindexSliceIndexIStrClause0_OutputInst : core.slice.index.SliceIndex I
  Str Clause0_Output) :
  Str → I → Result Clause0_Output

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 251:4-251:60
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut"]
axiom core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  : core.ops.range.Range Std.Usize → Str → Result (Str × (Str → Str))

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 247:4-247:48
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index"]
axiom core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  : core.ops.range.Range Std.Usize → Str → Result Str

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 227:4-227:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut"]
axiom
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.Range Std.Usize → MutRawPtr Str → Result (MutRawPtr Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 199:4-199:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked"]
axiom
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  : core.ops.range.Range Std.Usize → ConstRawPtr Str → Result (ConstRawPtr Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 194:4-194:66
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut"]
axiom core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  :
  core.ops.range.Range Std.Usize → Str → Result ((Option Str) × (Option Str →
    Str))

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 190:4-190:54
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get"]
axiom core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  : core.ops.range.Range Std.Usize → Str → Result (Option Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 532:4-532:60
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  : core.ops.range.RangeFrom Std.Usize → Str → Result (Str × (Str → Str))

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 524:4-524:48
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index"]
axiom core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  : core.ops.range.RangeFrom Std.Usize → Str → Result Str

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 518:4-518:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.RangeFrom Std.Usize → MutRawPtr Str → Result (MutRawPtr Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 512:4-512:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  :
  core.ops.range.RangeFrom Std.Usize → ConstRawPtr Str → Result (ConstRawPtr
    Str)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 502:4-502:66
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut"]
axiom
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  :
  core.ops.range.RangeFrom Std.Usize → Str → Result ((Option Str) × (Option Str
    → Str))

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 492:4-492:54
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get"]
axiom core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  : core.ops.range.RangeFrom Std.Usize → Str → Result (Option Str)

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne"]
axiom Pair.Insts.CoreCmpPartialEqPair.ne
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
axiom Pair.Insts.CoreCmpPartialEqPair.eq
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool

/-- [core::tuple::{impl core::default::Default for (V, U, T)}::default]:
    Source: '/rustc/library/core/src/tuple.rs', lines 126:16-126:41; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::default::Default<(@V, @U, @T)>}::default]
    Visibility: public -/
@[rust_fun "core::tuple::{core::default::Default<(@V, @U, @T)>}::default"]
axiom TupleVUT.Insts.CoreDefaultDefault.default
  {V : Type _} {U : Type _} {T : Type _} (defaultDefaultInst :
  core.default.Default V) (defaultDefaultInst1 : core.default.Default U)
  (defaultDefaultInst2 : core.default.Default T) :
  Result (V × U × T)

/-- [core::tuple::{impl core::default::Default for (U, T)}::default]:
    Source: '/rustc/library/core/src/tuple.rs', lines 126:16-126:41; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::default::Default<(@U, @T)>}::default]
    Visibility: public -/
@[rust_fun "core::tuple::{core::default::Default<(@U, @T)>}::default"]
axiom Pair.Insts.CoreDefaultDefault.default
  {U : Type _} {T : Type _} (defaultDefaultInst : core.default.Default U)
  (defaultDefaultInst1 : core.default.Default T) :
  Result (U × T)

/-- [core::tuple::{impl core::cmp::PartialEq<(V, U, T)> for (V, U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::ne]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::ne"]
axiom TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne
  {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq
  V V) (cmpPartialEqInst1 : core.cmp.PartialEq U U) (cmpPartialEqInst2 :
  core.cmp.PartialEq T T) :
  (V × U × T) → (V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialEq<(V, U, T)> for (V, U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::eq]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@V, @U, @T), (@V, @U, @T)>}::eq"]
axiom TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq
  V V) (cmpPartialEqInst1 : core.cmp.PartialEq U U) (cmpPartialEqInst2 :
  core.cmp.PartialEq T T) :
  (V × U × T) → (V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialEq<(W, V, U, T)> for (W, V, U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::ne]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::ne"]
axiom TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.ne
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst :
  core.cmp.PartialEq W W) (cmpPartialEqInst1 : core.cmp.PartialEq V V)
  (cmpPartialEqInst2 : core.cmp.PartialEq U U) (cmpPartialEqInst3 :
  core.cmp.PartialEq T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialEq<(W, V, U, T)> for (W, V, U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::eq]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@W, @V, @U, @T), (@W, @V, @U, @T)>}::eq"]
axiom TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq
  {W : Type _} {V : Type _} {U : Type _} {T : Type _} (cmpPartialEqInst :
  core.cmp.PartialEq W W) (cmpPartialEqInst1 : core.cmp.PartialEq V V)
  (cmpPartialEqInst2 : core.cmp.PartialEq U U) (cmpPartialEqInst3 :
  core.cmp.PartialEq T T) :
  (W × V × U × T) → (W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialEq<(X, W, V, U, T)> for (X, W, V, U, T)}::ne]:
    Source: '/rustc/library/core/src/tuple.rs', lines 34:16-34:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::ne]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::ne"]
axiom TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne
  {X : Type _} {W : Type _} {V : Type _} {U : Type _} {T : Type _}
  (cmpPartialEqInst : core.cmp.PartialEq X X) (cmpPartialEqInst1 :
  core.cmp.PartialEq W W) (cmpPartialEqInst2 : core.cmp.PartialEq V V)
  (cmpPartialEqInst3 : core.cmp.PartialEq U U) (cmpPartialEqInst4 :
  core.cmp.PartialEq T T) :
  (X × W × V × U × T) → (X × W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialEq<(X, W, V, U, T)> for (X, W, V, U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::eq]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialEq<(@X, @W, @V, @U, @T), (@X, @W, @V, @U, @T)>}::eq"]
axiom TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.eq
  {X : Type _} {W : Type _} {V : Type _} {U : Type _} {T : Type _}
  (cmpPartialEqInst : core.cmp.PartialEq X X) (cmpPartialEqInst1 :
  core.cmp.PartialEq W W) (cmpPartialEqInst2 : core.cmp.PartialEq V V)
  (cmpPartialEqInst3 : core.cmp.PartialEq U U) (cmpPartialEqInst4 :
  core.cmp.PartialEq T T) :
  (X × W × V × U × T) → (X × W × V × U × T) → Result Bool

/-- [core::tuple::{impl core::cmp::PartialOrd<(U, T)> for (U, T)}::gt]:
    Source: '/rustc/library/core/src/tuple.rs', lines 85:16-85:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::gt]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::gt"]
axiom Pair.Insts.CoreCmpPartialOrdPair.gt
  {U : Type _} {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd U U)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) :
  (U × T) → (U × T) → Result Bool

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::capacity]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 483:4-483:35
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::capacity]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::capacity"]
axiom std.collections.hash.map.HashMap.capacity
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result Std.Usize

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::iter]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 675:4-675:40
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::iter]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::iter"]
axiom std.collections.hash.map.HashMap.iter
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result
    (std.collections.hash.map.Iter K V)

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::len]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 727:4-727:30
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::len]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::len"]
axiom std.collections.hash.map.HashMap.len
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result Std.Usize

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::is_empty]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 745:4-745:34
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::is_empty]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::is_empty"]
axiom std.collections.hash.map.HashMap.is_empty
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result Bool

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::clear]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 866:4-866:27
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::clear]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::clear"]
axiom std.collections.hash.map.HashMap.clear
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result
    (std.collections.hash.map.HashMap K V S A)

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::entry]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1012:4-1012:57
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::entry]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::entry"]
axiom std.collections.hash.map.HashMap.entry
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → K → Result
    ((std.collections.hash.map.Entry K V A) × (std.collections.hash.map.Entry K
    V A → std.collections.hash.map.HashMap K V S A))

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1034:4-1037:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get"]
axiom std.collections.hash.map.HashMap.get
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst :
  core.hash.Hash K) (corehashBuildHasherInst : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (corehashHashInst1 : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result (Option V)

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::contains_key]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1268:4-1271:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::contains_key]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::contains_key"]
axiom std.collections.hash.map.HashMap.contains_key
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst :
  core.hash.Hash K) (corehashBuildHasherInst : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (corehashHashInst1 : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result Bool

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1332:4-1332:53
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert"]
axiom std.collections.hash.map.HashMap.insert
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → K → V → Result ((Option V) ×
    (std.collections.hash.map.HashMap K V S A))

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::remove]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1390:4-1393:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::remove]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::remove"]
axiom std.collections.hash.map.HashMap.remove
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst :
  core.hash.Hash K) (corehashBuildHasherInst : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (corehashHashInst1 : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result ((Option V) ×
    (std.collections.hash.map.HashMap K V S A))

/-- [std::collections::hash::map::{impl core::clone::Clone for std::collections::hash::map::HashMap<K, V, S, A>}::clone]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1437:4-1437:27
    Name pattern: [std::collections::hash::map::{core::clone::Clone<std::collections::hash::map::HashMap<@K, @V, @S, @A>>}::clone]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::clone::Clone<std::collections::hash::map::HashMap<@K, @V, @S, @A>>}::clone"]
axiom std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} (corecloneCloneInst :
  core.clone.Clone K) (corecloneCloneInst1 : core.clone.Clone V)
  (corecloneCloneInst2 : core.clone.Clone S) (corecloneCloneInst3 :
  core.clone.Clone A) :
  std.collections.hash.map.HashMap K V S A → Result
    (std.collections.hash.map.HashMap K V S A)

/-- [std::collections::hash::map::{impl core::default::Default for std::collections::hash::map::HashMap<K, V, S, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1494:4-1494:36
    Name pattern: [std::collections::hash::map::{core::default::Default<std::collections::hash::map::HashMap<@K, @V, @S, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::default::Default<std::collections::hash::map::HashMap<@K, @V, @S, alloc::alloc::Global>>}::default"]
axiom
  std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
  (K : Type _) (V : Type _) {S : Type _} (coredefaultDefaultInst :
  core.default.Default S) :
  Result (std.collections.hash.map.HashMap K V S alloc.alloc.Global)

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for std::collections::hash::map::Iter<'a, K, V>}::next]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2105:4-2105:48
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::next]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::Iter<'a, @K, @V>, (&'a @K, &'a @V)>}::next"]
axiom
  std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  {K : Type _} {V : Type _} :
  std.collections.hash.map.Iter K V → Result ((Option (K × V)) ×
    (std.collections.hash.map.Iter K V))

/-- [std::collections::hash::map::{std::collections::hash::map::Entry<'a, K, V, A>}::or_insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2515:4-2515:51
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::Entry<'a, @K, @V, @A>}::or_insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::Entry<'a, @K, @V, @A>}::or_insert"]
axiom std.collections.hash.map.Entry.or_insert
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.Entry K V A → V → Result (V × (V →
    std.collections.hash.map.Entry K V A))

/-- [std::collections::hash::map::{std::collections::hash::map::OccupiedEntry<'a, K, V, A>}::get]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2806:4-2806:27
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::OccupiedEntry<'a, @K, @V, @A>}::get]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::OccupiedEntry<'a, @K, @V, @A>}::get"]
axiom std.collections.hash.map.OccupiedEntry.get
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.OccupiedEntry K V A → Result V

/-- [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, K, V, A>}::key]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2933:4-2933:27
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::key]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::key"]
axiom std.collections.hash.map.VacantEntry.key
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.VacantEntry K V A → Result K

/-- [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, K, V, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2975:4-2975:46
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::insert"]
axiom std.collections.hash.map.VacantEntry.insert
  {K : Type _} {V : Type _} {A : Type _} :
  std.collections.hash.map.VacantEntry K V A → V → Result (V × (V →
    std.collections.hash.map.VacantEntry K V A))

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 806:4-809:21
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains"]
axiom std.collections.hash.set.HashSet.contains
  {T : Type _} {S : Type _} {A : Type _} {Q : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
  (coreborrowBorrowInst : core.borrow.Borrow T Q) (corehashHashInst1 :
  core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.set.HashSet T S A → Q → Result Bool

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1034:4-1034:46
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert"]
axiom std.collections.hash.set.HashSet.insert
  {T : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.set.HashSet T S A → T → Result (Bool ×
    (std.collections.hash.set.HashSet T S A))

/-- [std::collections::hash::set::{impl core::default::Default for std::collections::hash::set::HashSet<T, S, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1285:4-1285:33
    Name pattern: [std::collections::hash::set::{core::default::Default<std::collections::hash::set::HashSet<@T, @S, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{core::default::Default<std::collections::hash::set::HashSet<@T, @S, alloc::alloc::Global>>}::default"]
axiom std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
  (T : Type _) {S : Type _} (coredefaultDefaultInst : core.default.Default S) :
  Result (std.collections.hash.set.HashSet T S alloc.alloc.Global)

/-- [std::collections::hash::set::{impl core::iter::traits::collect::IntoIterator<T, std::collections::hash::set::IntoIter<T, A>> for std::collections::hash::set::HashSet<T, S, A>}::into_iter]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1698:4-1698:40
    Name pattern: [std::collections::hash::set::{core::iter::traits::collect::IntoIterator<std::collections::hash::set::HashSet<@T, @S, @A>, @T, std::collections::hash::set::IntoIter<@T, @A>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{core::iter::traits::collect::IntoIterator<std::collections::hash::set::HashSet<@T, @S, @A>, @T, std::collections::hash::set::IntoIter<@T, @A>>}::into_iter"]
axiom
  std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.set.HashSet T S A → Result
    (std.collections.hash.set.IntoIter T A)

/-- [std::collections::hash::set::{impl core::iter::traits::iterator::Iterator<K> for std::collections::hash::set::IntoIter<K, A>}::next]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1757:4-1757:35
    Name pattern: [std::collections::hash::set::{core::iter::traits::iterator::Iterator<std::collections::hash::set::IntoIter<@K, @A>, @K>}::next]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{core::iter::traits::iterator::Iterator<std::collections::hash::set::IntoIter<@K, @A>, @K>}::next"]
axiom
  std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {K : Type _} {A : Type _} :
  std.collections.hash.set.IntoIter K A → Result ((Option K) ×
    (std.collections.hash.set.IntoIter K A))

/-- [std::env::var_os]:
    Source: '/rustc/library/std/src/env.rs', lines 264:0-264:58
    Name pattern: [std::env::var_os]
    Visibility: public -/
@[rust_fun "std::env::var_os"]
axiom std.env.var_os
  {K : Type _} (coreconvertAsRefKOsStrInst : core.convert.AsRef K
  std.ffi.os_str.OsStr) :
  K → Result (Option std.ffi.os_str.OsString)

/-- [std::ffi::os_str::{impl core::convert::AsRef<std::ffi::os_str::OsStr> for str}::as_ref]:
    Source: '/rustc/library/std/src/ffi/os_str.rs', lines 1771:4-1771:30
    Name pattern: [std::ffi::os_str::{core::convert::AsRef<str, std::ffi::os_str::OsStr>}::as_ref]
    Visibility: public -/
@[rust_fun
  "std::ffi::os_str::{core::convert::AsRef<str, std::ffi::os_str::OsStr>}::as_ref"]
axiom Str.Insts.CoreConvertAsRefOsStr.as_ref
  : Str → Result std.ffi.os_str.OsStr

/-- [std::io::stdio::_eprint]:
    Source: '/rustc/library/std/src/io/stdio.rs', lines 1326:0-1326:40
    Name pattern: [std::io::stdio::_eprint]
    Visibility: public -/
@[rust_fun "std::io::stdio::_eprint"]
axiom std.io.stdio._eprint : core.fmt.Arguments → Result Unit

/-- [std::sync::mpsc::{std::sync::mpsc::SyncSender<T>}::send]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 709:4-709:56
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::SyncSender<@T>}::send"]
axiom std.sync.mpsc.SyncSender.send
  {T : Type _} :
  std.sync.mpsc.SyncSender T → T → Result (core.result.Result Unit
    (std.sync.mpsc.SendError T))

/-- [std::sync::mpsc::{std::sync::mpsc::Receiver<T>}::try_recv]:
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 830:4-830:53
    Name pattern: [std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv]
    Visibility: public -/
@[rust_fun "std::sync::mpsc::{std::sync::mpsc::Receiver<@T>}::try_recv"]
axiom std.sync.mpsc.Receiver.try_recv
  {T : Type _} :
  std.sync.mpsc.Receiver T → Result (core.result.Result T
    std.sync.mpsc.TryRecvError)

/-- [std::sync::once_lock::{std::sync::once_lock::OnceLock<T>}::new]:
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 140:4-140:37
    Name pattern: [std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new]
    Visibility: public -/
@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new"]
axiom std.sync.once_lock.OnceLock.new
  (T : Type _) : Result (std.sync.once_lock.OnceLock T)

/-- [std::sync::once_lock::{std::sync::once_lock::OnceLock<T>}::get_or_init]:
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 346:4-348:25
    Name pattern: [std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init]
    Visibility: public -/
@[rust_fun
  "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init"]
axiom std.sync.once_lock.OnceLock.get_or_init
  {T : Type _} {F : Type _} (coreopsfunctionFnOnceFTupleTInst :
  core.ops.function.FnOnce F Unit T) :
  std.sync.once_lock.OnceLock T → F → Result T
axiom_closure_mono std.sync.once_lock.OnceLock.get_or_init


/-- [alloc::borrow::{impl core::ops::deref::Deref<B> for alloc::borrow::Cow<'_0, B, Clause0_Owned>}::deref]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 349:4-349:25
    Name pattern: [alloc::borrow::{core::ops::deref::Deref<alloc::borrow::Cow<'0, @B, @Clause0_Owned>, @B>}::deref]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::ops::deref::Deref<alloc::borrow::Cow<'0, @B, @Clause0_Owned>, @B>}::deref"]
axiom alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
  {B : Type _} {Clause0_Owned : Type _} (ToOwnedInst : alloc.borrow.ToOwned B
  Clause0_Owned) :
  alloc.borrow.Cow B Clause0_Owned → Result B

/-- [alloc::borrow::{impl core::cmp::PartialEq<alloc::borrow::Cow<'b, C, Clause2_Owned>> for alloc::borrow::Cow<'a, B, Clause1_Owned>}::eq]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 391:4-391:44
    Name pattern: [alloc::borrow::{core::cmp::PartialEq<alloc::borrow::Cow<'a, @B, @Clause1_Owned>, alloc::borrow::Cow<'b, @C, @Clause2_Owned>>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::cmp::PartialEq<alloc::borrow::Cow<'a, @B, @Clause1_Owned>, alloc::borrow::Cow<'b, @C, @Clause2_Owned>>}::eq"]
axiom alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq
  {B : Type _} {C : Type _} {Clause1_Owned : Type _} {Clause2_Owned : Type _}
  (corecmpPartialEqInst : core.cmp.PartialEq B C) (ToOwnedInst :
  alloc.borrow.ToOwned B Clause1_Owned) (ToOwnedInst1 : alloc.borrow.ToOwned C
  Clause2_Owned) :
  alloc.borrow.Cow B Clause1_Owned → alloc.borrow.Cow C Clause2_Owned → Result
    Bool

/-- [alloc::borrow::{impl core::fmt::Display for alloc::borrow::Cow<'_0, B, Clause1_Owned>}::fmt]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 425:4-425:60
    Name pattern: [alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt"]
axiom alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt
  {B : Type _} {Clause1_Owned : Type _} (corefmtDisplayInst : core.fmt.Display
  B) (ToOwnedInst : alloc.borrow.ToOwned B Clause1_Owned) (corefmtDisplayInst1
  : core.fmt.Display Clause1_Owned) :
  alloc.borrow.Cow B Clause1_Owned → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::boxed::convert::{impl core::convert::From<&'_0 [T]> for alloc::boxed::Box<[T]>}::from]:
    Source: '/rustc/library/alloc/src/boxed/convert.rs', lines 76:4-76:36
    Name pattern: [alloc::boxed::convert::{core::convert::From<Box<[@T]>, &'0 [@T]>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::boxed::convert::{core::convert::From<Box<[@T]>, &'0 [@T]>}::from"]
axiom BoxSlice.Insts.CoreConvertFromShared0Slice.from
  {T : Type _} (corecloneCloneInst : core.clone.Clone T) :
  Slice T → Result (Slice T)

/-- [alloc::boxed::convert::{impl core::convert::From<alloc::borrow::Cow<'_0, str, alloc::string::String>> for alloc::boxed::Box<str>}::from]:
    Source: '/rustc/library/alloc/src/boxed/convert.rs', lines 191:4-191:42
    Name pattern: [alloc::boxed::convert::{core::convert::From<Box<str>, alloc::borrow::Cow<'0, str, alloc::string::String>>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::boxed::convert::{core::convert::From<Box<str>, alloc::borrow::Cow<'0, str, alloc::string::String>>}::from"]
axiom BoxStr.Insts.CoreConvertFromCow0StrString.from
  : alloc.borrow.Cow Str String → Result Str

/-- [alloc::boxed::iter::{impl core::iter::traits::collect::FromIterator<T> for alloc::boxed::Box<[T]>}::from_iter]:
    Source: '/rustc/library/alloc/src/boxed/iter.rs', lines 144:4-144:60
    Name pattern: [alloc::boxed::iter::{core::iter::traits::collect::FromIterator<Box<[@T]>, @T>}::from_iter]
    Visibility: public -/
@[rust_fun
  "alloc::boxed::iter::{core::iter::traits::collect::FromIterator<Box<[@T]>, @T>}::from_iter"]
axiom BoxSlice.Insts.CoreIterTraitsCollectFromIterator.from_iter
  {T : Type _} {I : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I T Clause0_IntoIter) :
  I → Result (Slice T)

/-- [alloc::boxed::{impl core::cmp::PartialEq<alloc::boxed::Box<T>> for alloc::boxed::Box<T>}::ne]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2185:4-2185:38
    Name pattern: [alloc::boxed::{core::cmp::PartialEq<Box<@T>, Box<@T>>}::ne]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::cmp::PartialEq<Box<@T>, Box<@T>>}::ne"]
axiom Box.Insts.CoreCmpPartialEqBox.ne
  {T : Type _} (A : Type _) (corecmpPartialEqInst : core.cmp.PartialEq T T) :
  T → T → Result Bool

/-- [alloc::boxed::{impl core::hash::Hash for alloc::boxed::Box<T>}::hash]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2227:4-2227:44
    Name pattern: [alloc::boxed::{core::hash::Hash<Box<@T>>}::hash]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::hash::Hash<Box<@T>>}::hash"]
axiom Box.Insts.CoreHashHash.hash
  {T : Type _} (A : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  T → H → Result H

/-- [alloc::boxed::{impl core::fmt::Debug for alloc::boxed::Box<T>}::fmt]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2293:4-2293:60
    Name pattern: [alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt"]
axiom Box.Insts.CoreFmtDebug.fmt
  {T : Type _} (A : Type _) (corefmtDebugInst : core.fmt.Debug T) :
  T → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- [alloc::boxed::{impl core::borrow::Borrow<T> for alloc::boxed::Box<T>}::borrow]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2415:4-2415:26
    Name pattern: [alloc::boxed::{core::borrow::Borrow<Box<@T>, @T>}::borrow]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::borrow::Borrow<Box<@T>, @T>}::borrow"]
axiom Box.Insts.CoreBorrowBorrow.borrow
  {T : Type _} (A : Type _) : T → Result T

/-- [alloc::fmt::format]:
    Source: '/rustc/library/alloc/src/fmt.rs', lines 651:0-651:52
    Name pattern: [alloc::fmt::format]
    Visibility: public -/
@[rust_fun "alloc::fmt::format"]
axiom alloc.fmt.format : core.fmt.Arguments → Result String

/-- [alloc::io::read::Read::read]:
    Source: '/rustc/library/alloc/src/io/read.rs', lines 167:4-167:55
    Name pattern: [alloc::io::read::Read::read]
    Visibility: public -/
@[trait_default, rust_fun "alloc::io::read::Read::read"]
axiom alloc.io.read.Read.read.default
  {Self : Type _} (ReadInst : alloc.io.read.Read Self) :
  Self → Slice Std.U8 → Result ((core.result.Result Std.Usize
    core.io.error.Error) × Self × (Slice Std.U8))

/-- [alloc::slice::{[T]}::sort_by_key]:
    Source: '/rustc/library/alloc/src/slice.rs', lines 247:4-250:15
    Name pattern: [alloc::slice::{[@T]}::sort_by_key]
    Visibility: public -/
@[rust_fun "alloc::slice::{[@T]}::sort_by_key"]
axiom alloc.slice.Slice.sort_by_key
  {T : Type _} {K : Type _} {F : Type _}
  (coreopsfunctionFnMutFTupleShared0TKInst : core.ops.function.FnMut F T K)
  (corecmpOrdInst : core.cmp.Ord K) :
  Slice T → F → Result (Slice T)

/-- [alloc::str::{impl core::borrow::Borrow<str> for alloc::string::String}::borrow]:
    Source: '/rustc/library/alloc/src/str.rs', lines 233:4-233:28
    Name pattern: [alloc::str::{core::borrow::Borrow<alloc::string::String, str>}::borrow]
    Visibility: public -/
@[rust_fun
  "alloc::str::{core::borrow::Borrow<alloc::string::String, str>}::borrow"]
axiom alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  : String → Result Str

/-- [alloc::str::{impl alloc::borrow::ToOwned<alloc::string::String> for str}::to_owned]:
    Source: '/rustc/library/alloc/src/str.rs', lines 252:4-252:32
    Name pattern: [alloc::str::{alloc::borrow::ToOwned<str, alloc::string::String>}::to_owned]
    Visibility: public -/
@[rust_fun
  "alloc::str::{alloc::borrow::ToOwned<str, alloc::string::String>}::to_owned"]
axiom Str.Insts.AllocBorrowToOwnedString.to_owned : Str → Result String

/-- [alloc::string::{impl core::cmp::PartialEq<alloc::string::String> for alloc::string::String}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 350:9-350:18
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
axiom alloc.string.String.Insts.CoreCmpPartialEqString.eq
  : String → String → Result Bool

/-- [alloc::string::{alloc::string::String}::with_capacity]:
    Source: '/rustc/library/alloc/src/string.rs', lines 493:4-493:51
    Name pattern: [alloc::string::{alloc::string::String}::with_capacity]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::with_capacity"]
axiom alloc.string.String.with_capacity : Std.Usize → Result String

/-- [alloc::string::{alloc::string::String}::as_str]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1073:4-1073:38
    Name pattern: [alloc::string::{alloc::string::String}::as_str]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::as_str"]
axiom alloc.string.String.as_str : String → Result Str

/-- [alloc::string::{alloc::string::String}::push_str]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1122:4-1122:44
    Name pattern: [alloc::string::{alloc::string::String}::push_str]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::push_str"]
axiom alloc.string.String.push_str : String → Str → Result String

/-- [alloc::string::{alloc::string::String}::push]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1451:4-1451:36
    Name pattern: [alloc::string::{alloc::string::String}::push]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::push"]
axiom alloc.string.String.push : String → Char → Result String

/-- [alloc::string::{alloc::string::String}::is_empty]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1922:4-1922:40
    Name pattern: [alloc::string::{alloc::string::String}::is_empty]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::String}::is_empty"]
axiom alloc.string.String.is_empty : String → Result Bool

/-- [alloc::string::{impl core::clone::Clone for alloc::string::String}::clone]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2425:4-2425:27
    Name pattern: [alloc::string::{core::clone::Clone<alloc::string::String>}::clone]
    Visibility: public -/
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
axiom alloc.string.String.Insts.CoreCloneClone.clone : String → Result String

/-- [alloc::string::{impl core::cmp::PartialEq<alloc::string::String> for &'_0 str}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2752:12-2752:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/string.rs', lines 2764:0-2764:25
    Name pattern: [alloc::string::{core::cmp::PartialEq<&'0 str, alloc::string::String>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<&'0 str, alloc::string::String>}::eq"]
axiom Shared0Str.Insts.CoreCmpPartialEqString.eq : Str → String → Result Bool

/-- [alloc::string::{impl core::cmp::PartialEq<str> for alloc::borrow::Cow<'_0, str, alloc::string::String>}::ne]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2744:12-2744:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/string.rs', lines 2766:0-2766:30
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::ne]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::ne"]
axiom alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.ne
  : alloc.borrow.Cow Str String → Str → Result Bool

/-- [alloc::string::{impl core::cmp::PartialEq<str> for alloc::borrow::Cow<'_0, str, alloc::string::String>}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2740:12-2740:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/string.rs', lines 2766:0-2766:30
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'0, str, alloc::string::String>, str>}::eq"]
axiom alloc.borrow.Cow0StrString.Insts.CoreCmpPartialEqStr.eq
  : alloc.borrow.Cow Str String → Str → Result Bool

/-- [alloc::string::{impl core::fmt::Display for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2785:4-2785:60
    Name pattern: [alloc::string::{core::fmt::Display<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Display<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDisplay.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::string::{impl core::fmt::Debug for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2793:4-2793:60
    Name pattern: [alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDebug.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::string::{impl core::hash::Hash for alloc::string::String}::hash]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2801:4-2801:51
    Name pattern: [alloc::string::{core::hash::Hash<alloc::string::String>}::hash]
    Visibility: public -/
@[rust_fun "alloc::string::{core::hash::Hash<alloc::string::String>}::hash"]
axiom alloc.string.String.Insts.CoreHashHash.hash
  {H : Type _} (corehashHasherInst : core.hash.Hasher H) :
  String → H → Result H

/-- [alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2896:4-2896:27
    Name pattern: [alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
axiom alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  : String → Result Str

/-- [alloc::string::{impl alloc::string::ToString for T}::to_string]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2965:4-2965:33
    Name pattern: [alloc::string::{alloc::string::ToString<@T>}::to_string]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
axiom alloc.string.ToString.Blanket.to_string
  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String

/-- [alloc::string::{impl core::convert::From<&'_0 str> for alloc::string::String}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3185:4-3185:30
    Name pattern: [alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from"]
axiom alloc.string.String.Insts.CoreConvertFromShared0Str.from
  : Str → Result String

/-- [alloc::string::{impl core::convert::From<alloc::boxed::Box<str>> for alloc::string::String}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3229:4-3229:34
    Name pattern: [alloc::string::{core::convert::From<alloc::string::String, Box<str>>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, Box<str>>}::from"]
axiom alloc.string.String.Insts.CoreConvertFromBoxStr.from
  : Str → Result String

/-- [alloc::sync::{alloc::sync::Arc<T>}::get_mut]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2791:4-2791:53
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::get_mut]
    Visibility: public -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::get_mut"]
axiom alloc.sync.Arc.get_mut
  {T : Type _} (A : Type _) :
  alloc.sync.Arc T → Result ((Option T) × (Option T → alloc.sync.Arc T))

/-- [alloc::sync::{impl core::fmt::Display for alloc::sync::Arc<T>}::fmt]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 3884:4-3884:60
    Name pattern: [alloc::sync::{core::fmt::Display<alloc::sync::Arc<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::sync::{core::fmt::Display<alloc::sync::Arc<@T>>}::fmt"]
axiom alloc.sync.Arc.Insts.CoreFmtDisplay.fmt
  {T : Type _} (A : Type _) (corefmtDisplayInst : core.fmt.Display T) :
  alloc.sync.Arc T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::sync::{impl core::fmt::Debug for alloc::sync::Arc<T>}::fmt]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 3891:4-3891:60
    Name pattern: [alloc::sync::{core::fmt::Debug<alloc::sync::Arc<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::sync::{core::fmt::Debug<alloc::sync::Arc<@T>>}::fmt"]
axiom alloc.sync.Arc.Insts.CoreFmtDebug.fmt
  {T : Type _} (A : Type _) (corefmtDebugInst : core.fmt.Debug T) :
  alloc.sync.Arc T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::sync::{impl core::hash::Hash for alloc::sync::Arc<T>}::hash]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 4033:4-4033:44
    Name pattern: [alloc::sync::{core::hash::Hash<alloc::sync::Arc<@T>>}::hash]
    Visibility: public -/
@[rust_fun "alloc::sync::{core::hash::Hash<alloc::sync::Arc<@T>>}::hash"]
axiom alloc.sync.Arc.Insts.CoreHashHash.hash
  {T : Type _} (A : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  alloc.sync.Arc T → H → Result H

/-- [alloc::sync::{impl core::convert::From<&'_0 str> for alloc::sync::Arc<str>}::from]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 4133:4-4133:32
    Name pattern: [alloc::sync::{core::convert::From<alloc::sync::Arc<str>, &'0 str>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::sync::{core::convert::From<alloc::sync::Arc<str>, &'0 str>}::from"]
axiom alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from
  : Str → Result (alloc.sync.Arc Str)

/-- [alloc::sync::{impl core::convert::From<alloc::string::String> for alloc::sync::Arc<str>}::from]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 4174:4-4174:34
    Name pattern: [alloc::sync::{core::convert::From<alloc::sync::Arc<str>, alloc::string::String>}::from]
    Visibility: public -/
@[rust_fun
  "alloc::sync::{core::convert::From<alloc::sync::Arc<str>, alloc::string::String>}::from"]
axiom alloc.sync.ArcStr.Insts.CoreConvertFromString.from
  : String → Result (alloc.sync.Arc Str)

/-- [alloc::sync::{impl core::convert::AsRef<T> for alloc::sync::Arc<T>}::{impl core::ops::function::FnOnce<(&'_0 alloc::sync::Arc<T>,), &'_0 T> for for<'_0_1> alloc::sync::{impl core::convert::AsRef<T> for alloc::sync::Arc<T>}::as_ref<'_0_1, T, A>}::call_once]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 4383:4-4383:26
    Name pattern: [alloc::sync::{core::convert::AsRef<alloc::sync::Arc<@T>, @T>}::{core::ops::function::FnOnce<@, (&'0 alloc::sync::Arc<@T>), &'0 @T>}::call_once]
    Visibility: public -/
@[rust_fun
  "alloc::sync::{core::convert::AsRef<alloc::sync::Arc<@T>, @T>}::{core::ops::function::FnOnce<@, (&'0 alloc::sync::Arc<@T>), &'0 @T>}::call_once"]
axiom
  alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once
  {T : Type _} (A : Type _) : Unit → alloc.sync.Arc T → Result T

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::next]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 157:4-157:35
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::next]
    Visibility: public -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::next"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {A : Type _} :
  alloc.vec.drain.Drain T A → Result ((Option T) × (alloc.vec.drain.Drain T A))

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::chain]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::chain] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::chain"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.chain
  {T : Type _} {A : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U T Clause0_IntoIter) :
  alloc.vec.drain.Drain T A → U → Result (core.iter.adapters.chain.Chain
    (alloc.vec.drain.Drain T A) Clause0_IntoIter)

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::map]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::map] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::map"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.map
  {T : Type _} {A : Type _} {B : Type _} {F : Type _}
  (coreopsfunctionFnMutFTupleTBInst : core.ops.function.FnMut F T B) :
  alloc.vec.drain.Drain T A → F → Result (core.iter.adapters.map.Map
    (alloc.vec.drain.Drain T A) F)

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::filter]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::filter] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::filter"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.filter
  {T : Type _} {A : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleShared0TBoolInst : core.ops.function.FnMut P T
  Bool) :
  alloc.vec.drain.Drain T A → P → Result (core.iter.adapters.filter.Filter
    (alloc.vec.drain.Drain T A) P)

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::all]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::all] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::all"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.all
  {T : Type _} {A : Type _} {F : Type _} (coreopsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  alloc.vec.drain.Drain T A → F → Result (Bool × (alloc.vec.drain.Drain T A))

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::any]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::any] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::any"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.any
  {T : Type _} {A : Type _} {F : Type _} (coreopsfunctionFnMutFTupleTBoolInst :
  core.ops.function.FnMut F T Bool) :
  alloc.vec.drain.Drain T A → F → Result (Bool × (alloc.vec.drain.Drain T A))

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::find]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::find] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::find"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.find
  {T : Type _} {A : Type _} {P : Type _}
  (coreopsfunctionFnMutPTupleShared0TBoolInst : core.ops.function.FnMut P T
  Bool) :
  alloc.vec.drain.Drain T A → P → Result ((Option T) × (alloc.vec.drain.Drain T
    A))

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::position]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::position] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::position"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.position
  {T : Type _} {A : Type _} {P : Type _} (coreopsfunctionFnMutPTupleTBoolInst :
  core.ops.function.FnMut P T Bool) :
  alloc.vec.drain.Drain T A → P → Result ((Option Std.Usize) ×
    (alloc.vec.drain.Drain T A))

/-- [alloc::vec::drain::{impl core::iter::traits::iterator::Iterator<T> for alloc::vec::drain::Drain<'_0, T, A>}::sum]:
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 153:0-153:50
    Name pattern: [alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::sum] -/
@[rust_fun
  "alloc::vec::drain::{core::iter::traits::iterator::Iterator<alloc::vec::drain::Drain<'0, @T, @A>, @T>}::sum"]
axiom alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.sum
  {T : Type _} {A : Type _} {S : Type _} (coreitertraitsaccumSumInst :
  core.iter.traits.accum.Sum S T) :
  alloc.vec.drain.Drain T A → Result S

/-- [alloc::vec::{alloc::vec::Vec<T>}::capacity]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1444:4-1444:41
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::capacity]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::capacity"]
axiom alloc.vec.Vec.capacity
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result Std.Usize

/-- [alloc::vec::{alloc::vec::Vec<T>}::reserve]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1468:4-1468:48
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::reserve]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::reserve"]
axiom alloc.vec.Vec.reserve
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T)

/-- [alloc::vec::{alloc::vec::Vec<T>}::truncate]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1816:4-1816:42
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::truncate]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::truncate"]
axiom alloc.vec.Vec.truncate
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T)

/-- [alloc::vec::{alloc::vec::Vec<T>}::as_slice]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1856:4-1856:40
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::as_slice]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_slice"]
axiom alloc.vec.Vec.as_slice
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result (Slice T)

/-- [alloc::vec::{alloc::vec::Vec<T>}::as_mut_slice]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1892:4-1892:52
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::as_mut_slice]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_mut_slice"]
axiom alloc.vec.Vec.as_mut_slice
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Result ((Slice T) × (Slice T → alloc.vec.Vec T))

/-- [alloc::vec::{alloc::vec::Vec<T>}::pop]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2901:4-2901:38
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::pop]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
axiom alloc.vec.Vec.pop
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Result ((Option T) × (alloc.vec.Vec T))

/-- [alloc::vec::{alloc::vec::Vec<T>}::append]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2979:4-2979:46
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::append]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::append"]
axiom alloc.vec.Vec.append
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → alloc.vec.Vec T → Result ((alloc.vec.Vec T) ×
    (alloc.vec.Vec T))

/-- [alloc::vec::{alloc::vec::Vec<T>}::drain]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3056:4-3058:30
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::drain]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::drain"]
axiom alloc.vec.Vec.drain
  {T : Type _} (A : Type _) {R : Type _} (coreopsrangeRangeBoundsRUsizeInst :
  core.ops.range.RangeBounds R Std.Usize) :
  alloc.vec.Vec T → R → Result ((alloc.vec.drain.Drain T A) × (alloc.vec.Vec
    T))

/-- [alloc::vec::{alloc::vec::Vec<T>}::clear]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3103:4-3103:27
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::clear]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::clear"]
axiom alloc.vec.Vec.clear
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result (alloc.vec.Vec T)

/-- [alloc::vec::{alloc::vec::Vec<T>}::is_empty]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3160:4-3160:40
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::is_empty]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::is_empty"]
axiom alloc.vec.Vec.is_empty
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result Bool

/-- [alloc::vec::{alloc::vec::Vec<T>}::split_off]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3193:4-3195:17
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::split_off]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::split_off"]
axiom alloc.vec.Vec.split_off
  {T : Type _} {A : Type _} (corecloneCloneInst : core.clone.Clone A) :
  alloc.vec.Vec T → Std.Usize → Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))

/-- [alloc::vec::{impl core::hash::Hash for alloc::vec::Vec<T>}::hash]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3965:4-3965:44
    Name pattern: [alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash]
    Visibility: public -/
@[rust_fun "alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash"]
axiom alloc.vec.Vec.Insts.CoreHashHash.hash
  {T : Type _} (A : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  alloc.vec.Vec T → H → Result H

/-- [alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4088:4-4088:40
    Name pattern: [alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
axiom SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result (core.slice.iter.Iter T)

/-- [alloc::vec::{impl core::iter::traits::collect::IntoIterator::<&_ mut _, &_ mut _, core::slice::iter::IterMut<_, _>><'a, 'a, 'a, T, T> for alloc::vec::Vec<T>}::into_iter]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4098:4-4098:40
    Name pattern: [alloc::vec::{core::iter::traits::collect::IntoIterator<&'a mut alloc::vec::Vec<@T>, &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a mut alloc::vec::Vec<@T>, &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter"]
axiom MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Result ((core.slice.iter.IterMut T) ×
    (core.slice.iter.IterMut T → alloc.vec.Vec T))

/-- [alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4107:4-4107:60
    Name pattern: [alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, @T>}::extend]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, @T>}::extend"]
axiom alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  {T : Type _} (A : Type _) {I : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I T Clause0_IntoIter) :
  alloc.vec.Vec T → I → Result (alloc.vec.Vec T)

/-- [alloc::vec::{impl core::iter::traits::collect::Extend<&'a T> for alloc::vec::Vec<T>}::extend]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4343:4-4343:64
    Name pattern: [alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, &'a @T>}::extend]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::iter::traits::collect::Extend<alloc::vec::Vec<@T>, &'a @T>}::extend"]
axiom alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend
  {T : Type _} (A : Type _) {I : Type _} {Clause1_IntoIter : Type _}
  (coremarkerCopyInst : core.marker.Copy T)
  (coreitertraitscollectIntoIteratorISharedATClause1_IntoIterInst :
  core.iter.traits.collect.IntoIterator I T Clause1_IntoIter) :
  alloc.vec.Vec T → I → Result (alloc.vec.Vec T)

/-- [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4417:4-4417:26
    Name pattern: [alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
axiom alloc.vec.Vec.Insts.CoreDefaultDefault.default
  (T : Type _) : Result (alloc.vec.Vec T)

/-- [alloc::vec::partial_eq::{impl core::cmp::PartialEq<&'_0 [U]> for alloc::vec::Vec<T>}::ne]:
    Source: '/rustc/library/alloc/src/vec/partial_eq.rs', lines 17:12-17:46; this code is generated from a macro invocation at: '/rustc/library/alloc/src/vec/partial_eq.rs', lines 23:0-23:171
    Name pattern: [alloc::vec::partial_eq::{core::cmp::PartialEq<alloc::vec::Vec<@T>, &'0 [@U]>}::ne]
    Visibility: public -/
@[rust_fun
  "alloc::vec::partial_eq::{core::cmp::PartialEq<alloc::vec::Vec<@T>, &'0 [@U]>}::ne"]
axiom alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne
  {T : Type _} {U : Type _} (A : Type _) (corecmpPartialEqInst :
  core.cmp.PartialEq T U) :
  alloc.vec.Vec T → Slice U → Result Bool

/-- [memchr::memchr::memchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 27:0-27:59
    Name pattern: [memchr::memchr::memchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memchr"]
axiom memchr.memchr.memchr : Std.U8 → Slice Std.U8 → Result (Option Std.Usize)

/-- [memchr::memchr::memrchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 59:0-59:60
    Name pattern: [memchr::memchr::memrchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memrchr"]
axiom memchr.memchr.memrchr : Std.U8 → Slice Std.U8 → Result (Option Std.Usize)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 50:4-50:53
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::alloc_zeroed]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 55:4-55:60
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::alloc_zeroed"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.alloc_zeroed
  : mimalloc.MiMalloc → core.alloc.layout.Layout → Result (MutRawPtr Std.U8)

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::dealloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 60:4-60:59
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::dealloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.dealloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Result Unit

/-- [mimalloc::{impl core::alloc::global::GlobalAlloc for mimalloc::MiMalloc}::realloc]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/mimalloc-0.1.52/src/lib.rs', lines 65:4-65:86
    Name pattern: [mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc]
    Visibility: public -/
@[rust_fun
  "mimalloc::{core::alloc::global::GlobalAlloc<mimalloc::MiMalloc>}::realloc"]
axiom mimalloc.MiMalloc.Insts.CoreAllocGlobalGlobalAlloc.realloc
  :
  mimalloc.MiMalloc → MutRawPtr Std.U8 → core.alloc.layout.Layout → Std.Usize →
    Result (MutRawPtr Std.U8)

/-- [num_bigint::biguint::addition::{impl core::ops::arith::Add<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for &'_0 num_bigint::biguint::BigUint}::add]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/macros.rs', lines 87:12-87:49; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/addition.rs', lines 90:0-90:68
    Name pattern: [num_bigint::biguint::addition::{core::ops::arith::Add<&'0 num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::add]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::addition::{core::ops::arith::Add<&'0 num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::add"]
axiom Shared0BigUint.Insts.CoreOpsArithAddBigUintBigUint.add
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::addition::{impl core::ops::arith::Add<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::add]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/macros.rs', lines 55:12-55:49; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/addition.rs', lines 90:0-90:68
    Name pattern: [num_bigint::biguint::addition::{core::ops::arith::Add<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::add]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::addition::{core::ops::arith::Add<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::add"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsArithAddBigUintBigUint.add
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::addition::{impl core::ops::arith::Add<u64, num_bigint::biguint::BigUint> for &'_0 num_bigint::biguint::BigUint}::add]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/macros.rs', lines 272:12-272:52; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/addition.rs', lines 121:0-121:80
    Name pattern: [num_bigint::biguint::addition::{core::ops::arith::Add<&'0 num_bigint::biguint::BigUint, u64, num_bigint::biguint::BigUint>}::add]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::addition::{core::ops::arith::Add<&'0 num_bigint::biguint::BigUint, u64, num_bigint::biguint::BigUint>}::add"]
axiom Shared0BigUint.Insts.CoreOpsArithAddU64BigUint.add
  : num_bigint.biguint.BigUint → Std.U64 → Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::bits::{impl core::ops::bit::BitAnd<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::bitand]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/macros.rs', lines 41:12-41:49; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/bits.rs', lines 5:0-5:55
    Name pattern: [num_bigint::biguint::bits::{core::ops::bit::BitAnd<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitand]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::bits::{core::ops::bit::BitAnd<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitand"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsBitBitAndBigUintBigUint.bitand
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::bits::{impl core::ops::bit::BitOr<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::bitor]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/macros.rs', lines 55:12-55:49; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/bits.rs', lines 46:0-46:72
    Name pattern: [num_bigint::biguint::bits::{core::ops::bit::BitOr<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitor]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::bits::{core::ops::bit::BitOr<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitor"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsBitBitOrBigUintBigUint.bitor
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::bits::{impl core::ops::bit::BitXor<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::bitxor]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/macros.rs', lines 55:12-55:49; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/bits.rs', lines 70:0-70:74
    Name pattern: [num_bigint::biguint::bits::{core::ops::bit::BitXor<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitxor]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::bits::{core::ops::bit::BitXor<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::bitxor"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsBitBitXorBigUintBigUint.bitxor
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::convert::{impl core::str::traits::FromStr<num_bigint::ParseBigIntError> for num_bigint::biguint::BigUint}::from_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/convert.rs', lines 26:4-26:61
    Name pattern: [num_bigint::biguint::convert::{core::str::traits::FromStr<num_bigint::biguint::BigUint, num_bigint::ParseBigIntError>}::from_str]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::convert::{core::str::traits::FromStr<num_bigint::biguint::BigUint, num_bigint::ParseBigIntError>}::from_str"]
axiom
  num_bigint.biguint.BigUint.Insts.CoreStrTraitsFromStrParseBigIntError.from_str
  :
  Str → Result (core.result.Result num_bigint.biguint.BigUint
    num_bigint.ParseBigIntError)

/-- [num_traits::cast::ToPrimitive::to_u32]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-traits-0.2.19/src/cast.rs', lines 85:4-85:35
    Name pattern: [num_traits::cast::ToPrimitive::to_u32]
    Visibility: public -/
@[trait_default, rust_fun "num_traits::cast::ToPrimitive::to_u32"]
axiom num_traits.cast.ToPrimitive.to_u32.default
  {Self : Type _} (ToPrimitiveInst : num_traits.cast.ToPrimitive Self) :
  Self → Result (Option Std.U32)

/-- [num_bigint::biguint::convert::{impl num_traits::cast::ToPrimitive for num_bigint::biguint::BigUint}::to_u64]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/convert.rs', lines 324:4-324:35
    Name pattern: [num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_u64]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_u64"]
axiom num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u64
  : num_bigint.biguint.BigUint → Result (Option Std.U64)

/-- [num_bigint::biguint::convert::{impl num_traits::cast::ToPrimitive for num_bigint::biguint::BigUint}::to_i64]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/convert.rs', lines 313:4-313:35
    Name pattern: [num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_i64]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_i64"]
axiom num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_i64
  : num_bigint.biguint.BigUint → Result (Option Std.I64)

/-- [num_bigint::biguint::convert::{impl num_traits::cast::ToPrimitive for num_bigint::biguint::BigUint}::to_u32]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/convert.rs', lines 311:0-311:28
    Name pattern: [num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_u32] -/
@[rust_fun
  "num_bigint::biguint::convert::{num_traits::cast::ToPrimitive<num_bigint::biguint::BigUint>}::to_u32"]
axiom num_bigint.biguint.BigUint.Insts.Num_traitsCastToPrimitive.to_u32
  : num_bigint.biguint.BigUint → Result (Option Std.U32)

/-- [num_bigint::biguint::convert::{impl core::convert::From<u32> for num_bigint::biguint::BigUint}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/convert.rs', lines 495:4-495:27
    Name pattern: [num_bigint::biguint::convert::{core::convert::From<num_bigint::biguint::BigUint, u32>}::from]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::convert::{core::convert::From<num_bigint::biguint::BigUint, u32>}::from"]
axiom num_bigint.biguint.BigUint.Insts.CoreConvertFromU32.from
  : Std.U32 → Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::convert::{impl core::convert::From<u64> for num_bigint::biguint::BigUint}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/convert.rs', lines 504:4-504:27
    Name pattern: [num_bigint::biguint::convert::{core::convert::From<num_bigint::biguint::BigUint, u64>}::from]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::convert::{core::convert::From<num_bigint::biguint::BigUint, u64>}::from"]
axiom num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from
  : Std.U64 → Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::division::{impl core::ops::arith::Div<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::div]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/division.rs', lines 456:4-456:43
    Name pattern: [num_bigint::biguint::division::{core::ops::arith::Div<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::div]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::division::{core::ops::arith::Div<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::div"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsArithDivBigUintBigUint.div
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::division::{impl core::ops::arith::Rem<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::rem]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/division.rs', lines 610:4-610:43
    Name pattern: [num_bigint::biguint::division::{core::ops::arith::Rem<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::rem]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::division::{core::ops::arith::Rem<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::rem"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsArithRemBigUintBigUint.rem
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::multiplication::{impl core::ops::arith::Mul<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/multiplication.rs', lines 474:12-474:50; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/multiplication.rs', lines 488:0-493:1
    Name pattern: [num_bigint::biguint::multiplication::{core::ops::arith::Mul<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::mul]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::multiplication::{core::ops::arith::Mul<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::mul"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::shift::{impl core::ops::bit::Shl<u32, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::shl]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/shift.rs', lines 134:12-134:46; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/shift.rs', lines 182:0-182:46
    Name pattern: [num_bigint::biguint::shift::{core::ops::bit::Shl<num_bigint::biguint::BigUint, u32, num_bigint::biguint::BigUint>}::shl]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::shift::{core::ops::bit::Shl<num_bigint::biguint::BigUint, u32, num_bigint::biguint::BigUint>}::shl"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsBitShlU32BigUint.shl
  : num_bigint.biguint.BigUint → Std.U32 → Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::subtraction::{impl core::ops::arith::Sub<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::sub]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/macros.rs', lines 41:12-41:49; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/subtraction.rs', lines 109:0-109:49
    Name pattern: [num_bigint::biguint::subtraction::{core::ops::arith::Sub<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::sub]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::subtraction::{core::ops::arith::Sub<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::sub"]
axiom num_bigint.biguint.BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::subtraction::{impl core::ops::arith::Sub<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint> for &'_0 num_bigint::biguint::BigUint}::sub]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint/subtraction.rs', lines 131:4-131:47
    Name pattern: [num_bigint::biguint::subtraction::{core::ops::arith::Sub<&'0 num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::sub]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::subtraction::{core::ops::arith::Sub<&'0 num_bigint::biguint::BigUint, num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::sub"]
axiom Shared0BigUint.Insts.CoreOpsArithSubBigUintBigUint.sub
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::{impl core::clone::Clone for num_bigint::biguint::BigUint}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 54:4-54:27
    Name pattern: [num_bigint::biguint::{core::clone::Clone<num_bigint::biguint::BigUint>}::clone]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{core::clone::Clone<num_bigint::biguint::BigUint>}::clone"]
axiom num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone
  : num_bigint.biguint.BigUint → Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::{impl core::hash::Hash for num_bigint::biguint::BigUint}::hash]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 68:4-68:50
    Name pattern: [num_bigint::biguint::{core::hash::Hash<num_bigint::biguint::BigUint>}::hash]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{core::hash::Hash<num_bigint::biguint::BigUint>}::hash"]
axiom num_bigint.biguint.BigUint.Insts.CoreHashHash.hash
  {H : Type _} (corehashHasherInst : core.hash.Hasher H) :
  num_bigint.biguint.BigUint → H → Result H

/-- [num_bigint::biguint::{impl core::cmp::PartialEq<num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 76:4-76:41
    Name pattern: [num_bigint::biguint::{core::cmp::PartialEq<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::eq]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{core::cmp::PartialEq<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::eq"]
axiom num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq
  : num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result Bool

/-- [num_bigint::biguint::{impl core::cmp::PartialOrd<num_bigint::biguint::BigUint> for num_bigint::biguint::BigUint}::partial_cmp]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 86:4-86:62
    Name pattern: [num_bigint::biguint::{core::cmp::PartialOrd<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{core::cmp::PartialOrd<num_bigint::biguint::BigUint, num_bigint::biguint::BigUint>}::partial_cmp"]
axiom num_bigint.biguint.BigUint.Insts.CoreCmpPartialOrdBigUint.partial_cmp
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result (Option
    Ordering)

/-- [num_bigint::biguint::{impl core::fmt::Debug for num_bigint::biguint::BigUint}::fmt]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 116:4-116:60
    Name pattern: [num_bigint::biguint::{core::fmt::Debug<num_bigint::biguint::BigUint>}::fmt]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{core::fmt::Debug<num_bigint::biguint::BigUint>}::fmt"]
axiom num_bigint.biguint.BigUint.Insts.CoreFmtDebug.fmt
  :
  num_bigint.biguint.BigUint → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [num_bigint::biguint::{impl core::fmt::Display for num_bigint::biguint::BigUint}::fmt]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 122:4-122:60
    Name pattern: [num_bigint::biguint::{core::fmt::Display<num_bigint::biguint::BigUint>}::fmt]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{core::fmt::Display<num_bigint::biguint::BigUint>}::fmt"]
axiom num_bigint.biguint.BigUint.Insts.CoreFmtDisplay.fmt
  :
  num_bigint.biguint.BigUint → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [num_bigint::biguint::{impl num_traits::identities::Zero for num_bigint::biguint::BigUint}::zero]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 155:4-155:24
    Name pattern: [num_bigint::biguint::{num_traits::identities::Zero<num_bigint::biguint::BigUint>}::zero]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{num_traits::identities::Zero<num_bigint::biguint::BigUint>}::zero"]
axiom num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.zero
  : Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::{impl num_traits::identities::Zero for num_bigint::biguint::BigUint}::is_zero]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 165:4-165:29
    Name pattern: [num_bigint::biguint::{num_traits::identities::Zero<num_bigint::biguint::BigUint>}::is_zero]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{num_traits::identities::Zero<num_bigint::biguint::BigUint>}::is_zero"]
axiom num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesZero.is_zero
  : num_bigint.biguint.BigUint → Result Bool

/-- [num_bigint::biguint::{impl num_traits::identities::One for num_bigint::biguint::BigUint}::one]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 183:4-183:23
    Name pattern: [num_bigint::biguint::{num_traits::identities::One<num_bigint::biguint::BigUint>}::one]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{num_traits::identities::One<num_bigint::biguint::BigUint>}::one"]
axiom num_bigint.biguint.BigUint.Insts.Num_traitsIdentitiesOne.one
  : Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::{impl num_integer::Integer<num_bigint::ParseBigIntError> for num_bigint::biguint::BigUint}::gcd]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 241:4-241:39
    Name pattern: [num_bigint::biguint::{num_integer::Integer<num_bigint::biguint::BigUint, num_bigint::ParseBigIntError>}::gcd]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{num_integer::Integer<num_bigint::biguint::BigUint, num_bigint::ParseBigIntError>}::gcd"]
axiom num_bigint.biguint.BigUint.Insts.Num_integerIntegerParseBigIntError.gcd
  :
  num_bigint.biguint.BigUint → num_bigint.biguint.BigUint → Result
    num_bigint.biguint.BigUint

/-- [num_bigint::biguint::{num_bigint::biguint::BigUint}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 569:4-569:43
    Name pattern: [num_bigint::biguint::{num_bigint::biguint::BigUint}::new]
    Visibility: public -/
@[rust_fun "num_bigint::biguint::{num_bigint::biguint::BigUint}::new"]
axiom num_bigint.biguint.BigUint.new
  : alloc.vec.Vec Std.U32 → Result num_bigint.biguint.BigUint

/-- [num_bigint::biguint::{num_bigint::biguint::BigUint}::to_u32_digits]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 771:4-771:43
    Name pattern: [num_bigint::biguint::{num_bigint::biguint::BigUint}::to_u32_digits]
    Visibility: public -/
@[rust_fun
  "num_bigint::biguint::{num_bigint::biguint::BigUint}::to_u32_digits"]
axiom num_bigint.biguint.BigUint.to_u32_digits
  : num_bigint.biguint.BigUint → Result (alloc.vec.Vec Std.U32)

/-- [num_bigint::biguint::{num_bigint::biguint::BigUint}::pow]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 902:4-902:44
    Name pattern: [num_bigint::biguint::{num_bigint::biguint::BigUint}::pow]
    Visibility: public -/
@[rust_fun "num_bigint::biguint::{num_bigint::biguint::BigUint}::pow"]
axiom num_bigint.biguint.BigUint.pow
  : num_bigint.biguint.BigUint → Std.U32 → Result num_bigint.biguint.BigUint

/-- [num_bigint::{impl core::fmt::Debug for num_bigint::ParseBigIntError}::fmt]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/lib.rs', lines 128:9-128:14
    Name pattern: [num_bigint::{core::fmt::Debug<num_bigint::ParseBigIntError>}::fmt]
    Visibility: public -/
@[rust_fun "num_bigint::{core::fmt::Debug<num_bigint::ParseBigIntError>}::fmt"]
axiom num_bigint.ParseBigIntError.Insts.CoreFmtDebug.fmt
  :
  num_bigint.ParseBigIntError → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- [rustc_hash::{impl core::hash::Hasher for rustc_hash::FxHasher}::finish]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 166:4-166:27
    Name pattern: [rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::finish]
    Visibility: public -/
@[rust_fun "rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::finish"]
axiom rustc_hash.FxHasher.Insts.CoreHashHasher.finish
  : rustc_hash.FxHasher → Result Std.U64

/-- [rustc_hash::{impl core::hash::Hasher for rustc_hash::FxHasher}::write]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 104:4-104:37
    Name pattern: [rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::write]
    Visibility: public -/
@[rust_fun "rustc_hash::{core::hash::Hasher<rustc_hash::FxHasher>}::write"]
axiom rustc_hash.FxHasher.Insts.CoreHashHasher.write
  : rustc_hash.FxHasher → Slice Std.U8 → Result rustc_hash.FxHasher

/-- [rustc_hash::{impl core::clone::Clone for rustc_hash::FxBuildHasher}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 317:15-317:20
    Name pattern: [rustc_hash::{core::clone::Clone<rustc_hash::FxBuildHasher>}::clone]
    Visibility: public -/
@[rust_fun
  "rustc_hash::{core::clone::Clone<rustc_hash::FxBuildHasher>}::clone"]
axiom rustc_hash.FxBuildHasher.Insts.CoreCloneClone.clone
  : rustc_hash.FxBuildHasher → Result rustc_hash.FxBuildHasher

/-- [rustc_hash::{impl core::default::Default for rustc_hash::FxBuildHasher}::default]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 318:44-318:51
    Name pattern: [rustc_hash::{core::default::Default<rustc_hash::FxBuildHasher>}::default]
    Visibility: public -/
@[rust_fun
  "rustc_hash::{core::default::Default<rustc_hash::FxBuildHasher>}::default"]
axiom rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default
  : Result rustc_hash.FxBuildHasher

/-- [rustc_hash::{impl core::hash::BuildHasher<rustc_hash::FxHasher> for rustc_hash::FxBuildHasher}::build_hasher]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 324:4-324:38
    Name pattern: [rustc_hash::{core::hash::BuildHasher<rustc_hash::FxBuildHasher, rustc_hash::FxHasher>}::build_hasher]
    Visibility: public -/
@[rust_fun
  "rustc_hash::{core::hash::BuildHasher<rustc_hash::FxBuildHasher, rustc_hash::FxHasher>}::build_hasher"]
axiom rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher.build_hasher
  : rustc_hash.FxBuildHasher → Result rustc_hash.FxHasher

/-- [serde_json::de::from_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/de.rs', lines 2709:0-2711:27
    Name pattern: [serde_json::de::from_str]
    Visibility: public -/
@[rust_fun "serde_json::de::from_str"]
axiom serde_json.de.from_str
  {T : Type _} (serde_coredeDeserializeInst : serde_core.de.Deserialize T) :
  Str → Result (core.result.Result T serde_json.error.Error)

/-- [serde_json::error::{impl core::fmt::Display for serde_json::error::Error}::fmt]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/error.rs', lines 400:4-400:56
    Name pattern: [serde_json::error::{core::fmt::Display<serde_json::error::Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "serde_json::error::{core::fmt::Display<serde_json::error::Error>}::fmt"]
axiom serde_json.error.Error.Insts.CoreFmtDisplay.fmt
  :
  serde_json.error.Error → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::contains_key]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/map.rs', lines 96:4-99:36
    Name pattern: [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::contains_key]
    Visibility: public -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::contains_key"]
axiom serde_json.map.MapStringValue.contains_key
  {Q : Type _} (coreborrowBorrowStringQInst : core.borrow.Borrow String Q)
  (corecmpOrdInst : core.cmp.Ord Q) (corecmpEqInst : core.cmp.Eq Q)
  (corehashHashInst : core.hash.Hash Q) :
  serde_json.map.Map String serde_json.value.Value → Q → Result Bool

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::len]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/map.rs', lines 301:4-301:30
    Name pattern: [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::len]
    Visibility: public -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::len"]
axiom serde_json.map.MapStringValue.len
  : serde_json.map.Map String serde_json.value.Value → Result Std.Usize

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/map.rs', lines 313:4-313:30
    Name pattern: [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::iter]
    Visibility: public -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::iter"]
axiom serde_json.map.MapStringValue.iter
  :
  serde_json.map.Map String serde_json.value.Value → Result serde_json.map.Iter

/-- [serde_json::map::{impl core::iter::traits::iterator::Iterator<(&'a alloc::string::String, &'a serde_json::value::Value)> for serde_json::map::Iter<'a>}::next]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/map.rs', lines 582:12-582:52; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/map.rs', lines 1077:0-1077:57
    Name pattern: [serde_json::map::{core::iter::traits::iterator::Iterator<serde_json::map::Iter<'a>, (&'a alloc::string::String, &'a serde_json::value::Value)>}::next]
    Visibility: public -/
@[rust_fun
  "serde_json::map::{core::iter::traits::iterator::Iterator<serde_json::map::Iter<'a>, (&'a alloc::string::String, &'a serde_json::value::Value)>}::next"]
axiom
  serde_json.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next
  :
  serde_json.map.Iter → Result ((Option (String × serde_json.value.Value)) ×
    serde_json.map.Iter)

/-- [serde_json::number::{impl core::fmt::Display for serde_json::number::Number}::fmt]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/number.rs', lines 361:4-361:64
    Name pattern: [serde_json::number::{core::fmt::Display<serde_json::number::Number>}::fmt]
    Visibility: public -/
@[rust_fun
  "serde_json::number::{core::fmt::Display<serde_json::number::Number>}::fmt"]
axiom serde_json.number.Number.Insts.CoreFmtDisplay.fmt
  :
  serde_json.number.Number → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- [serde_json::value::de::{impl serde_core::de::Deserialize<'de> for serde_json::value::Value}::deserialize]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/de.rs', lines 24:4-26:36
    Name pattern: [serde_json::value::de::{serde_core::de::Deserialize<'de, serde_json::value::Value>}::deserialize]
    Visibility: public -/
@[rust_fun
  "serde_json::value::de::{serde_core::de::Deserialize<'de, serde_json::value::Value>}::deserialize"]
axiom serde_json.value.Value.Insts.Serde_coreDeDeserialize.deserialize
  {D : Type _} {Clause0_Error : Type _} (serde_coredeDeserializerInst :
  serde_core.de.Deserializer D Clause0_Error) :
  D → Result (core.result.Result serde_json.value.Value Clause0_Error)

/-- [serde_json::value::index::{impl serde_json::value::index::Index for str}::index_or_insert]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/index.rs', lines 96:4-96:68
    Name pattern: [serde_json::value::index::{serde_json::value::index::Index<str>}::index_or_insert]
    Visibility: public -/
@[rust_fun
  "serde_json::value::index::{serde_json::value::index::Index<str>}::index_or_insert"]
axiom Str.Insts.Serde_jsonValueIndexIndex.index_or_insert
  :
  Str → serde_json.value.Value → Result (serde_json.value.Value ×
    (serde_json.value.Value → serde_json.value.Value))

/-- [serde_json::value::index::{impl serde_json::value::index::Index for str}::index_into_mut]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/index.rs', lines 90:4-90:75
    Name pattern: [serde_json::value::index::{serde_json::value::index::Index<str>}::index_into_mut]
    Visibility: public -/
@[rust_fun
  "serde_json::value::index::{serde_json::value::index::Index<str>}::index_into_mut"]
axiom Str.Insts.Serde_jsonValueIndexIndex.index_into_mut
  :
  Str → serde_json.value.Value → Result ((Option serde_json.value.Value) ×
    (Option serde_json.value.Value → serde_json.value.Value))

/-- [serde_json::value::index::{impl serde_json::value::index::Index for str}::index_into]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/index.rs', lines 84:4-84:63
    Name pattern: [serde_json::value::index::{serde_json::value::index::Index<str>}::index_into]
    Visibility: public -/
@[rust_fun
  "serde_json::value::index::{serde_json::value::index::Index<str>}::index_into"]
axiom Str.Insts.Serde_jsonValueIndexIndex.index_into
  : Str → serde_json.value.Value → Result (Option serde_json.value.Value)

/-- [serde_json::value::index::{impl serde_json::value::index::Index for &'_0 T}::index_or_insert]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/index.rs', lines 129:4-129:68
    Name pattern: [serde_json::value::index::{serde_json::value::index::Index<&'0 @T>}::index_or_insert]
    Visibility: public -/
@[rust_fun
  "serde_json::value::index::{serde_json::value::index::Index<&'0 @T>}::index_or_insert"]
axiom Shared0T.Insts.Serde_jsonValueIndexIndex.index_or_insert
  {T : Type _} (IndexInst : serde_json.value.index.Index T) :
  T → serde_json.value.Value → Result (serde_json.value.Value ×
    (serde_json.value.Value → serde_json.value.Value))

/-- [serde_json::value::index::{impl serde_json::value::index::Index for &'_0 T}::index_into_mut]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/index.rs', lines 126:4-126:75
    Name pattern: [serde_json::value::index::{serde_json::value::index::Index<&'0 @T>}::index_into_mut]
    Visibility: public -/
@[rust_fun
  "serde_json::value::index::{serde_json::value::index::Index<&'0 @T>}::index_into_mut"]
axiom Shared0T.Insts.Serde_jsonValueIndexIndex.index_into_mut
  {T : Type _} (IndexInst : serde_json.value.index.Index T) :
  T → serde_json.value.Value → Result ((Option serde_json.value.Value) ×
    (Option serde_json.value.Value → serde_json.value.Value))

/-- [serde_json::value::index::{impl serde_json::value::index::Index for &'_0 T}::index_into]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/index.rs', lines 123:4-123:63
    Name pattern: [serde_json::value::index::{serde_json::value::index::Index<&'0 @T>}::index_into]
    Visibility: public -/
@[rust_fun
  "serde_json::value::index::{serde_json::value::index::Index<&'0 @T>}::index_into"]
axiom Shared0T.Insts.Serde_jsonValueIndexIndex.index_into
  {T : Type _} (IndexInst : serde_json.value.index.Index T) :
  T → serde_json.value.Value → Result (Option serde_json.value.Value)

/-- [serde_json::value::{serde_json::value::Value}::get]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/mod.rs', lines 305:4-305:59
    Name pattern: [serde_json::value::{serde_json::value::Value}::get]
    Visibility: public -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::get"]
axiom serde_json.value.Value.get
  {I : Type _} (indexIndexInst : serde_json.value.index.Index I) :
  serde_json.value.Value → I → Result (Option serde_json.value.Value)

/-- [serde_json::value::{serde_json::value::Value}::as_object]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/mod.rs', lines 366:4-366:58
    Name pattern: [serde_json::value::{serde_json::value::Value}::as_object]
    Visibility: public -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_object"]
axiom serde_json.value.Value.as_object
  :
  serde_json.value.Value → Result (Option (serde_json.map.Map String
    serde_json.value.Value))

/-- [serde_json::value::{serde_json::value::Value}::as_array]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/mod.rs', lines 425:4-425:49
    Name pattern: [serde_json::value::{serde_json::value::Value}::as_array]
    Visibility: public -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_array"]
axiom serde_json.value.Value.as_array
  :
  serde_json.value.Value → Result (Option (alloc.vec.Vec
    serde_json.value.Value))

/-- [serde_json::value::{serde_json::value::Value}::as_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/mod.rs', lines 492:4-492:40
    Name pattern: [serde_json::value::{serde_json::value::Value}::as_str]
    Visibility: public -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_str"]
axiom serde_json.value.Value.as_str
  : serde_json.value.Value → Result (Option Str)

/-- [serde_json::value::{serde_json::value::Value}::as_number]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/mod.rs', lines 533:4-533:46
    Name pattern: [serde_json::value::{serde_json::value::Value}::as_number]
    Visibility: public -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_number"]
axiom serde_json.value.Value.as_number
  : serde_json.value.Value → Result (Option serde_json.number.Number)

/-- [serde_json::value::{serde_json::value::Value}::as_u64]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/mod.rs', lines 650:4-650:39
    Name pattern: [serde_json::value::{serde_json::value::Value}::as_u64]
    Visibility: public -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_u64"]
axiom serde_json.value.Value.as_u64
  : serde_json.value.Value → Result (Option Std.U64)

/-- [serde_json::value::{serde_json::value::Value}::as_bool]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/mod.rs', lines 708:4-708:41
    Name pattern: [serde_json::value::{serde_json::value::Value}::as_bool]
    Visibility: public -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_bool"]
axiom serde_json.value.Value.as_bool
  : serde_json.value.Value → Result (Option Bool)

/-- [serde_json::value::partial_eq::{impl core::cmp::PartialEq<str> for serde_json::value::Value}::eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/value/partial_eq.rs', lines 32:4-32:37
    Name pattern: [serde_json::value::partial_eq::{core::cmp::PartialEq<serde_json::value::Value, str>}::eq]
    Visibility: public -/
@[rust_fun
  "serde_json::value::partial_eq::{core::cmp::PartialEq<serde_json::value::Value, str>}::eq"]
axiom serde_json.value.Value.Insts.CoreCmpPartialEqStr.eq
  : serde_json.value.Value → Str → Result Bool

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 849:4-849:31
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::new]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::new"]
axiom smallvec.SmallVec.new
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  Result (smallvec.SmallVec A Clause0_Item)

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::with_capacity]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 878:4-878:42
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::with_capacity]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::with_capacity"]
axiom smallvec.SmallVec.with_capacity
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  Std.Usize → Result (smallvec.SmallVec A Clause0_Item)

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::len]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1030:4-1030:30
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::len]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::len"]
axiom smallvec.SmallVec.len
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result Std.Usize

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::push]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1215:4-1215:42
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::push]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::push"]
axiom smallvec.SmallVec.push
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Clause0_Item → Result (smallvec.SmallVec A
    Clause0_Item)

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::clear]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1463:4-1463:27
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::clear]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::clear"]
axiom smallvec.SmallVec.clear
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (smallvec.SmallVec A Clause0_Item)

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::from_slice]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 1968:4-1968:48
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::from_slice]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::from_slice"]
axiom smallvec.SmallVec.from_slice
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) (coremarkerCopyInst : core.marker.Copy Clause0_Item) :
  Slice Clause0_Item → Result (smallvec.SmallVec A Clause0_Item)

/-- [smallvec::{smallvec::SmallVec<A, Clause0_Item>}::extend_from_slice]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2021:4-2021:58
    Name pattern: [smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::extend_from_slice]
    Visibility: public -/
@[rust_fun
  "smallvec::{smallvec::SmallVec<@A, @Clause0_Item>}::extend_from_slice"]
axiom smallvec.SmallVec.extend_from_slice
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) (coremarkerCopyInst : core.marker.Copy Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Slice Clause0_Item → Result
    (smallvec.SmallVec A Clause0_Item)

/-- [smallvec::{impl core::ops::deref::Deref<[Clause0_Item]> for smallvec::SmallVec<A, Clause0_Item>}::deref]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2077:4-2077:33
    Name pattern: [smallvec::{core::ops::deref::Deref<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::ops::deref::Deref<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref"]
axiom smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (Slice Clause0_Item)

/-- [smallvec::{impl core::ops::deref::DerefMut<[Clause0_Item]> for smallvec::SmallVec<A, Clause0_Item>}::deref_mut]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2087:4-2087:45
    Name pattern: [smallvec::{core::ops::deref::DerefMut<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref_mut]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::ops::deref::DerefMut<smallvec::SmallVec<@A, @Clause0_Item>, [@Clause0_Item]>}::deref_mut"]
axiom smallvec.SmallVec.Insts.CoreOpsDerefDerefMutSlice.deref_mut
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result ((Slice Clause0_Item) × (Slice
    Clause0_Item → smallvec.SmallVec A Clause0_Item))

/-- [smallvec::{impl core::ops::index::Index<I, Clause1_Output> for smallvec::SmallVec<A, Clause0_Item>}::index]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2287:4-2287:43
    Name pattern: [smallvec::{core::ops::index::Index<smallvec::SmallVec<@A, @Clause0_Item>, @I, @Clause1_Output>}::index]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::ops::index::Index<smallvec::SmallVec<@A, @Clause0_Item>, @I, @Clause1_Output>}::index"]
axiom smallvec.SmallVec.Insts.CoreOpsIndexIndex.index
  {A : Type _} {I : Type _} {Clause0_Item : Type _} {Clause1_Output : Type _}
  (ArrayInst : smallvec.Array A Clause0_Item)
  (coresliceindexSliceIndexISliceClause1_OutputInst :
  core.slice.index.SliceIndex I (Slice Clause0_Item) Clause1_Output) :
  smallvec.SmallVec A Clause0_Item → I → Result Clause1_Output

/-- [smallvec::{impl core::iter::traits::collect::FromIterator<Clause0_Item> for smallvec::SmallVec<A, Clause0_Item>}::from_iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2310:4-2310:77
    Name pattern: [smallvec::{core::iter::traits::collect::FromIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item>}::from_iter]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::collect::FromIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item>}::from_iter"]
axiom smallvec.SmallVec.Insts.CoreIterTraitsCollectFromIterator.from_iter
  {A : Type _} {I : Type _} {Clause0_Item : Type _} {Clause1_IntoIter : Type _}
  (ArrayInst : smallvec.Array A Clause0_Item)
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I Clause0_Item Clause1_IntoIter) :
  I → Result (smallvec.SmallVec A Clause0_Item)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::next]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2494:4-2494:41
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::next]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::next"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.IntoIter A Clause0_Item → Result ((Option Clause0_Item) ×
    (smallvec.IntoIter A Clause0_Item))

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::chain]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::chain] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::chain"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.chain
  {A : Type _} {Clause0_Item : Type _} {U : Type _} {Clause0_IntoIter : Type _}
  (ArrayInst : smallvec.Array A Clause0_Item)
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator U Clause0_Item Clause0_IntoIter) :
  smallvec.IntoIter A Clause0_Item → U → Result (core.iter.adapters.chain.Chain
    (smallvec.IntoIter A Clause0_Item) Clause0_IntoIter)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::map]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::map] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::map"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.map
  {A : Type _} {Clause0_Item : Type _} {B : Type _} {F : Type _} (ArrayInst :
  smallvec.Array A Clause0_Item) (coreopsfunctionFnMutFTupleClause0_ItemBInst :
  core.ops.function.FnMut F Clause0_Item B) :
  smallvec.IntoIter A Clause0_Item → F → Result (core.iter.adapters.map.Map
    (smallvec.IntoIter A Clause0_Item) F)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::filter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::filter] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::filter"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.filter
  {A : Type _} {Clause0_Item : Type _} {P : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutPTupleSharedClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → P → Result
    (core.iter.adapters.filter.Filter (smallvec.IntoIter A Clause0_Item) P)

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::all]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::all] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::all"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.all
  {A : Type _} {Clause0_Item : Type _} {F : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutFTupleClause0_ItemBoolInst :
  core.ops.function.FnMut F Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → F → Result (Bool × (smallvec.IntoIter A
    Clause0_Item))

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::any]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::any] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::any"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.any
  {A : Type _} {Clause0_Item : Type _} {F : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutFTupleClause0_ItemBoolInst :
  core.ops.function.FnMut F Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → F → Result (Bool × (smallvec.IntoIter A
    Clause0_Item))

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::find]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::find] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::find"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.find
  {A : Type _} {Clause0_Item : Type _} {P : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutPTupleShared0Clause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → P → Result ((Option Clause0_Item) ×
    (smallvec.IntoIter A Clause0_Item))

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::position]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::position] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::position"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.position
  {A : Type _} {Clause0_Item : Type _} {P : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreopsfunctionFnMutPTupleClause0_ItemBoolInst :
  core.ops.function.FnMut P Clause0_Item Bool) :
  smallvec.IntoIter A Clause0_Item → P → Result ((Option Std.Usize) ×
    (smallvec.IntoIter A Clause0_Item))

/-- [smallvec::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for smallvec::IntoIter<A, Clause0_Item>}::sum]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2490:0-2490:39
    Name pattern: [smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::sum] -/
@[rust_fun
  "smallvec::{core::iter::traits::iterator::Iterator<smallvec::IntoIter<@A, @Clause0_Item>, @Clause0_Item>}::sum"]
axiom smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.sum
  {A : Type _} {Clause0_Item : Type _} {S : Type _} (ArrayInst : smallvec.Array
  A Clause0_Item) (coreitertraitsaccumSumInst : core.iter.traits.accum.Sum S
  Clause0_Item) :
  smallvec.IntoIter A Clause0_Item → Result S

/-- [smallvec::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, smallvec::IntoIter<A, Clause0_Item>> for smallvec::SmallVec<A, Clause0_Item>}::into_iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2547:4-2547:44
    Name pattern: [smallvec::{core::iter::traits::collect::IntoIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item, smallvec::IntoIter<@A, @Clause0_Item>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::collect::IntoIterator<smallvec::SmallVec<@A, @Clause0_Item>, @Clause0_Item, smallvec::IntoIter<@A, @Clause0_Item>>}::into_iter"]
axiom
  smallvec.SmallVec.Insts.CoreIterTraitsCollectIntoIteratorClause0_ItemIntoIter.into_iter
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (smallvec.IntoIter A Clause0_Item)

/-- [smallvec::{impl core::iter::traits::collect::IntoIterator<&'a Clause0_Item, core::slice::iter::Iter<'a, Clause0_Item>> for &'a smallvec::SmallVec<A, Clause0_Item>}::into_iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2565:4-2565:40
    Name pattern: [smallvec::{core::iter::traits::collect::IntoIterator<&'a smallvec::SmallVec<@A, @Clause0_Item>, &'a @Clause0_Item, core::slice::iter::Iter<'a, @Clause0_Item>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "smallvec::{core::iter::traits::collect::IntoIterator<&'a smallvec::SmallVec<@A, @Clause0_Item>, &'a @Clause0_Item, core::slice::iter::Iter<'a, @Clause0_Item>>}::into_iter"]
axiom
  SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
  {A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A
  Clause0_Item) :
  smallvec.SmallVec A Clause0_Item → Result (core.slice.iter.Iter Clause0_Item)

/-- [smallvec::{impl smallvec::Array<T> for [T; 8usize]}::size]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2688:16-2688:34; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2695:0-2699:1
    Name pattern: [smallvec::{smallvec::Array<[@T; 8], @T>}::size]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::Array<[@T; 8], @T>}::size"]
axiom ArrayT8.Insts.SmallvecArray.size (T : Type _) : Result Std.Usize

/-- [smallvec::{impl smallvec::Array<T> for [T; 4usize]}::size]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2688:16-2688:34; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2695:0-2699:1
    Name pattern: [smallvec::{smallvec::Array<[@T; 4], @T>}::size]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::Array<[@T; 4], @T>}::size"]
axiom ArrayT4.Insts.SmallvecArray.size (T : Type _) : Result Std.Usize

/-- [smallvec::{impl smallvec::Array<T> for [T; 16usize]}::size]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2688:16-2688:34; this code is generated from a macro invocation at: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2695:0-2699:1
    Name pattern: [smallvec::{smallvec::Array<[@T; 16], @T>}::size]
    Visibility: public -/
@[rust_fun "smallvec::{smallvec::Array<[@T; 16], @T>}::size"]
axiom ArrayT16.Insts.SmallvecArray.size (T : Type _) : Result Std.Usize

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::submit]:
    Source: 'src/parse.rs', lines 794:4-847:5 -/
axiom parse.Input.submit
  :
  parse.Input → Result ((core.result.Result Unit error_ast.Error) ×
    parse.Input)

/-- [leap_kernel::parse::{leap_kernel::parse::Input}::finish]:
    Source: 'src/parse.rs', lines 777:4-789:5 -/
axiom parse.Input.finish
  :
  parse.Input → Result ((core.result.Result Unit error_ast.Error) ×
    parse.Input)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::chain]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.chain
  {U : Type _} {Clause0_IntoIter : Type _}
  (coreitertraitscollectIntoIteratorUValueClause0_IntoIterInst :
  core.iter.traits.collect.IntoIterator U json.Value Clause0_IntoIter) :
  json.Elements → U → Result (core.iter.adapters.chain.Chain json.Elements
    Clause0_IntoIter)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::map]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.map
  {B : Type _} {F : Type _} (coreopsfunctionFnMutFTupleValueBInst :
  core.ops.function.FnMut F json.Value B) :
  json.Elements → F → Result (core.iter.adapters.map.Map json.Elements F)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::filter]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.filter
  {P : Type _} (coreopsfunctionFnMutPTupleSharedAValueBoolInst :
  core.ops.function.FnMut P json.Value Bool) :
  json.Elements → P → Result (core.iter.adapters.filter.Filter json.Elements P)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::all]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.all
  {F : Type _} (coreopsfunctionFnMutFTupleValueBoolInst :
  core.ops.function.FnMut F json.Value Bool) :
  json.Elements → F → Result (Bool × json.Elements)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::any]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.any
  {F : Type _} (coreopsfunctionFnMutFTupleValueBoolInst :
  core.ops.function.FnMut F json.Value Bool) :
  json.Elements → F → Result (Bool × json.Elements)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::find]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.find
  {P : Type _} (coreopsfunctionFnMutPTupleSharedAValueBoolInst :
  core.ops.function.FnMut P json.Value Bool) :
  json.Elements → P → Result ((Option json.Value) × json.Elements)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::position]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.position
  {P : Type _} (coreopsfunctionFnMutPTupleValueBoolInst :
  core.ops.function.FnMut P json.Value Bool) :
  json.Elements → P → Result ((Option Std.Usize) × json.Elements)

/-- [leap_kernel::json::{impl core::iter::traits::iterator::Iterator<leap_kernel::json::Value<'a>> for leap_kernel::json::Elements<'a>}::sum]:
    Source: 'src/json.rs', lines 358:0-371:1 -/
axiom json.Elements.Insts.CoreIterTraitsIteratorIteratorValue.sum
  {S : Type _} (coreitertraitsaccumSumSValueInst : core.iter.traits.accum.Sum S
  json.Value) :
  json.Elements → Result S

/-- [leap_kernel::nbe::{leap_kernel::nbe::Engine<'a>}::eval_let]:
    Source: 'src/nbe.rs', lines 1647:4-1656:5 -/
axiom nbe.Engine.eval_let
  :
  nbe.Engine → nbe.EnvId → Std.U32 → Std.U32 → Result ((core.result.Result
    nbe.V error_ast.Error) × nbe.Engine × (nbe.Engine → nbe.Engine))

/-- [leap_kernel::ingest::lines]:
    Source: 'src/ingest.rs', lines 367:0-401:1
    Visibility: public -/
axiom ingest.lines
  {T0 : Type _} {T1 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (coreopsfunctionFnMutT1PairU64SharedSliceU8ResultUsizeErrorInst :
  core.ops.function.FnMut T1 (Std.U64 × (Slice Std.U8)) (core.result.Result
  Std.Usize error_ast.Error)) :
  T0 → T1 → Result (core.result.Result Unit error_ast.Error)

/-- [leap_kernel::ingest::lines::<_, leap_kernel::parse::{leap_kernel::parse::Input}::read::{closure#1}<_, _, _, _, _>>]:
    Source: 'src/ingest.rs', lines 367:0-401:1
    Visibility: public -/
axiom ingest.linesT0readclosure_1
  {T0 : Type _} (allocioreadReadInst : alloc.io.read.Read T0)
  (allocioreadReadInst1 : alloc.io.read.Read T0) :
  T0 → parse.Input.read.closure_1 T0 → Result ((core.result.Result Unit
    error_ast.Error) × (parse.Input.read.closure_1 T0) ×
    (parse.Input.read.closure_1 T0) × (parse.Input.read.closure_1 T0) ×
    (parse.Input.read.closure_1 T0 → parse.Input.read.closure_1 T0))

/-- [leap_kernel::main]:
    Source: 'src/main.rs', lines 49:0-96:1 -/
axiom main : Result Unit

