-- [leap_kernel]: the external functions the translation leaves opaque, as
-- axioms but for `NonZero<usize>::MIN`, defined as in Rust. Aeneas
-- generates them in FunsExternal_Template.lean.
module
public import Aeneas
public import Kernel.Model.Std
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

/-- [core::bool::{bool}::then::<leap_kernel::nbe::V, leap_kernel::nbe::{leap_kernel::nbe::Engine<'a>}::spine_type::{closure}<_, _, _, _, _>>]:
    Source: '/rustc/library/core/src/bool.rs', lines 65:4-65:94
    Name pattern: [core::bool::{bool}::then]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then"]
axiom core.bool.Bool.thenVspine_typeclosure
  :
  Bool → nbe.Engine.spine_type.closure → Result ((Option nbe.V) ×
    nbe.Engine.spine_type.closure)

/-- [core::bool::{bool}::then::<u32, leap_kernel::inductive::recursor_rules_preserve_types::{closure}::{closure}<_, _, _>>]:
    Source: '/rustc/library/core/src/bool.rs', lines 65:4-65:94
    Name pattern: [core::bool::{bool}::then]
    Visibility: public -/
@[rust_fun "core::bool::{bool}::then"]
axiom core.bool.Bool.thenU32recursor_rules_preserve_typesclosureclosure
  :
  Bool → inductive.recursor_rules_preserve_types.closure.closure → Result
    ((Option Std.U32) ×
    inductive.recursor_rules_preserve_types.closure.closure)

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

/-- [alloc::string::{impl alloc::string::ToString for T}::to_string]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2965:4-2965:33
    Name pattern: [alloc::string::{alloc::string::ToString<@T>}::to_string]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
axiom alloc.string.ToString.Blanket.to_string
  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String

/-- [alloc::sync::{alloc::sync::Arc<T>}::get_mut]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2791:4-2791:53
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::get_mut]
    Visibility: public -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::get_mut"]
axiom alloc.sync.Arc.get_mut
  {T : Type _} (A : Type _) :
  alloc.sync.Arc T → Result ((Option T) × (Option T → alloc.sync.Arc T))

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

/-- [alloc::vec::{impl core::hash::Hash for alloc::vec::Vec<T>}::hash]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3965:4-3965:44
    Name pattern: [alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash]
    Visibility: public -/
@[rust_fun "alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash"]
axiom alloc.vec.Vec.Insts.CoreHashHash.hash
  {T : Type _} (A : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  alloc.vec.Vec T → H → Result H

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

