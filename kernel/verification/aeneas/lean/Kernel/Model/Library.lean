module
public import Kernel.Model.Std
public import Kernel.Model.Collections
public import Kernel.HashExternal
public import Kernel.FormattingExternal
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel
set_option linter.dupNamespace false
set_option linter.internalConstructors false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace LibraryModel

/-- The first matching byte, counted from the supplied absolute offset. -/
def findByte (byte : U8) : List U8 → Nat → Option Nat
  | [], _ => none
  | x :: xs, offset => if x = byte then some offset else findByte byte xs (offset + 1)

/-- The last matching byte, counted from the supplied absolute offset. -/
def findLastByte (byte : U8) : List U8 → Nat → Option Nat
  | [], _ => none
  | x :: xs, offset =>
    match findLastByte byte xs (offset + 1) with
    | some index => some index
    | none => if x = byte then some offset else none

/-- Byte alignment represented by the imported 64-bit alignment enumeration. -/
def alignmentBytes : core.ptr.alignment.Alignment → Nat
  | ._Align1Shl0 => 2 ^ 0
  | ._Align1Shl1 => 2 ^ 1
  | ._Align1Shl2 => 2 ^ 2
  | ._Align1Shl3 => 2 ^ 3
  | ._Align1Shl4 => 2 ^ 4
  | ._Align1Shl5 => 2 ^ 5
  | ._Align1Shl6 => 2 ^ 6
  | ._Align1Shl7 => 2 ^ 7
  | ._Align1Shl8 => 2 ^ 8
  | ._Align1Shl9 => 2 ^ 9
  | ._Align1Shl10 => 2 ^ 10
  | ._Align1Shl11 => 2 ^ 11
  | ._Align1Shl12 => 2 ^ 12
  | ._Align1Shl13 => 2 ^ 13
  | ._Align1Shl14 => 2 ^ 14
  | ._Align1Shl15 => 2 ^ 15
  | ._Align1Shl16 => 2 ^ 16
  | ._Align1Shl17 => 2 ^ 17
  | ._Align1Shl18 => 2 ^ 18
  | ._Align1Shl19 => 2 ^ 19
  | ._Align1Shl20 => 2 ^ 20
  | ._Align1Shl21 => 2 ^ 21
  | ._Align1Shl22 => 2 ^ 22
  | ._Align1Shl23 => 2 ^ 23
  | ._Align1Shl24 => 2 ^ 24
  | ._Align1Shl25 => 2 ^ 25
  | ._Align1Shl26 => 2 ^ 26
  | ._Align1Shl27 => 2 ^ 27
  | ._Align1Shl28 => 2 ^ 28
  | ._Align1Shl29 => 2 ^ 29
  | ._Align1Shl30 => 2 ^ 30
  | ._Align1Shl31 => 2 ^ 31
  | ._Align1Shl32 => 2 ^ 32
  | ._Align1Shl33 => 2 ^ 33
  | ._Align1Shl34 => 2 ^ 34
  | ._Align1Shl35 => 2 ^ 35
  | ._Align1Shl36 => 2 ^ 36
  | ._Align1Shl37 => 2 ^ 37
  | ._Align1Shl38 => 2 ^ 38
  | ._Align1Shl39 => 2 ^ 39
  | ._Align1Shl40 => 2 ^ 40
  | ._Align1Shl41 => 2 ^ 41
  | ._Align1Shl42 => 2 ^ 42
  | ._Align1Shl43 => 2 ^ 43
  | ._Align1Shl44 => 2 ^ 44
  | ._Align1Shl45 => 2 ^ 45
  | ._Align1Shl46 => 2 ^ 46
  | ._Align1Shl47 => 2 ^ 47
  | ._Align1Shl48 => 2 ^ 48
  | ._Align1Shl49 => 2 ^ 49
  | ._Align1Shl50 => 2 ^ 50
  | ._Align1Shl51 => 2 ^ 51
  | ._Align1Shl52 => 2 ^ 52
  | ._Align1Shl53 => 2 ^ 53
  | ._Align1Shl54 => 2 ^ 54
  | ._Align1Shl55 => 2 ^ 55
  | ._Align1Shl56 => 2 ^ 56
  | ._Align1Shl57 => 2 ^ 57
  | ._Align1Shl58 => 2 ^ 58
  | ._Align1Shl59 => 2 ^ 59
  | ._Align1Shl60 => 2 ^ 60
  | ._Align1Shl61 => 2 ^ 61
  | ._Align1Shl62 => 2 ^ 62
  | ._Align1Shl63 => 2 ^ 63

/-- Every alignment supported by the imported allocation ABI, paired with its byte count. -/
def alignments : List (Nat × core.ptr.alignment.Alignment) :=
  [(2 ^ 0, ._Align1Shl0),
   (2 ^ 1, ._Align1Shl1),
   (2 ^ 2, ._Align1Shl2),
   (2 ^ 3, ._Align1Shl3),
   (2 ^ 4, ._Align1Shl4),
   (2 ^ 5, ._Align1Shl5),
   (2 ^ 6, ._Align1Shl6),
   (2 ^ 7, ._Align1Shl7),
   (2 ^ 8, ._Align1Shl8),
   (2 ^ 9, ._Align1Shl9),
   (2 ^ 10, ._Align1Shl10),
   (2 ^ 11, ._Align1Shl11),
   (2 ^ 12, ._Align1Shl12),
   (2 ^ 13, ._Align1Shl13),
   (2 ^ 14, ._Align1Shl14),
   (2 ^ 15, ._Align1Shl15),
   (2 ^ 16, ._Align1Shl16),
   (2 ^ 17, ._Align1Shl17),
   (2 ^ 18, ._Align1Shl18),
   (2 ^ 19, ._Align1Shl19),
   (2 ^ 20, ._Align1Shl20),
   (2 ^ 21, ._Align1Shl21),
   (2 ^ 22, ._Align1Shl22),
   (2 ^ 23, ._Align1Shl23),
   (2 ^ 24, ._Align1Shl24),
   (2 ^ 25, ._Align1Shl25),
   (2 ^ 26, ._Align1Shl26),
   (2 ^ 27, ._Align1Shl27),
   (2 ^ 28, ._Align1Shl28),
   (2 ^ 29, ._Align1Shl29),
   (2 ^ 30, ._Align1Shl30),
   (2 ^ 31, ._Align1Shl31),
   (2 ^ 32, ._Align1Shl32),
   (2 ^ 33, ._Align1Shl33),
   (2 ^ 34, ._Align1Shl34),
   (2 ^ 35, ._Align1Shl35),
   (2 ^ 36, ._Align1Shl36),
   (2 ^ 37, ._Align1Shl37),
   (2 ^ 38, ._Align1Shl38),
   (2 ^ 39, ._Align1Shl39),
   (2 ^ 40, ._Align1Shl40),
   (2 ^ 41, ._Align1Shl41),
   (2 ^ 42, ._Align1Shl42),
   (2 ^ 43, ._Align1Shl43),
   (2 ^ 44, ._Align1Shl44),
   (2 ^ 45, ._Align1Shl45),
   (2 ^ 46, ._Align1Shl46),
   (2 ^ 47, ._Align1Shl47),
   (2 ^ 48, ._Align1Shl48),
   (2 ^ 49, ._Align1Shl49),
   (2 ^ 50, ._Align1Shl50),
   (2 ^ 51, ._Align1Shl51),
   (2 ^ 52, ._Align1Shl52),
   (2 ^ 53, ._Align1Shl53),
   (2 ^ 54, ._Align1Shl54),
   (2 ^ 55, ._Align1Shl55),
   (2 ^ 56, ._Align1Shl56),
   (2 ^ 57, ._Align1Shl57),
   (2 ^ 58, ._Align1Shl58),
   (2 ^ 59, ._Align1Shl59),
   (2 ^ 60, ._Align1Shl60),
   (2 ^ 61, ._Align1Shl61),
   (2 ^ 62, ._Align1Shl62),
   (2 ^ 63, ._Align1Shl63)]

 theorem alignments_correct : ∀ pair ∈ alignments, pair.1 = alignmentBytes pair.2 := by
  simp [alignments, alignmentBytes]

end LibraryModel

/-- [core::hash::impls::{impl core::hash::Hash for (T, B)}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 894:20-894:60; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 919:4-919:28
    Name pattern: [core::hash::impls::{core::hash::Hash<(@T, @B)>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B)>}::hash"]
noncomputable def Pair.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {S : Type _} (HashInst : core.hash.Hash T)
  (HashInst1 : core.hash.Hash B) (HasherInst : core.hash.Hasher S) :
  (T × B) → S → Result S :=
  fun (a, b) state => do
    let state ← HashInst.hash HasherInst a state
    HashInst1.hash HasherInst b state

/-- [core::hash::impls::{impl core::hash::Hash for (T, B, C)}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 894:20-894:60; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 920:4-920:30
    Name pattern: [core::hash::impls::{core::hash::Hash<(@T, @B, @C)>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B, @C)>}::hash"]
noncomputable def TupleTBC.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {C : Type _} {S : Type _} (HashInst :
  core.hash.Hash T) (HashInst1 : core.hash.Hash B) (HashInst2 : core.hash.Hash
  C) (HasherInst : core.hash.Hasher S) :
  (T × B × C) → S → Result S :=
  fun (a, b, c) state => do
    let state ← HashInst.hash HasherInst a state
    let state ← HashInst1.hash HasherInst b state
    HashInst2.hash HasherInst c state

/-- [core::hash::impls::{impl core::hash::Hash for (T, B, C, D)}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 894:20-894:60; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 921:4-921:32
    Name pattern: [core::hash::impls::{core::hash::Hash<(@T, @B, @C, @D)>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<(@T, @B, @C, @D)>}::hash"]
noncomputable def TupleTBCD.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {C : Type _} {D : Type _} {S : Type _} (HashInst :
  core.hash.Hash T) (HashInst1 : core.hash.Hash B) (HashInst2 : core.hash.Hash
  C) (HashInst3 : core.hash.Hash D) (HasherInst : core.hash.Hasher S) :
  (T × B × C × D) → S → Result S :=
  fun (a, b, c, d) state => do
    let state ← HashInst.hash HasherInst a state
    let state ← HashInst1.hash HasherInst b state
    let state ← HashInst2.hash HasherInst c state
    HashInst3.hash HasherInst d state

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 227:4-227:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut"]
noncomputable def
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.Range Std.Usize → MutRawPtr Str → Result (MutRawPtr Str) :=
  fun r pointer => do
    let value ← StdModel.strGet r pointer.v
    match value with
    | some value => ok ⟨value⟩
    | none => fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 199:4-199:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked"]
noncomputable def
  core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  : core.ops.range.Range Std.Usize → ConstRawPtr Str → Result (ConstRawPtr Str) :=
  fun r pointer => do
    let value ← StdModel.strGet r pointer.v
    match value with
    | some value => ok ⟨value⟩
    | none => fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 518:4-518:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut"]
noncomputable def
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  : core.ops.range.RangeFrom Std.Usize → MutRawPtr Str → Result (MutRawPtr Str) :=
  fun r pointer => do
    let value ← StdModel.strGet {start := r.start, «end» := pointer.v.len} pointer.v
    match value with
    | some value => ok ⟨value⟩
    | none => fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 512:4-512:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked]
    Visibility: public -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked"]
noncomputable def
  core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  :
  core.ops.range.RangeFrom Std.Usize → ConstRawPtr Str → Result (ConstRawPtr
    Str) :=
  fun r pointer => do
    let value ← StdModel.strGet {start := r.start, «end» := pointer.v.len} pointer.v
    match value with
    | some value => ok ⟨value⟩
    | none => fail .undef

/-- [alloc::borrow::{impl core::fmt::Display for alloc::borrow::Cow<'_0, B, Clause1_Owned>}::fmt]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 425:4-425:60
    Name pattern: [alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt]
    Visibility: public -/
@[rust_fun
  "alloc::borrow::{core::fmt::Display<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::fmt"]
noncomputable def alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt
  {B : Type _} {Clause1_Owned : Type _} (corefmtDisplayInst : core.fmt.Display
  B) (ToOwnedInst : alloc.borrow.ToOwned B Clause1_Owned) (corefmtDisplayInst1
  : core.fmt.Display Clause1_Owned) :
  alloc.borrow.Cow B Clause1_Owned → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fun value formatter => match value with
    | .Borrowed borrowed => corefmtDisplayInst.fmt borrowed formatter
    | .Owned owned => corefmtDisplayInst1.fmt owned formatter

/-- [alloc::boxed::{impl core::hash::Hash for alloc::boxed::Box<T>}::hash]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2227:4-2227:44
    Name pattern: [alloc::boxed::{core::hash::Hash<Box<@T>>}::hash]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::hash::Hash<Box<@T>>}::hash"]
noncomputable def Box.Insts.CoreHashHash.hash
  {T : Type _} (A : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  T → H → Result H :=
  corehashHashInst.hash corehashHasherInst

/-- [alloc::boxed::{impl core::fmt::Debug for alloc::boxed::Box<T>}::fmt]:
    Source: '/rustc/library/alloc/src/boxed.rs', lines 2293:4-2293:60
    Name pattern: [alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::boxed::{core::fmt::Debug<Box<@T>>}::fmt"]
noncomputable def Box.Insts.CoreFmtDebug.fmt
  {T : Type _} (A : Type _) (corefmtDebugInst : core.fmt.Debug T) :
  T → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter) :=
  corefmtDebugInst.fmt

/-- [alloc::string::{impl core::fmt::Display for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2785:4-2785:60
    Name pattern: [alloc::string::{core::fmt::Display<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Display<alloc::string::String>}::fmt"]
noncomputable def alloc.string.String.Insts.CoreFmtDisplay.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter) :=
  fun text formatter => do
    let text ← alloc.string.String.as_str text
    Str.Insts.CoreFmtDisplay.fmt text formatter

/-- [alloc::string::{impl core::fmt::Debug for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2793:4-2793:60
    Name pattern: [alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt"]
noncomputable def alloc.string.String.Insts.CoreFmtDebug.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter) :=
  fun text formatter => do
    let text ← alloc.string.String.as_str text
    Str.Insts.CoreFmtDebug.fmt text formatter

/-- [alloc::string::{impl core::hash::Hash for alloc::string::String}::hash]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2801:4-2801:51
    Name pattern: [alloc::string::{core::hash::Hash<alloc::string::String>}::hash]
    Visibility: public -/
@[rust_fun "alloc::string::{core::hash::Hash<alloc::string::String>}::hash"]
noncomputable def alloc.string.String.Insts.CoreHashHash.hash
  {H : Type _} (corehashHasherInst : core.hash.Hasher H) :
  String → H → Result H :=
  fun text state => do
    let text ← alloc.string.String.as_str text
    Str.Insts.CoreHashHash.hash corehashHasherInst text state

/-- [alloc::vec::{alloc::vec::Vec<T>}::reserve]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1468:4-1468:48
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::reserve]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::reserve"]
noncomputable def alloc.vec.Vec.reserve
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T) :=
  fun v additional =>
    if v.val.length + additional.val ≤ Usize.max then ok v else fail .maximumSizeExceeded

/-- [alloc::vec::{impl core::hash::Hash for alloc::vec::Vec<T>}::hash]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3965:4-3965:44
    Name pattern: [alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash]
    Visibility: public -/
@[rust_fun "alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash"]
noncomputable def alloc.vec.Vec.Insts.CoreHashHash.hash
  {T : Type _} (A : Type _) {H : Type _} (corehashHashInst : core.hash.Hash T)
  (corehashHasherInst : core.hash.Hasher H) :
  alloc.vec.Vec T → H → Result H :=
  fun v state => Slice.Insts.CoreHashHash.hash corehashHashInst corehashHasherInst v.slice state

/-- [memchr::memchr::memchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 27:0-27:59
    Name pattern: [memchr::memchr::memchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memchr"]
noncomputable def memchr.memchr.memchr : Std.U8 → Slice Std.U8 → Result (Option Std.Usize) :=
  fun byte s => ok ((LibraryModel.findByte byte s.val 0).bind (UScalar.tryMkOpt .Usize))

/-- [memchr::memchr::memrchr]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/memchr-2.8.3/src/memchr.rs', lines 59:0-59:60
    Name pattern: [memchr::memchr::memrchr]
    Visibility: public -/
@[rust_fun "memchr::memchr::memrchr"]
noncomputable def memchr.memchr.memrchr : Std.U8 → Slice Std.U8 → Result (Option Std.Usize) :=
  fun byte s => ok ((LibraryModel.findLastByte byte s.val 0).bind (UScalar.tryMkOpt .Usize))

/-- [num_traits::cast::ToPrimitive::to_u32]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-traits-0.2.19/src/cast.rs', lines 85:4-85:35
    Name pattern: [num_traits::cast::ToPrimitive::to_u32]
    Visibility: public -/
@[trait_default, rust_fun "num_traits::cast::ToPrimitive::to_u32"]
noncomputable def num_traits.cast.ToPrimitive.to_u32.default
  {Self : Type _} (ToPrimitiveInst : num_traits.cast.ToPrimitive Self) :
  Self → Result (Option Std.U32) :=
  fun value => do
    let value ← ToPrimitiveInst.to_u64 value
    ok (value.bind (fun n => UScalar.tryMkOpt .U32 n.val))


/-- [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]:
    Source: '/rustc/library/core/src/alloc/layout.rs', lines 156:4-156:96
    Name pattern: [core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked]
    Visibility: public -/
@[rust_fun
  "core::alloc::layout::{core::alloc::layout::Layout}::from_size_alignment_unchecked"]
def core.alloc.layout.Layout.from_size_alignment_unchecked
  : Std.Usize → core.mem.alignment.Alignment → Result core.alloc.layout.Layout :=
  fun size alignment =>
    if size.val + (alignment.value.val - 1) ≤ 2 ^ (Usize.numBits - 1) - 1 then
      match LibraryModel.alignments.find? (fun p => p.1 = alignment.value.val) with
      | some (_, align) => ok ⟨size, align⟩
      | none => fail .undef
    else fail .undef

/-- A fresh OnceLock token. Cell identity and interior state are hidden by the extracted API; the cache contract is stated separately.

    [std::sync::once_lock::{std::sync::once_lock::OnceLock<T>}::new]:
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 140:4-140:37
    Name pattern: [std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new]
    Visibility: public -/
@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new"]
def std.sync.once_lock.OnceLock.new
  (T : Type _) : Result (std.sync.once_lock.OnceLock T) := ok ()


namespace Kernel.Model

/-- Reference counts, allocation identity and weak pointers are erased by `Arc T = T`. Every Rust execution either returns no mutable borrow, or borrows the stored value and commits its replacement. Dropping the optional borrow preserves the original value. No branch or reference count is assumed. The backward function is constrained only on valid borrow returns.

The payload-only abstraction admits `none` even immediately after `Arc.new`. In `env.copy_on_write`, refusing the first borrow causes a clone into a fresh Arc; refusing the second borrow then causes a spurious panic. Rust's fresh allocation has unique ownership, so that second refusal cannot occur there. With a value-preserving clone the two abstract borrow queries even have identical arguments. This is a modelling gap, not a panic in the Rust helper.

Success-conditional content and writeback theorems remain valid: they inspect only executions returning `ok` and exclude both panic branches by their premise. This abstraction supplies no unconditional successful initialization or absence-of-panic theorem. A model retaining allocation identity and ownership transitions is needed for those progress claims and for an operational refinement preserving fresh-allocation behavior; it is not needed for the success-conditional content proofs. -/
axiom arcGetMut {T : Type} (A : Type) (value : T) :
  { out : Option T × (Option T → T) //
    out.2 none = value ∧
      (out.1 = none ∨ (out.1 = some value ∧ ∀ replacement, out.2 (some replacement) = replacement)) }

/-- Vec's content representation erases capacity and allocation identity. Every Rust capacity covers the vector's elements, including zero-sized elements. This choice asserts no growth policy and cannot support cross-call capacity reasoning. -/
axiom vectorCapacity {T : Type} (A : Type) (value : alloc.vec.Vec T) :
  { capacity : Usize // value.val.length ≤ capacity.val }

end Kernel.Model

/-- [alloc::sync::{alloc::sync::Arc<T>}::get_mut]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2791:4-2791:53
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::get_mut]
    Visibility: public -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::get_mut"]
noncomputable def alloc.sync.Arc.get_mut
  {T : Type _} (A : Type _) :
  alloc.sync.Arc T → Result ((Option T) × (Option T → alloc.sync.Arc T)) :=
  fun value => ok (Kernel.Model.arcGetMut A value).val

/-- Testing an optional mutable borrow observes only whether it is absent. -/
def core.option.Option.is_none0Mut1T0 {T : Type} (value : Option T) : Bool :=
  value.isNone

/-- [alloc::vec::{alloc::vec::Vec<T>}::capacity]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1444:4-1444:41
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::capacity]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::capacity"]
noncomputable def alloc.vec.Vec.capacity
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result Std.Usize :=
  fun value => ok (Kernel.Model.vectorCapacity A value).val


namespace LibraryModel

/-- A pure key extractor and a total, transitive comparison on its keys. These hypotheses make the stable sorted permutation independent of Rust's unspecified key-call schedule. The extractor preserves its captured state. Ord::cmp and the PartialOrd::lt method used by Rust’s sort agree with the same total preorder. -/
structure SortWitness {T K F : Type} (f : core.ops.function.FnMut F T K)
    (ord : core.cmp.Ord K) (closure : F) where
  key : T → K
  le : T → T → Bool
  pure : ∀ x, f.call_mut closure x = ok (key x, closure)
  compare : ∀ x y, ∃ o, ord.cmp (key x) (key y) = ok o ∧
    le x y = (o != .gt) ∧ le y x = (o != .lt)
  less : ∀ x y, ord.partialOrdInst.lt (key x) (key y) = ok (!(le y x))
  trans : ∀ x y z, le x y → le y z → le x z
  total : ∀ x y, le x y || le y x

/-- Rust leaves the key-call count and order unspecified. With stateful keys, a partial comparator, or an unlawful ordering, there need not be a unique sorted value. This boundary admits every Rust return, panic or divergence in that domain and asserts no chosen key schedule. -/
axiom effectfulSort {T K F : Type} (f : core.ops.function.FnMut F T K)
    (ord : core.cmp.Ord K) (values : Slice T) (closure : F)
    (h : ¬ Nonempty (SortWitness f ord closure)) : Result (Slice T)

/-- Every valid witness describes the same keys and comparison, since both are fixed by the supplied Rust dictionaries. -/
theorem SortWitness.le_unique {T K F : Type} {f : core.ops.function.FnMut F T K}
    {ord : core.cmp.Ord K} {closure : F} (a b : SortWitness f ord closure) : a.le = b.le := by
  have keys : a.key = b.key := by
    funext x
    have he := a.pure x
    rw [b.pure x] at he
    have hp : (b.key x, closure) = (a.key x, closure) := by simpa only [Result.ok.injEq] using he
    exact (congrArg Prod.fst hp).symm
  funext x y
  obtain ⟨oa, ha, ea, _⟩ := a.compare x y
  obtain ⟨ob, hb, eb, _⟩ := b.compare x y
  rw [keys, hb] at ha
  have ho : ob = oa := by simpa only [Result.ok.injEq] using ha
  simp_all

end LibraryModel

/-- [alloc::slice::{[T]}::sort_by_key]:
    Source: '/rustc/library/alloc/src/slice.rs', lines 247:4-250:15
    Name pattern: [alloc::slice::{[@T]}::sort_by_key]
    Visibility: public -/
@[rust_fun "alloc::slice::{[@T]}::sort_by_key"]
noncomputable def alloc.slice.Slice.sort_by_key
  {T : Type _} {K : Type _} {F : Type _}
  (coreopsfunctionFnMutFTupleShared0TKInst : core.ops.function.FnMut F T K)
  (corecmpOrdInst : core.cmp.Ord K) :
  Slice T → F → Result (Slice T) :=
  fun values closure => by
    classical
    exact if h : Nonempty (LibraryModel.SortWitness coreopsfunctionFnMutFTupleShared0TKInst corecmpOrdInst closure) then
      let witness := Classical.choice h
      ok (Slice.from (values.val.mergeSort witness.le) (by simp))
    else LibraryModel.effectfulSort coreopsfunctionFnMutFTupleShared0TKInst corecmpOrdInst values closure h

namespace LibraryModel

/-- Stable sorting is the unique Rust result for pure keys and a lawful comparison; the witness supplied by a proof need not be the one chosen by the definition. -/
theorem sort_by_key_pure {T K F : Type} (f : core.ops.function.FnMut F T K)
    (ord : core.cmp.Ord K) (values : Slice T) (closure : F) (w : SortWitness f ord closure) :
    alloc.slice.Slice.sort_by_key f ord values closure =
      ok (Slice.from (values.val.mergeSort w.le) (by simp)) := by
  classical
  unfold alloc.slice.Slice.sort_by_key
  rw [dite_eq_left (show Nonempty (SortWitness f ord closure) from ⟨w⟩)]
  simp only [SortWitness.le_unique (Classical.choice (show Nonempty (SortWitness f ord closure) from ⟨w⟩)) w]

/-- The pure sort preserves every input element and yields a sorted sequence. -/
theorem sort_by_key_pure_properties {T K F : Type} (f : core.ops.function.FnMut F T K)
    (ord : core.cmp.Ord K) (values : Slice T) (closure : F) (w : SortWitness f ord closure) :
    ∃ output, alloc.slice.Slice.sort_by_key f ord values closure = ok output ∧
      output.val.Perm values.val ∧ output.val.Pairwise (fun x y => w.le x y = true) ∧
      output.val = ((values.val.zipIdx).mergeSort (List.zipIdxLE w.le)).map Prod.fst := by
  refine ⟨_, sort_by_key_pure f ord values closure w, ?_, ?_, ?_⟩
  · simpa only [Slice.from_val] using List.mergeSort_perm values.val w.le
  · simpa only [Slice.from_val] using List.pairwise_mergeSort w.trans w.total values.val
  · simpa only [Slice.from_val] using (List.mergeSort_zipIdx (l := values.val) (le := w.le)).symm

end LibraryModel

namespace LibraryModel
open Aeneas.Std.WP

@[simp] theorem findByte_none (byte : U8) (bytes : List U8) (offset : Nat) :
    findByte byte bytes offset = none ↔ byte ∉ bytes := by
  induction bytes generalizing offset with
  | nil => simp [findByte]
  | cons x xs ih =>
    by_cases hx : x = byte
    · simp [findByte, hx]
    · simp [findByte, hx, ih, Ne.symm hx]

@[simp] theorem findLastByte_none (byte : U8) (bytes : List U8) (offset : Nat) :
    findLastByte byte bytes offset = none ↔ byte ∉ bytes := by
  induction bytes generalizing offset with
  | nil => simp [findLastByte]
  | cons x xs ih =>
    cases h : findLastByte byte xs (offset + 1) with
    | none =>
      have hn := (ih (offset + 1)).mp h
      by_cases hx : x = byte
      · simp [findLastByte, h, hx]
      · simp [findLastByte, h, hx, hn, Ne.symm hx]
    | some i =>
      have hn : byte ∈ xs := by
        by_contra hn
        have := (ih (offset + 1)).mpr hn
        simp_all
      simp [findLastByte, h, hn]

/-- A successful forward search splits the input at its first matching byte. -/
theorem findByte_hit (byte : U8) (bytes : List U8) (offset index : Nat)
    (h : findByte byte bytes offset = some index) :
    ∃ pre suffix, bytes = pre ++ byte :: suffix ∧ byte ∉ pre ∧ index = offset + pre.length := by
  induction bytes generalizing offset with
  | nil => simp [findByte] at h
  | cons x xs ih =>
    by_cases hx : x = byte
    · simp [findByte, hx] at h
      exact ⟨[], xs, by simp [hx], by simp, by simp [h]⟩
    · simp [findByte, hx] at h
      obtain ⟨pre, suffix, he, hn, hi⟩ := ih (offset + 1) h
      refine ⟨x :: pre, suffix, by simp [he], ?_, ?_⟩
      · simp [hn, Ne.symm hx]
      · simp only [List.length_cons]; omega

/-- A successful reverse search splits the input at its last matching byte. -/
theorem findLastByte_hit (byte : U8) (bytes : List U8) (offset index : Nat)
    (h : findLastByte byte bytes offset = some index) :
    ∃ pre suffix, bytes = pre ++ byte :: suffix ∧ byte ∉ suffix ∧ index = offset + pre.length := by
  induction bytes generalizing offset with
  | nil => simp [findLastByte] at h
  | cons x xs ih =>
    cases hc : findLastByte byte xs (offset + 1) with
    | none =>
      have hn := (findLastByte_none byte xs (offset + 1)).mp hc
      by_cases hx : x = byte
      · simp [findLastByte, hc, hx] at h
        exact ⟨[], xs, by simp [hx], hn, by simp [h]⟩
      · simp [findLastByte, hc, hx] at h
    | some i =>
      simp [findLastByte, hc] at h
      subst i
      obtain ⟨pre, suffix, he, hn, hi⟩ := ih (offset + 1) hc
      exact ⟨x :: pre, suffix, by simp [he], hn, by simp only [List.length_cons]; omega⟩

theorem findByte_bound (byte : U8) (bytes : List U8) (offset index : Nat)
    (h : findByte byte bytes offset = some index) : index < offset + bytes.length := by
  obtain ⟨pre, suffix, he, _, hi⟩ := findByte_hit byte bytes offset index h
  simp [he, hi]

theorem findLastByte_bound (byte : U8) (bytes : List U8) (offset index : Nat)
    (h : findLastByte byte bytes offset = some index) : index < offset + bytes.length := by
  obtain ⟨pre, suffix, he, _, hi⟩ := findLastByte_hit byte bytes offset index h
  simp [he, hi]

/-- Checked conversion preserves every machine-representable natural index. -/
theorem index_conversion (index : Nat) (bound : index < 2 ^ Usize.numBits) :
    ∃ value : Usize, UScalar.tryMkOpt .Usize index = some value ∧ value.val = index := by
  cases h : UScalar.tryMkOpt .Usize index with
  | none =>
    have hc := UScalar.tryMkOpt_eq .Usize index
    simp [h, UScalar.inBounds, UScalarTy.numBits] at hc
    have hb : index < 2 ^ System.Platform.numBits := by simpa [Usize.numBits] using bound
    omega
  | some value =>
    have hc := UScalar.tryMkOpt_eq .Usize index
    simp only [h] at hc
    exact ⟨value, rfl, hc.1⟩

/-- memchr always succeeds; its optional index is the first matching byte. -/
@[step] theorem memchr_spec (byte : U8) (s : Slice U8) :
    memchr.memchr.memchr byte s ⦃ result =>
      match result with
      | none => byte ∉ s.val
      | some index => ∃ pre suffix, s.val = pre ++ byte :: suffix ∧
          byte ∉ pre ∧ index.val = pre.length ⦄ := by
  unfold memchr.memchr.memchr
  cases h : findByte byte s.val 0 with
  | none => simpa using (findByte_none byte s.val 0).mp h
  | some index =>
    have hb := findByte_bound byte s.val 0 index h
    have hs := s.property
    obtain ⟨value, hc, hv⟩ := index_conversion index (by scalar_tac)
    obtain ⟨pre, suffix, he, hn, hi⟩ := findByte_hit byte s.val 0 index h
    simp only [Option.bind_some, hc, spec_ok]
    exact ⟨pre, suffix, he, hn, by omega⟩

/-- memrchr always succeeds; its optional index is the last matching byte. -/
@[step] theorem memrchr_spec (byte : U8) (s : Slice U8) :
    memchr.memchr.memrchr byte s ⦃ result =>
      match result with
      | none => byte ∉ s.val
      | some index => ∃ pre suffix, s.val = pre ++ byte :: suffix ∧
          byte ∉ suffix ∧ index.val = pre.length ⦄ := by
  unfold memchr.memchr.memrchr
  cases h : findLastByte byte s.val 0 with
  | none => simpa using (findLastByte_none byte s.val 0).mp h
  | some index =>
    have hb := findLastByte_bound byte s.val 0 index h
    have hs := s.property
    obtain ⟨value, hc, hv⟩ := index_conversion index (by scalar_tac)
    obtain ⟨pre, suffix, he, hn, hi⟩ := findLastByte_hit byte s.val 0 index h
    simp only [Option.bind_some, hc, spec_ok]
    exact ⟨pre, suffix, he, hn, by omega⟩

@[step] theorem reserve_contents_spec {T : Type} (A : Type) (v : alloc.vec.Vec T)
    (additional : Usize) (h : v.val.length + additional.val ≤ Usize.max) :
    alloc.vec.Vec.reserve A v additional ⦃ out => out = v ⦄ := by
  simp [alloc.vec.Vec.reserve, h]

@[step] theorem capacity_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.capacity A v ⦃ capacity => v.val.length ≤ capacity.val ⦄ := by
  simpa [alloc.vec.Vec.capacity] using (Kernel.Model.vectorCapacity A v).property

@[step] theorem arc_get_mut_spec {T : Type} (A : Type) (value : T) :
    alloc.sync.Arc.get_mut A value ⦃ out back =>
      back none = value ∧ (out = none ∨ (out = some value ∧ ∀ x, back (some x) = x)) ⦄ := by
  simpa [alloc.sync.Arc.get_mut, uncurry'] using (Kernel.Model.arcGetMut A value).property

@[step] theorem to_u32_spec {T : Type} (convert : num_traits.cast.ToPrimitive T)
    (value : T) (wide : Option U64) (h : convert.to_u64 value = ok wide) :
    num_traits.cast.ToPrimitive.to_u32.default convert value
      ⦃ result => result = wide.bind (fun n => UScalar.tryMkOpt .U32 n.val) ⦄ := by
  simp [num_traits.cast.ToPrimitive.to_u32.default, h]

/-- A valid pointer range preserves the exact UTF-8 substring in the Aeneas pointer value. -/
@[step] theorem range_unchecked_spec (r : core.ops.range.Range Usize) (p : ConstRawPtr Str)
    (value : Str) (h : StdModel.strGet r p.v = ok (some value)) :
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked r p
      ⦃ out => out.v = value ⦄ := by
  simp [core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked, h]

@[step] theorem range_unchecked_mut_spec (r : core.ops.range.Range Usize) (p : MutRawPtr Str)
    (value : Str) (h : StdModel.strGet r p.v = ok (some value)) :
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut r p
      ⦃ out => out.v = value ⦄ := by
  simp [core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut, h]

@[step] theorem range_from_unchecked_spec (r : core.ops.range.RangeFrom Usize) (p : ConstRawPtr Str)
    (value : Str) (h : StdModel.strGet {start := r.start, «end» := p.v.len} p.v = ok (some value)) :
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked r p
      ⦃ out => out.v = value ⦄ := by
  simp [core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked, h]

@[step] theorem range_from_unchecked_mut_spec (r : core.ops.range.RangeFrom Usize) (p : MutRawPtr Str)
    (value : Str) (h : StdModel.strGet {start := r.start, «end» := p.v.len} p.v = ok (some value)) :
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut r p
      ⦃ out => out.v = value ⦄ := by
  simp [core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut, h]

/-- Layout construction preserves both its requested size and the ABI's alignment byte count. -/
theorem layout_spec (size : Usize) (alignment : core.mem.alignment.Alignment)
    (layout : core.alloc.layout.Layout)
    (h : core.alloc.layout.Layout.from_size_alignment_unchecked size alignment = ok layout) :
    layout.size = size ∧ alignmentBytes layout.align = alignment.value.val := by
  unfold core.alloc.layout.Layout.from_size_alignment_unchecked at h
  split at h
  · cases hf : alignments.find? (fun p => p.1 = alignment.value.val) with
    | none => simp [hf] at h
    | some pair =>
      obtain ⟨n, a⟩ := pair
      simp only [hf, Result.ok.injEq] at h
      subst layout
      have hm := List.mem_of_find?_eq_some hf
      have he := List.find?_some hf
      simp only [decide_eq_true_eq] at he
      exact ⟨rfl, (alignments_correct (n, a) hm).symm.trans he⟩
  · simp_all

@[simp] theorem once_lock_new_spec (T : Type) : std.sync.once_lock.OnceLock.new T = ok () := rfl

end LibraryModel

/-- Program-restricted OnceLock projection: recompute the initializer. This refines the persistent cache only when every initialization of a given Rust cell uses the same pure, total initializer. In this kernel the only call is native.authorized, whose private LOADED[i] is initialized exclusively by Reference::load(REFERENCES[i]); REFERENCES and the index-to-cell association are immutable. The coherence premise and simulation theorem are LibraryModel.CacheCoherent and LibraryModel.once_recompute_refines. This is not a general model of arbitrary OnceLock clients.

    [std::sync::once_lock::{std::sync::once_lock::OnceLock<T>}::get_or_init]:
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 346:4-348:25
    Name pattern: [std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init]
    Visibility: public -/
@[rust_fun
  "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init"]
def std.sync.once_lock.OnceLock.get_or_init
  {T : Type _} {F : Type _} (coreopsfunctionFnOnceFTupleTInst :
  core.ops.function.FnOnce F Unit T) :
  std.sync.once_lock.OnceLock T → F → Result T :=
  fun _ closure => coreopsfunctionFnOnceFTupleTInst.call_once closure ()


namespace LibraryModel

/-- A cached value agrees with the pure, successful initializer associated with this cell. Each cell may be empty or contain that one value. The same premise must hold at every access, including concurrent accesses. -/
def CacheCoherent {T F : Type} (f : core.ops.function.FnOnce F Unit T)
    (closure : F) (state : Kernel.Model.OnceState T) : Prop :=
  ∃ value, f.call_once closure () = ok value ∧ (state = none ∨ state = some value)

/-- Erasing the cached state and recomputing gives exactly the cached result under the cell's canonical-initializer invariant. -/
theorem once_recompute_refines {T F : Type} (f : core.ops.function.FnOnce F Unit T)
    (closure : F) (state : Kernel.Model.OnceState T) (h : CacheCoherent f closure state) :
    (do let (value, _) ← Kernel.Model.onceInit f state closure; ok value) =
      std.sync.once_lock.OnceLock.get_or_init f () closure := by
  obtain ⟨value, hf, hs⟩ := h
  rcases hs with hs | hs <;>
    simp [Kernel.Model.onceInit, std.sync.once_lock.OnceLock.get_or_init, hs, hf]

@[simp] theorem once_get_or_init_spec {T F : Type} (f : core.ops.function.FnOnce F Unit T)
    (cell : std.sync.once_lock.OnceLock T) (closure : F) :
    std.sync.once_lock.OnceLock.get_or_init f cell closure = f.call_once closure () := rfl

end LibraryModel

namespace LibraryModel
open Aeneas.Std.WP

@[step] theorem pair_hash_spec {T B H : Type} (a : core.hash.Hash T) (b : core.hash.Hash B)
    (hasher : core.hash.Hasher H) (x : T) (y : B) (state middle final : H)
    (hx : a.hash hasher x state = ok middle) (hy : b.hash hasher y middle = ok final) :
    Pair.Insts.CoreHashHash.hash a b hasher (x, y) state ⦃ out => out = final ⦄ := by
  simp [Pair.Insts.CoreHashHash.hash, hx, hy]

@[step] theorem triple_hash_spec {T B C H : Type} (a : core.hash.Hash T) (b : core.hash.Hash B)
    (c : core.hash.Hash C) (hasher : core.hash.Hasher H) (x : T) (y : B) (z : C)
    (state first second final : H) (hx : a.hash hasher x state = ok first)
    (hy : b.hash hasher y first = ok second) (hz : c.hash hasher z second = ok final) :
    TupleTBC.Insts.CoreHashHash.hash a b c hasher (x, y, z) state ⦃ out => out = final ⦄ := by
  simp [TupleTBC.Insts.CoreHashHash.hash, hx, hy, hz]

@[step] theorem quadruple_hash_spec {T B C D H : Type}
    (a : core.hash.Hash T) (b : core.hash.Hash B) (c : core.hash.Hash C) (d : core.hash.Hash D)
    (hasher : core.hash.Hasher H) (x : T) (y : B) (z : C) (w : D)
    (state first second third final : H) (hx : a.hash hasher x state = ok first)
    (hy : b.hash hasher y first = ok second) (hz : c.hash hasher z second = ok third)
    (hw : d.hash hasher w third = ok final) :
    TupleTBCD.Insts.CoreHashHash.hash a b c d hasher (x, y, z, w) state ⦃ out => out = final ⦄ := by
  simp [TupleTBCD.Insts.CoreHashHash.hash, hx, hy, hz, hw]

@[simp] theorem box_hash_spec {T H : Type} (A : Type) (hash : core.hash.Hash T)
    (hasher : core.hash.Hasher H) (value : T) (state : H) :
    Box.Insts.CoreHashHash.hash A hash hasher value state = hash.hash hasher value state := rfl

@[simp] theorem vec_hash_spec {T H : Type} (A : Type) (hash : core.hash.Hash T)
    (hasher : core.hash.Hasher H) (value : alloc.vec.Vec T) (state : H) :
    alloc.vec.Vec.Insts.CoreHashHash.hash A hash hasher value state =
      Slice.Insts.CoreHashHash.hash hash hasher value.slice state := rfl

@[step] theorem string_hash_spec {H : Type} (hasher : core.hash.Hasher H)
    (text : String) (view : Str) (state result : H)
    (hview : alloc.string.String.as_str text = ok view)
    (hhash : Str.Insts.CoreHashHash.hash hasher view state = ok result) :
    alloc.string.String.Insts.CoreHashHash.hash hasher text state ⦃ out => out = result ⦄ := by
  simp [alloc.string.String.Insts.CoreHashHash.hash, hview, hhash]

@[simp] theorem box_debug_spec {T : Type} (A : Type) (debug : core.fmt.Debug T)
    (value : T) (formatter : core.fmt.Formatter) :
    Box.Insts.CoreFmtDebug.fmt A debug value formatter = debug.fmt value formatter := rfl

@[simp] theorem cow_display_borrowed_spec {B O : Type} (display : core.fmt.Display B)
    (owned : alloc.borrow.ToOwned B O) (displayOwned : core.fmt.Display O)
    (value : B) (formatter : core.fmt.Formatter) :
    alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt display owned displayOwned (.Borrowed value) formatter =
      display.fmt value formatter := rfl

@[simp] theorem cow_display_owned_spec {B O : Type} (display : core.fmt.Display B)
    (owned : alloc.borrow.ToOwned B O) (displayOwned : core.fmt.Display O)
    (value : O) (formatter : core.fmt.Formatter) :
    alloc.borrow.Cow.Insts.CoreFmtDisplay.fmt display owned displayOwned (.Owned value) formatter =
      displayOwned.fmt value formatter := rfl

@[simp] theorem string_debug_spec (text : String) (formatter : core.fmt.Formatter) :
    alloc.string.String.Insts.CoreFmtDebug.fmt text formatter =
      (do let view ← alloc.string.String.as_str text; Str.Insts.CoreFmtDebug.fmt view formatter) := rfl

@[simp] theorem string_display_spec (text : String) (formatter : core.fmt.Formatter) :
    alloc.string.String.Insts.CoreFmtDisplay.fmt text formatter =
      (do let view ← alloc.string.String.as_str text; Str.Insts.CoreFmtDisplay.fmt view formatter) := rfl

end LibraryModel

namespace LibraryModel
open Aeneas.Std.WP

private theorem alignments_complete (n : Nat) (h : n < 64) :
    ∃ pair ∈ alignments, pair.1 = 2 ^ n := by
  have complete : ∀ i : Fin 64, ∃ pair ∈ alignments, pair.1 = 2 ^ i.val := by decide +kernel
  exact complete ⟨n, h⟩

/-- Every machine-representable power-of-two alignment is supported by the allocation ABI. -/
theorem alignment_supported (alignment : core.mem.alignment.Alignment) :
    ∃ pair ∈ alignments, pair.1 = alignment.value.val := by
  obtain ⟨n, hn⟩ := alignment.powerOfTwo
  have hm : alignment.value.val < 2 ^ 64 := by
    have hv : alignment.value.val < 2 ^ System.Platform.numBits := by
      simpa [UScalarTy.numBits] using alignment.value.hmax
    exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) System.Platform.numBits_le)
  have hp : 2 ^ n < 2 ^ 64 := by simpa [hn] using hm
  have hlt : n < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
  simpa [hn] using alignments_complete n hlt

/-- Constructing a layout with Rust's unsafe size precondition succeeds and preserves both fields. -/
@[step] theorem layout_valid_spec (size : Usize) (alignment : core.mem.alignment.Alignment)
    (valid : size.val + (alignment.value.val - 1) ≤ 2 ^ (Usize.numBits - 1) - 1) :
    core.alloc.layout.Layout.from_size_alignment_unchecked size alignment
      ⦃ layout => layout.size = size ∧ alignmentBytes layout.align = alignment.value.val ⦄ := by
  obtain ⟨pair, hm, he⟩ := alignment_supported alignment
  have hn : alignments.find? (fun p => p.1 = alignment.value.val) ≠ none := by
    intro h
    have hall := List.find?_eq_none.mp h
    have hp := hall pair hm
    simp [he] at hp
  cases hf : alignments.find? (fun p => p.1 = alignment.value.val) with
  | none => exact False.elim (hn hf)
  | some found =>
    obtain ⟨n, a⟩ := found
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [decide_eq_true_eq] at he
    simp only [core.alloc.layout.Layout.from_size_alignment_unchecked, valid, ↓reduceIte, hf, spec_ok]
    exact ⟨trivial, (alignments_correct (n, a) hm).symm.trans he⟩

end LibraryModel

/-- A newly constructed Rust string has empty contents. -/
@[rust_fun "alloc::string::{alloc::string::String}::new"]
def alloc.string.String.new : Result String := ok ""

@[step] theorem alloc.string.String.new_spec :
    alloc.string.String.new ⦃ text => text = "" ⦄ := by
  simp [alloc.string.String.new, WP.spec_ok]

/-- Borrowed iteration over a boxed slice starts at its first element. -/
@[rust_fun
  "alloc::boxed::iter::{core::iter::traits::collect::IntoIterator<&'a Box<[@T]>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
def SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    {T : Type _} (A : Type _) (slice : Slice T) : Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter slice

@[step] theorem SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter_spec
    {T : Type _} (A : Type _) (slice : Slice T) :
    SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter A slice
      ⦃ iter => iter.slice = slice ∧ iter.i = 0 ⦄ := by
  simp [SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, WP.spec_ok]

/-- Reverse vector iteration removes the final remaining element, preserving the prefix. -/
@[rust_fun
  "alloc::vec::into_iter::{core::iter::traits::double_ended::DoubleEndedIterator<alloc::vec::into_iter::IntoIter<@T, @A>, @T>}::next_back"
  (keepParams := [true, false])]
def alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back
    {T : Type _} (iter : alloc.vec.into_iter.IntoIter T) :
    Result (Option T × alloc.vec.into_iter.IntoIter T) :=
  if h : 0 < iter.val.length then
    let n := iter.val.length - 1
    let last := iter.val[n]'(by omega)
    ok (some last, .from (iter.val.take n) (by have := iter.property; simp; omega))
  else ok (none, iter)

@[step] theorem alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back_spec
    {T : Type _} (iter : alloc.vec.into_iter.IntoIter T) :
    alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back
      iter
      ⦃ result => result.1 = iter.val.getLast? ∧
        result.2.val = iter.val.take (iter.val.length - 1) ⦄ := by
  unfold alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back
  split
  · rename_i h
    simp [WP.spec_ok, List.getLast?_eq_getElem?]
  · rename_i h
    have empty : iter.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty, WP.spec_ok]

namespace Kernel.Model

/-- Allocation identity, aliases and concurrent clone/drop activity are erased
by `Arc T = T`. A live Arc's observed strong count can be any positive `usize`;
no ownership, stability or relation to `get_mut` follows from this observation.
The opaque choice admits every such Rust observation. -/
axiom arcStrongCount {T : Type} (A : Type) (value : T) :
  { count : Usize // 0 < count.val }

end Kernel.Model

/-- The observed count is unspecified in the erased ownership model. Its only
exported guarantee is positivity for the live Arc passed to the call. -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::strong_count"]
noncomputable def alloc.sync.Arc.strong_count {T : Type} (A : Type) (value : alloc.sync.Arc T) :
    Result Usize :=
  ok (Kernel.Model.arcStrongCount A value).val

@[step] theorem alloc.sync.Arc.strong_count_spec {T : Type} (A : Type) (value : alloc.sync.Arc T) :
    alloc.sync.Arc.strong_count A value ⦃ count => 0 < count.val ⦄ := by
  simpa [alloc.sync.Arc.strong_count, Aeneas.Std.WP.spec_ok] using
    (Kernel.Model.arcStrongCount A value).property
