-- Reviewed external function interface for `Kernel.Funs`.
-- Pure foreign library operations are linked from `KernelModel.*` before `Kernel.Funs` elaborates.
-- Raw Aeneas template is preserved separately in `FunsExternal_Template.lean`.
module
public import Aeneas
public import Kernel.Types
public import KernelModel.BigUint
public import KernelModel.Std
public import KernelModel.Collections
public import KernelModel.HashExternal
public import KernelModel.StdExtra
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
open Kernel

/-! ### Remaining host / formatting / in-house / M4-backing external declarations -/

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

/-- [core::fmt::{impl core::fmt::Debug for [T]}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3127:4-3127:50
    Name pattern: [core::fmt::{core::fmt::Debug<[@T]>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<[@T]>}::fmt"]
axiom Slice.Insts.CoreFmtDebug.fmt
  {T : Type _} (DebugInst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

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

-- `core.mem.size_of` is declared in `KernelModel.Std` so `Vec.reserve`, `SmallVec.with_capacity`,
-- and `HashMap.reserve` can check byte-size capacity overflow against `isize::MAX`.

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

/-- [core::option::{impl core::fmt::Debug for core::option::Option<T>}::fmt]:
    Source: '/rustc/library/core/src/option.rs', lines 592:15-592:20
    Name pattern: [core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt"]
axiom core.option.Option.Insts.CoreFmtDebug.fmt
  {T : Type _} (fmtDebugInst : core.fmt.Debug T) :
  Option T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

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

/-- [leap_kernel::storage::packed::{leap_kernel::storage::packed::Pages<T>}::get]:
    Source: 'src/storage/packed.rs', lines 55:4-59:5 -/
axiom storage.packed.Pages.get
  {T : Type _} : storage.packed.Pages T → Std.Usize → Result T

/-- [leap_kernel::storage::packed::{leap_kernel::storage::packed::HashSlots}::as_slice]:
    Source: 'src/storage/packed.rs', lines 126:4-128:5 -/
axiom storage.packed.HashSlots.as_slice
  : storage.packed.HashSlots → Result (Slice Std.U64)

/-- [alloc::fmt::format]:
    Source: '/rustc/library/alloc/src/fmt.rs', lines 651:0-651:52
    Name pattern: [alloc::fmt::format]
    Visibility: public -/
@[rust_fun "alloc::fmt::format"]
axiom alloc.fmt.format : core.fmt.Arguments → Result String

/-- [leap_kernel::quotient::declare]:
    Source: 'src/quotient.rs', lines 16:0-94:1 -/
axiom quotient.declare
  :
  parse.Input → env.Decl → Str → Result ((core.result.Result Unit
    (error_ast.Error error.Diagnostic)) × parse.Input)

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

/-- [alloc::string::{impl alloc::string::ToString for T}::to_string]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2965:4-2965:33
    Name pattern: [alloc::string::{alloc::string::ToString<@T>}::to_string]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
axiom alloc.string.ToString.Blanket.to_string
  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String

/-- [std::panic::catch_unwind::<core::panic::unwind_safe::AssertUnwindSafe<leap_kernel::parse::worker_entry::{closure}<_, _, _, _, _, _, _, _, _, _, _>>, core::result::Result<(), (usize, leap_kernel::error_ast::Error<leap_kernel::error::Diagnostic>)>>]:
    Source: '/rustc/library/std/src/panic.rs', lines 358:0-358:72
    Name pattern: [std::panic::catch_unwind]
    Visibility: public -/
@[rust_fun "std::panic::catch_unwind"]
axiom
  std.panic.catch_unwindAssertUnwindSafeworker_entryclosureResultTuplePairUsizeErrorDiagnostic
  (corepanicunwind_safeUnwindSafeAssertUnwindSafeworker_entryclosureInst :
  core.panic.unwind_safe.UnwindSafeAssertUnwindSafeworker_entryclosure) :
  core.panic.unwind_safe.AssertUnwindSafe parse.worker_entry.closure → Result
    ((core.result.Result (core.result.Result Unit (Std.Usize × (error_ast.Error
    error.Diagnostic))) (Dyn.{0, 0} (fun (_dyn : Type 0) => core.any.Any.{0} _dyn))) ×
    (core.panic.unwind_safe.AssertUnwindSafe parse.worker_entry.closure) ×
    (core.panic.unwind_safe.AssertUnwindSafe parse.worker_entry.closure) ×
    (core.panic.unwind_safe.AssertUnwindSafe parse.worker_entry.closure) ×
    (core.panic.unwind_safe.AssertUnwindSafe parse.worker_entry.closure))

/-- [std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<T>}::new]:
    Source: '/rustc/library/std/src/sync/poison/mutex.rs', lines 350:4-350:38
    Name pattern: [std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<@T>}::new]
    Visibility: public -/
@[rust_fun
  "std::sync::poison::mutex::{std::sync::poison::mutex::Mutex<@T>}::new"]
axiom std.sync.poison.mutex.Mutex.new
  {T : Type _} : T → Result (std.sync.poison.mutex.Mutex T)

/-- [core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::new]:
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 2882:12-2882:50; this code is generated from a macro invocation at: '/rustc/library/core/src/sync/atomic.rs', lines 4040:0-4057:1
    Name pattern: [core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::new]
    Visibility: public -/
@[rust_fun
  "core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::new"]
axiom core.sync.atomic.AtomicU8Align1U8.new
  :
  Std.U8 → Result (core.sync.atomic.Atomic Std.U8
    (core.sync.atomic.private.Align1 Std.U8))

/-- [leap_kernel::flat::{leap_kernel::flat::Image}::u32s]:
    Source: 'src/flat.rs', lines 88:4-90:5
    Visibility: public -/
axiom flat.Image.u32s : flat.Image → Std.Usize → Result (Slice Std.U32)

/-- [leap_kernel::flat::HINT_TABLE]
    Source: 'src/flat.rs', lines 17:0-17:32
    Visibility: public -/
def flat.HINT_TABLE : Result Std.Usize := ok 9#usize

/-- [leap_kernel::flat::HINTS]
    Source: 'src/flat.rs', lines 16:0-16:27
    Visibility: public -/
def flat.HINTS : Result Std.Usize := ok 8#usize

/-- [core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::load]:
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 3141:12-3141:66; this code is generated from a macro invocation at: '/rustc/library/core/src/sync/atomic.rs', lines 4040:0-4057:1
    Name pattern: [core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::load]
    Visibility: public -/
@[rust_fun
  "core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::load"]
axiom core.sync.atomic.AtomicU8Align1U8.load
  :
  core.sync.atomic.Atomic Std.U8 (core.sync.atomic.private.Align1 Std.U8) →
    core.sync.atomic.Ordering → Result Std.U8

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

/-- [num_traits::cast::ToPrimitive::to_u32]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-traits-0.2.19/src/cast.rs', lines 85:4-85:35
    Name pattern: [num_traits::cast::ToPrimitive::to_u32]
    Visibility: public -/
@[trait_default, rust_fun "num_traits::cast::ToPrimitive::to_u32"]
def num_traits.cast.ToPrimitive.to_u32.default
  {Self : Type _} (ToPrimitiveInst : num_traits.cast.ToPrimitive Self) :
  Self → Result (Option Std.U32) :=
  fun x => do
    let o ← ToPrimitiveInst.to_u64 x
    match o with
    | none => ok none
    | some v =>
      if h : v.val ≤ U32.max then
        ok (some (U32.ofNatCore v.val (by simp [U32.max, U32.numBits, UScalarTy.numBits] at h ⊢; omega)))
      else
        ok none

/-- [leap_kernel::parse::checkers::{leap_kernel::parse::checkers::Handle<T>}::wait]:
    Source: 'src/parse/checkers.rs', lines 14:4-16:5 -/
axiom parse.checkers.Handle.wait
  {T : Type _} :
  parse.checkers.Handle T → Result (core.result.Result T
    std.sync.mpsc.RecvError)

/-- [alloc::sync::{alloc::sync::Arc<T>}::ptr_eq]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2276:4-2276:52
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::ptr_eq]
    Visibility: public -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::ptr_eq"]
axiom alloc.sync.Arc.ptr_eq
  {T : Type _} (A : Type _) : alloc.sync.Arc T → alloc.sync.Arc T → Result Bool

/-- [leap_kernel::limits::beat]:
    Source: 'src/limits.rs', lines 110:0-125:1 -/
axiom limits.beat
  : Result (core.result.Result Unit (error_ast.Error error.Diagnostic))

/-- [leap_kernel::limits::recursion_limit]:
    Source: 'src/limits.rs', lines 96:0-98:1 -/
def limits.recursion_limit : Std.U32 → Std.U32 → Result Std.U32 :=
  fun configured physical =>
    if configured = 0#u32 then
      ok physical
    else
      let scaled := min (configured.val * 16) U32.max
      if physical.val ≤ scaled then
        ok physical
      else
        ok (U32.ofNatCore scaled (by
          have hle : scaled ≤ U32.max := Nat.min_le_right _ _
          simp only [U32.max, U32.numBits, UScalarTy.numBits] at hle ⊢
          omega))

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

/-- [std::sync::once_lock::{std::sync::once_lock::OnceLock<T>}::new]:
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 140:4-140:37
    Name pattern: [std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new]
    Visibility: public -/
@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new"]
axiom std.sync.once_lock.OnceLock.new
  (T : Type _) : Result (std.sync.once_lock.OnceLock T)

/-- [alloc::string::{impl core::fmt::Debug for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2793:4-2793:60
    Name pattern: [alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Debug<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDebug.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- [alloc::string::{impl core::fmt::Display for alloc::string::String}::fmt]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2785:4-2785:60
    Name pattern: [alloc::string::{core::fmt::Display<alloc::string::String>}::fmt]
    Visibility: public -/
@[rust_fun "alloc::string::{core::fmt::Display<alloc::string::String>}::fmt"]
axiom alloc.string.String.Insts.CoreFmtDisplay.fmt
  :
  String → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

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

/-- [leap_kernel::limits::{leap_kernel::limits::Scope}::exit]:
    Source: 'src/limits.rs', lines 78:4-83:5 -/
axiom limits.Scope.exit
  {T : Type _} :
  limits.Scope → core.result.Result T (error_ast.Error error.Diagnostic) →
    Result (core.result.Result T (error_ast.Error error.Diagnostic))

/-- [leap_kernel::limits::{leap_kernel::limits::Limits}::enter]:
    Source: 'src/limits.rs', lines 64:4-66:5 -/
axiom limits.Limits.enter : limits.Limits → Result limits.Scope

/-- [leap_kernel::limits::{leap_kernel::limits::Limits}::max_rec_depth]:
    Source: 'src/limits.rs', lines 55:4-57:5 -/
def limits.Limits.max_rec_depth : limits.Limits → Result Std.U32 :=
  fun l => ok l.max_rec_depth_val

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

/-- [std::io::stdio::_eprint]:
    Source: '/rustc/library/std/src/io/stdio.rs', lines 1326:0-1326:40
    Name pattern: [std::io::stdio::_eprint]
    Visibility: public -/
@[rust_fun "std::io::stdio::_eprint"]
axiom std.io.stdio._eprint : core.fmt.Arguments → Result Unit

/-- [std::env::var_os]:
    Source: '/rustc/library/std/src/env.rs', lines 264:0-264:58
    Name pattern: [std::env::var_os]
    Visibility: public -/
@[rust_fun "std::env::var_os"]
axiom std.env.var_os
  {K : Type _} (coreconvertAsRefKOsStrInst : core.convert.AsRef K
  std.ffi.os_str.OsStr) :
  K → Result (Option std.ffi.os_str.OsString)

/-- [core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::store]:
    Source: '/rustc/library/core/src/sync/atomic.rs', lines 3220:12-3220:70; this code is generated from a macro invocation at: '/rustc/library/core/src/sync/atomic.rs', lines 4040:0-4057:1
    Name pattern: [core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::store]
    Visibility: public -/
@[rust_fun
  "core::sync::atomic::{core::sync::atomic::Atomic<u8, core::sync::atomic::private::Align1<u8>>}::store"]
axiom core.sync.atomic.AtomicU8Align1U8.store
  :
  core.sync.atomic.Atomic Std.U8 (core.sync.atomic.private.Align1 Std.U8) →
    Std.U8 → core.sync.atomic.Ordering → Result Unit

/-- [leap_kernel::parse::checkers::run]:
    Source: 'src/parse/checkers.rs', lines 40:0-79:1 -/
axiom parse.checkers.run
  {T : Type _} {T1 : Type _} (coreopsfunctionFnOnceT1TuplePairTBoolInst :
  core.ops.function.FnOnce T1 Unit (T × Bool)) :
  T1 → Result (core.result.Result (parse.checkers.Handle T)
    core.io.error.Error)

/-- [leap_kernel::limits::{leap_kernel::limits::Limits}::declaring]:
    Source: 'src/limits.rs', lines 51:4-53:5 -/
axiom limits.Limits.declaring : Result limits.Limits

/-- [leap_kernel::inductive::add_typed]:
    Source: 'src/inductive.rs', lines 507:0-547:1 -/
axiom inductive.add_typed
  :
  parse.Input → declaration.InductiveBlock → Result ((core.result.Result Unit
    (error_ast.Error error.Diagnostic)) × parse.Input)

/-- [leap_kernel::declaration::{leap_kernel::parse::Input}::mutual_definition_block]:
    Source: 'src/declaration.rs', lines 296:4-324:5 -/
axiom declaration.Input.mutual_definition_block
  :
  parse.Input → alloc.vec.Vec declaration.MutualDefinition → declaration.Safety
    → Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input)

/-- [alloc::sync::{alloc::sync::Arc<T>}::strong_count]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2133:4-2133:45
    Name pattern: [alloc::sync::{alloc::sync::Arc<@T>}::strong_count]
    Visibility: public -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::strong_count"]
axiom alloc.sync.Arc.strong_count
  {T : Type _} (A : Type _) : alloc.sync.Arc T → Result Std.Usize

/-- [leap_kernel::parse::claim_range]:
    Source: 'src/parse.rs', lines 2282:0-2321:1 -/
axiom parse.claim_range
  :
  Slice (std.sync.poison.mutex.Mutex (Std.Usize × Std.Usize)) → Std.Usize →
    Result (Option (Std.Usize × Std.Usize))
