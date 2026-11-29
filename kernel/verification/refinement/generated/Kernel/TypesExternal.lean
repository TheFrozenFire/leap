-- Reviewed external type interface for `Kernel.Types`.
-- Pure foreign library types are linked from `KernelModel.*Types` before `Kernel.Types` elaborates.
-- Raw Aeneas template is preserved separately in `TypesExternal_Template.lean`.
module
public import Aeneas
public import KernelModel.BigUintTypes
public import KernelModel.StdTypes
public import KernelModel.CollectionsTypes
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

/-! ### Remaining opaque host / concurrency / M4-backing types (12 of 36 template types) -/

/-- [core::any::TypeId] (runtime type identity for panic payloads). -/
@[rust_type "core::any::TypeId"]
axiom core.any.TypeId : Type

/-- [core::sync::atomic::Atomic] (concurrent atomic storage; host primitive). -/
@[rust_type "core::sync::atomic::Atomic"]
axiom core.sync.atomic.Atomic (T : Type _) (Clause0_Storage : Type _) : Type

/-- [core::sync::atomic::private::Align1] (atomic alignment marker; host primitive). -/
@[rust_type "core::sync::atomic::private::Align1"]
axiom core.sync.atomic.private.Align1 (T : Type _) : Type

/-- [std::sync::poison::mutex::Mutex] (concurrent mutex; host primitive). -/
@[rust_type "std::sync::poison::mutex::Mutex"]
axiom std.sync.poison.mutex.Mutex (T : Type _) : Type

/-- [std::sync::once_lock::OnceLock] (one-time initialized cell; stateful host primitive). -/
@[rust_type "std::sync::once_lock::OnceLock"]
axiom std.sync.once_lock.OnceLock (T : Type _) : Type

/-- [leap_kernel::limits::Limits] (in-house resource/cancellation limits; `max_rec_depth` field
exposed for pure `Limits.max_rec_depth`). -/
structure limits.Limits where
  heartbeats : Std.U64
  max_rec_depth_val : Std.U32

/-- [leap_kernel::limits::Scope] (in-house limits scope guard). -/
axiom limits.Scope : Type

/-- [leap_kernel::parse::checkers::Handle] (in-house worker pool join handle). -/
axiom parse.checkers.Handle (T : Type _) : Type

/-- [leap_kernel::flat::Image] (M4 flat-mapped snapshot image). -/
axiom flat.Image : Type

/-- [leap_kernel::storage::packed::HashSlots] (M4 packed snapshot hash slots). -/
axiom storage.packed.HashSlots : Type

/-- [leap_kernel::storage::packed::Pages] (M4 packed snapshot pages). -/
axiom storage.packed.Pages (T : Type _) : Type

/-- [leap_kernel::storage::packed::MappedArtifactRows] (M4 mapped artifact rows). -/
axiom storage.packed.MappedArtifactRows : Type
