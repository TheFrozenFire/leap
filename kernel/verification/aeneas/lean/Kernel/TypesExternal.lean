-- External types not provided by Aeneas. Library models are imported below; the types left here are opaque.
module
public import Aeneas
public import Kernel.Model.BigUintTypes
public import Kernel.Model.StdTypes
public import Kernel.Model.CollectionsTypes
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

/-- A shell handle interpreted by `Kernel.Shell.joinResult`, outside the sequential semantic roots.

    [std::thread::join_handle::JoinHandle]
    Source: '/rustc/library/std/src/thread/join_handle.rs', lines 71:0-71:24
    Name pattern: [std::thread::join_handle::JoinHandle]
    Visibility: public -/
@[rust_type "std::thread::join_handle::JoinHandle"]
axiom std.thread.join_handle.JoinHandle (T : Type _) : Type

/-- [core::num::nonzero::NonZero]: a `T` other than zero, held as a `T::NonZeroInner`.
    Source: '/rustc/library/core/src/num/nonzero.rs', lines 112:0-112:40
    Name pattern: [core::num::nonzero::NonZero]
    Visibility: public -/
@[rust_type "core::num::nonzero::NonZero"]
structure core.num.nonzero.NonZero (T : Type _) (Clause0_NonZeroInner : Type _) : Type where
  inner : Clause0_NonZeroInner

/-- [core::num::niche_types::NonZeroUsizeInner]: a `usize` other than zero.
    Source: '/rustc/library/core/src/num/niche_types.rs', lines 20:8-20:55; this code is generated from a macro invocation at: '/rustc/library/core/src/num/niche_types.rs', lines 115:0-139:1
    Name pattern: [core::num::niche_types::NonZeroUsizeInner]
    Visibility: public -/
@[rust_type "core::num::niche_types::NonZeroUsizeInner"]
structure core.num.niche_types.NonZeroUsizeInner : Type where
  val : Std.Usize
  ne_zero : val.val ≠ 0

/-- A reader-thread channel hidden by the `ingest.lines` shell contract.

    [std::sync::mpsc::Receiver]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 181:0-181:22
    Name pattern: [std::sync::mpsc::Receiver]
    Visibility: public -/
@[rust_type "std::sync::mpsc::Receiver"]
axiom std.sync.mpsc.Receiver (T : Type _) : Type

/-- A reader-thread channel hidden by the `ingest.lines` shell contract.

    [std::sync::mpsc::SyncSender]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 399:0-399:24
    Name pattern: [std::sync::mpsc::SyncSender]
    Visibility: public -/
@[rust_type "std::sync::mpsc::SyncSender"]
axiom std.sync.mpsc.SyncSender (T : Type _) : Type

/-- A token for a OnceLock cell. The extracted API erases cell identity and interior updates; this type deliberately records no cache value. The program-specific coherence obligation is `LibraryModel.CacheCoherent`. -/
@[rust_type "std::sync::once_lock::OnceLock"]
def std.sync.once_lock.OnceLock (T : Type _) : Type := Unit

/-- The fixed semantic sequence represented by a trusted packed base. The Rust
page cache, image ownership and decoder function pointer are erased. Establishing
that the safe Rust decoder implements this sequence is a storage-refinement
obligation, independent of declaration checking. -/
@[rust_type "leap_kernel::storage::packed::Pages"]
def Kernel.storage.packed.Pages (T : Type _) : Type _ := List T

/-- Bounds-checked section rows of an immutable bootstrap registry. Invalid name,
level or term records are represented by an empty entry at their physical index. -/
@[rust_type "leap_kernel::storage::packed::MappedArtifactRows"]
structure Kernel.storage.packed.MappedArtifactRows where
  names : List (Option Std.U32)
  levels : List (Option (Std.U32 × Bool))
  terms : List (Option Std.U32)
  declarations : List (Std.U32 × (Array Std.U8 32#usize × Std.U32))
