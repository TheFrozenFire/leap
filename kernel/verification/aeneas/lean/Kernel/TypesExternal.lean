-- [leap_kernel]: the external types the translation leaves opaque, with the
-- models the proofs need (serde_json's Map as a list of entries). Aeneas
-- generates the opaque declarations in TypesExternal_Template.lean.
module
public import Aeneas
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

/-- [core::mem::alignment::Alignment]
    Source: '/rustc/library/core/src/mem/alignment.rs', lines 17:0-17:20
    Name pattern: [core::mem::alignment::Alignment]
    Visibility: public -/
@[rust_type "core::mem::alignment::Alignment"]
axiom core.mem.alignment.Alignment : Type

/-- [core::array::iter::IntoIter]
    Source: '/rustc/library/core/src/array/iter.rs', lines 20:0-20:38
    Name pattern: [core::array::iter::IntoIter]
    Visibility: public -/
@[rust_type "core::array::iter::IntoIter"]
axiom core.array.iter.IntoIter (T : Type _) (N : Std.Usize) : Type

/-- [core::iter::adapters::filter::Filter]
    Source: '/rustc/library/core/src/iter/adapters/filter.rs', lines 21:0-21:23
    Name pattern: [core::iter::adapters::filter::Filter]
    Visibility: public -/
@[rust_type "core::iter::adapters::filter::Filter"]
axiom core.iter.adapters.filter.Filter (I : Type _) (P : Type _) : Type

/-- [core::iter::adapters::chain::Chain]
    Source: '/rustc/library/core/src/iter/adapters/chain.rs', lines 23:0-23:22
    Name pattern: [core::iter::adapters::chain::Chain]
    Visibility: public -/
@[rust_type "core::iter::adapters::chain::Chain"]
axiom core.iter.adapters.chain.Chain (A : Type _) (B : Type _) : Type

/-- [std::collections::hash::map::HashMap]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 245:0-250:1
    Name pattern: [std::collections::hash::map::HashMap]
    Visibility: public -/
@[rust_type "std::collections::hash::map::HashMap"]
axiom std.collections.hash.map.HashMap (K : Type _) (V : Type _) (S : Type _)
  (A : Type _) : Type

/-- [num_bigint::biguint::BigUint]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/biguint.rs', lines 46:0-46:18
    Name pattern: [num_bigint::biguint::BigUint]
    Visibility: public -/
@[rust_type "num_bigint::biguint::BigUint"]
axiom num_bigint.biguint.BigUint : Type

/-- [core::io::error::Error]
    Source: '/rustc/library/core/src/io/error.rs', lines 87:0-87:16
    Name pattern: [core::io::error::Error]
    Visibility: public -/
@[rust_type "core::io::error::Error"]
axiom core.io.error.Error : Type

/-- [std::thread::join_handle::JoinHandle]
    Source: '/rustc/library/std/src/thread/join_handle.rs', lines 71:0-71:24
    Name pattern: [std::thread::join_handle::JoinHandle]
    Visibility: public -/
@[rust_type "std::thread::join_handle::JoinHandle"]
axiom std.thread.join_handle.JoinHandle (T : Type _) : Type

/-- [std::collections::hash::set::HashSet]
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 126:0-130:1
    Name pattern: [std::collections::hash::set::HashSet]
    Visibility: public -/
@[rust_type "std::collections::hash::set::HashSet"]
axiom std.collections.hash.set.HashSet (T : Type _) (S : Type _) (A : Type _) :
  Type

/-- [core::mem::maybe_uninit::MaybeUninit]
    Source: '/rustc/library/core/src/mem/maybe_uninit.rs', lines 355:0-355:24
    Name pattern: [core::mem::maybe_uninit::MaybeUninit]
    Visibility: public -/
@[rust_type "core::mem::maybe_uninit::MaybeUninit"]
axiom core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type

/-- [core::num::error::ParseIntError]
    Source: '/rustc/library/core/src/num/error.rs', lines 69:0-69:24
    Name pattern: [core::num::error::ParseIntError]
    Visibility: public -/
@[rust_type "core::num::error::ParseIntError"]
axiom core.num.error.ParseIntError : Type

/-- [serde_json::number::Number]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/number.rs', lines 22:0-22:17
    Name pattern: [serde_json::number::Number]
    Visibility: public -/
@[rust_type "serde_json::number::Number"]
axiom serde_json.number.Number : Type

/-- [serde_json::map::Map]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/map.rs', lines 34:0-34:20
    Name pattern: [serde_json::map::Map]
    Visibility: public -/
@[rust_type "serde_json::map::Map"]
structure serde_json.map.Map (K : Type) (V : Type) : Type where
  entries : List (K × V)

/-- [core::str::error::Utf8Error]
    Source: '/rustc/library/core/src/str/error.rs', lines 47:0-47:20
    Name pattern: [core::str::error::Utf8Error]
    Visibility: public -/
@[rust_type "core::str::error::Utf8Error"]
axiom core.str.error.Utf8Error : Type

/-- [core::str::iter::Bytes]
    Source: '/rustc/library/core/src/str/iter.rs', lines 284:0-284:20
    Name pattern: [core::str::iter::Bytes]
    Visibility: public -/
@[rust_type "core::str::iter::Bytes"]
axiom core.str.iter.Bytes : Type

/-- [std::collections::hash::map::Iter]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1575:0-1575:33
    Name pattern: [std::collections::hash::map::Iter]
    Visibility: public -/
@[rust_type "std::collections::hash::map::Iter"]
axiom std.collections.hash.map.Iter (K : Type _) (V : Type _) : Type

/-- [std::collections::hash::map::VacantEntry]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1999:0-2004:1
    Name pattern: [std::collections::hash::map::VacantEntry]
    Visibility: public -/
@[rust_type "std::collections::hash::map::VacantEntry" (mutRegions := #[0])]
axiom std.collections.hash.map.VacantEntry (K : Type _) (V : Type _) (A :
  Type _) : Type

/-- [std::collections::hash::map::OccupiedEntry]
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1977:0-1982:1
    Name pattern: [std::collections::hash::map::OccupiedEntry]
    Visibility: public -/
@[rust_type "std::collections::hash::map::OccupiedEntry" (mutRegions := #[0])]
axiom std.collections.hash.map.OccupiedEntry (K : Type _) (V : Type _) (A :
  Type _) : Type

/-- [std::collections::hash::set::IntoIter]
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1469:0-1472:1
    Name pattern: [std::collections::hash::set::IntoIter]
    Visibility: public -/
@[rust_type "std::collections::hash::set::IntoIter"]
axiom std.collections.hash.set.IntoIter (K : Type _) (A : Type _) : Type

/-- [std::ffi::os_str::OsStr]
    Source: '/rustc/library/std/src/ffi/os_str.rs', lines 115:0-115:16
    Name pattern: [std::ffi::os_str::OsStr]
    Visibility: public -/
@[rust_type "std::ffi::os_str::OsStr"]
axiom std.ffi.os_str.OsStr : Type

/-- [std::ffi::os_str::OsString]
    Source: '/rustc/library/std/src/ffi/os_str.rs', lines 93:0-93:19
    Name pattern: [std::ffi::os_str::OsString]
    Visibility: public -/
@[rust_type "std::ffi::os_str::OsString"]
axiom std.ffi.os_str.OsString : Type

/-- [std::sync::mpsc::Receiver]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 181:0-181:22
    Name pattern: [std::sync::mpsc::Receiver]
    Visibility: public -/
@[rust_type "std::sync::mpsc::Receiver"]
axiom std.sync.mpsc.Receiver (T : Type _) : Type

/-- [std::sync::mpsc::SyncSender]
    Source: '/rustc/library/std/src/sync/mpsc.rs', lines 399:0-399:24
    Name pattern: [std::sync::mpsc::SyncSender]
    Visibility: public -/
@[rust_type "std::sync::mpsc::SyncSender"]
axiom std.sync.mpsc.SyncSender (T : Type _) : Type

/-- [std::sync::once_lock::OnceLock]
    Source: '/rustc/library/std/src/sync/once_lock.rs', lines 109:0-109:22
    Name pattern: [std::sync::once_lock::OnceLock]
    Visibility: public -/
@[rust_type "std::sync::once_lock::OnceLock"]
axiom std.sync.once_lock.OnceLock (T : Type _) : Type

/-- [alloc::vec::drain::Drain]
    Source: '/rustc/library/alloc/src/vec/drain.rs', lines 21:0-25:1
    Name pattern: [alloc::vec::drain::Drain]
    Visibility: public -/
@[rust_type "alloc::vec::drain::Drain"]
axiom alloc.vec.drain.Drain (T : Type _) (A : Type _) : Type

/-- [num_bigint::ParseBigIntError]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/lib.rs', lines 129:0-129:27
    Name pattern: [num_bigint::ParseBigIntError]
    Visibility: public -/
@[rust_type "num_bigint::ParseBigIntError"]
axiom num_bigint.ParseBigIntError : Type

/-- [rustc_hash::FxHasher]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rustc-hash-2.1.3/src/lib.rs', lines 65:0-65:19
    Name pattern: [rustc_hash::FxHasher]
    Visibility: public -/
@[rust_type "rustc_hash::FxHasher"]
axiom rustc_hash.FxHasher : Type

/-- [serde_json::error::Error]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/error.rs', lines 17:0-17:16
    Name pattern: [serde_json::error::Error]
    Visibility: public -/
@[rust_type "serde_json::error::Error"]
axiom serde_json.error.Error : Type

/-- [serde_json::map::Iter]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.154/src/map.rs', lines 1068:0-1068:19
    Name pattern: [serde_json::map::Iter]
    Visibility: public -/
@[rust_type "serde_json::map::Iter"]
axiom serde_json.map.Iter : Type

/-- [smallvec::SmallVec]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 833:0-833:29
    Name pattern: [smallvec::SmallVec]
    Visibility: public -/
@[rust_type "smallvec::SmallVec"]
axiom smallvec.SmallVec (A : Type _) (Clause0_Item : Type _) : Type

/-- [smallvec::IntoIter]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/smallvec-1.16.4/src/lib.rs', lines 2460:0-2460:29
    Name pattern: [smallvec::IntoIter]
    Visibility: public -/
@[rust_type "smallvec::IntoIter"]
axiom smallvec.IntoIter (A : Type _) (Clause0_Item : Type _) : Type

