module
public import Kernel.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open Kernel
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-!
The imported `Hasher` dictionary exposes only `write` and `finish`, and `Hash` exposes only `hash`. Rust permits distinct typed-write, `write_str`, `write_length_prefix` and `hash_slice` implementations with identical retained fields. The erased methods cannot be recovered from those fields. In particular rustc-hash overrides the primitive writes: replacing `write_u32` by `write(to_ne_bytes)` gives a different hash. These declarations are unresolved extraction boundaries, not a proof of refinement for arbitrary Rust dictionaries. A complete interface must retain method dispatch and primitive slice specialization. No numeric hash equation is asserted here. Tuple, Box, String and Vec delegation is defined in `Kernel.Model.Library`.
-/

/-- Erased hash dispatch boundary; see the module contract.

    [core::hash::impls::{impl core::hash::Hash for u32}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<u32>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u32>}::hash"]
axiom U32.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U32 → H → Result H

/-- Erased hash dispatch boundary; see the module contract.

    [core::hash::impls::{impl core::hash::Hash for u64}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<u64>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u64>}::hash"]
axiom U64.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U64 → H → Result H

/-- Erased hash dispatch boundary; see the module contract.

    [core::hash::impls::{impl core::hash::Hash for u128}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<u128>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<u128>}::hash"]
axiom U128.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.U128 → H → Result H

/-- Erased hash dispatch boundary; see the module contract.

    [core::hash::impls::{impl core::hash::Hash for isize}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<isize>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<isize>}::hash"]
axiom Isize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.Isize → H → Result H

/-- Erased hash dispatch boundary; see the module contract.

    [core::hash::impls::{impl core::hash::Hash for bool}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 849:8-849:48
    Name pattern: [core::hash::impls::{core::hash::Hash<bool>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<bool>}::hash"]
axiom Bool.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Bool → H → Result H

/-- Erased hash dispatch boundary; see the module contract.

    [core::hash::impls::{impl core::hash::Hash for str}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 865:8-865:48
    Name pattern: [core::hash::impls::{core::hash::Hash<str>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<str>}::hash"]
axiom Str.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Str → H → Result H

/-- Erased hash dispatch boundary; see the module contract.

    [core::hash::impls::{impl core::hash::Hash for [T]}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 934:8-934:48
    Name pattern: [core::hash::impls::{core::hash::Hash<[@T]>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<[@T]>}::hash"]
axiom Slice.Insts.CoreHashHash.hash
  {T : Type _} {H : Type _} (HashInst : core.hash.Hash T) (HasherInst :
  core.hash.Hasher H) :
  Slice T → H → Result H

/-- Erased hash dispatch boundary; see the module contract.

    [core::option::{impl core::hash::Hash for core::option::Option<T>}::hash]:
    Source: '/rustc/library/core/src/option.rs', lines 592:22-592:26
    Name pattern: [core::option::{core::hash::Hash<core::option::Option<@T>>}::hash]
    Visibility: public -/
@[rust_fun "core::option::{core::hash::Hash<core::option::Option<@T>>}::hash"]
axiom core.option.Option.Insts.CoreHashHash.hash
  {T : Type _} {__H : Type _} (hashHashInst : core.hash.Hash T) (hashHasherInst
  : core.hash.Hasher __H) :
  Option T → __H → Result __H


/-- BigUint hashes its canonical native-limb vector. The imported Hasher dictionary erases primitive-write overrides and Hash erases primitive `hash_slice` specialization; see `Kernel.HashExternal`. This is an unresolved extraction boundary, with no numeric hash equation or arbitrary-dictionary refinement claim. -/
@[rust_fun
  "num_bigint::biguint::{core::hash::Hash<num_bigint::biguint::BigUint>}::hash"]
axiom num_bigint.biguint.BigUint.Insts.CoreHashHash.hash
  {H : Type _} (corehashHasherInst : core.hash.Hasher H) :
  num_bigint.biguint.BigUint → H → Result H
