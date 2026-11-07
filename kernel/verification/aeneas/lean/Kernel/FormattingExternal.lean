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
Formatting is reachable from successful installation and checking, as well as error paths. `Environment.intern_name` and `append_after` construct interned names; `inductive.fresh_universe`, `Nested.recursor_names` and `Nested.auxiliary_name` construct names tested for equality and collisions. Numeric `ToString` is used on these paths. `Checker.show`/`Engine.show`, error context and stderr diagnostics also use formatting.

The imported `core.fmt.Arguments` and `core.fmt.rt.Argument` are both `Unit`; their constructors discard literal pieces and argument values. Consequently all `alloc.fmt.format` calls have the same argument in this translation. An axiom at that signature cannot restore the lost distinctions, such as `u1` versus `u2`. The formatting declarations remain explicit unresolved boundaries. A verdict-refinement proof must preserve formatting arguments or prove suitable concrete name-construction models against repaired extraction. Sink-only formatter operations additionally hide flags and output state. Box, String and Cow forwarding has concrete definitions in `Kernel.Model.Library`.
-/

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2627:4-2632:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field2_finish"]
axiom core.fmt.Formatter.debug_tuple_field2_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2644:4-2650:15
    Name pattern: [core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Formatter<'a>}::debug_tuple_field3_finish"]
axiom core.fmt.Formatter.debug_tuple_field3_finish
  :
  core.fmt.Formatter → Str → Dyn (fun _dyn => core.fmt.Debug _dyn) → Dyn (fun
    _dyn => core.fmt.Debug _dyn) → Dyn (fun _dyn => core.fmt.Debug _dyn) →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::fmt::{impl core::fmt::Debug for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2917:4-2917:50
    Name pattern: [core::fmt::{core::fmt::Debug<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
axiom Str.Insts.CoreFmtDebug.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::fmt::{impl core::fmt::Display for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2965:4-2965:50
    Name pattern: [core::fmt::{core::fmt::Display<str>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Display<str>}::fmt"]
axiom Str.Insts.CoreFmtDisplay.fmt
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::fmt::{impl core::fmt::Debug for (U, T)}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3094:16-3094:62; this code is generated from a macro invocation at: '/rustc/library/core/src/fmt/mod.rs', lines 3123:0-3123:46
    Name pattern: [core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt"]
axiom Pair.Insts.CoreFmtDebug.fmt
  {U : Type _} {T : Type _} (DebugInst : core.fmt.Debug U) (DebugInst1 :
  core.fmt.Debug T) :
  (U × T) → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::fmt::{impl core::fmt::Debug for (W, V, U, T)}::fmt]:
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

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::fmt::{impl core::fmt::Debug for [T]}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 3127:4-3127:50
    Name pattern: [core::fmt::{core::fmt::Debug<[@T]>}::fmt]
    Visibility: public -/
@[rust_fun "core::fmt::{core::fmt::Debug<[@T]>}::fmt"]
axiom Slice.Insts.CoreFmtDebug.fmt
  {T : Type _} (DebugInst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::num::error::{impl core::fmt::Debug for core::num::error::TryFromIntError}::fmt]:
    Source: '/rustc/library/core/src/num/error.rs', lines 8:9-8:14
    Name pattern: [core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
axiom core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
  :
  core.num.error.TryFromIntError → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::option::{impl core::fmt::Debug for core::option::Option<T>}::fmt]:
    Source: '/rustc/library/core/src/option.rs', lines 592:15-592:20
    Name pattern: [core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt"]
axiom core.option.Option.Insts.CoreFmtDebug.fmt
  {T : Type _} (fmtDebugInst : core.fmt.Debug T) :
  Option T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::result::{impl core::fmt::Debug for core::result::Result<T, E>}::fmt]:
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

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [core::str::error::{impl core::fmt::Debug for core::str::error::Utf8Error}::fmt]:
    Source: '/rustc/library/core/src/str/error.rs', lines 45:37-45:42
    Name pattern: [core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt]
    Visibility: public -/
@[rust_fun
  "core::str::error::{core::fmt::Debug<core::str::error::Utf8Error>}::fmt"]
axiom core.str.error.Utf8Error.Insts.CoreFmtDebug.fmt
  :
  core.str.error.Utf8Error → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [alloc::fmt::format]:
    Source: '/rustc/library/alloc/src/fmt.rs', lines 651:0-651:52
    Name pattern: [alloc::fmt::format]
    Visibility: public -/
@[rust_fun "alloc::fmt::format"]
axiom alloc.fmt.format : core.fmt.Arguments → Result String

/-- Opaque formatting boundary; no output or sink-success equation is assumed.

    [alloc::string::{impl alloc::string::ToString for T}::to_string]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2965:4-2965:33
    Name pattern: [alloc::string::{alloc::string::ToString<@T>}::to_string]
    Visibility: public -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
axiom alloc.string.ToString.Blanket.to_string
  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String
