import Proof.Native.FixedUniverses
import Proof.Native.FixedHints

open Aeneas Aeneas.Std Result

/-! Checked reduction rules for the fixed reference certificate generator. -/

attribute [cbv_opaque] Result.ok Aeneas.Std.bind
attribute [cbv_eval] bind_ok
attribute [cbv_opaque] UScalar.ofNatCore UScalar.val Usize.max
attribute [cbv_eval] UScalar.ofNatCore_val_eq
attribute [cbv_opaque] Array.val Array.make Array.from alloc.vec.Vec.val
  alloc.vec.Vec.from Slice.val Slice.from
attribute [cbv_eval] Array.make_val Array.from_val alloc.vec.Vec.from_val Slice.from_val
attribute [cbv_eval] U8.max_def U8.numBits_def U16.max_def U16.numBits_def
  U32.max_def U32.numBits_def U64.max_def U64.numBits_def U128.max_def U128.numBits_def

namespace Kernel.Proof.Native.FixedEval

theorem bind_left {α β : Type} (before after : Result α) (next : α → Result β)
    (h : before = after) : Aeneas.Std.bind before next = Aeneas.Std.bind after next :=
  congrArg (fun r => Aeneas.Std.bind r next) h

open Lean Meta Sym Sym.Simp in
/-- Evaluate the action before a monadic continuation. The returned equality
uses only congruence and `bind_ok`, so unused branches and continuations need
not be normalized to construct a fixed-data certificate. -/
cbv_simproc ↓ resultBind (@Aeneas.Std.bind _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let action := args[2]!
  let next := args[3]!
  let reduction ← Lean.Meta.Sym.Simp.simp action
  let reduced := reduction.getResultExpr action
  let congruence ← match reduction with
    | .rfl .. => Lean.Meta.mkEqRefl e
    | .step _ proof .. => mkAppM ``bind_left #[action, reduced, next, proof]
  if reduced.isAppOfArity ``Aeneas.Std.Result.ok 2 then
    let value := reduced.appArg!
    let eq ← mkAppM ``Aeneas.Std.bind_ok #[value, next]
    return .step (mkApp next value) (← Lean.Meta.mkEqTrans congruence eq)
  else
    let rewritten := e.setArg 2 reduced
    return .step rewritten congruence (done := true)

end Kernel.Proof.Native.FixedEval
