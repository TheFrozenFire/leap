import Proof.Native.ConLeche
import Proof.Native.DispatchReading
import Proof.Reader.NameRendering

open Aeneas Aeneas.Std Result
namespace Kernel.Proof.Native
open Nbe

/-- Every occupied native dispatch handle reads as the dispatched operation's
structural name. The reader's exact display-rendering invariant establishes
this equation; successful dispatch and matcher steps supply the occupied slot.
No behavior is prescribed for absent handles of an abstract evaluator world. -/
def NativeDispatchNames {V : Type v} (W : World) (R : Reading V) : Prop :=
  ∀ n op text, (Spec.arenaData R.env.names)[n.val]? = some text →
    W.natOp n = some op → Spec.CNameReads R.env n (operationName op)

/-- The structural Lean name selected by the native operation's display. -/
def operationLeanName (op : nbe.NatOp) : Lean.Name :=
  .str (.str .anonymous "Nat") (operationSuffix op)

/-- Every native dispatch display is the exact escape-free structural rendering. -/
theorem operationDisplay_render (op : nbe.NatOp) :
    (operationDisplay op).toList = Reader.renderName (operationLeanName op) := by
  cases op <;> decide +kernel

/-- Native operation displays contain no quotation delimiters. -/
theorem operationDisplay_escapeFree (op : nbe.NatOp) :
    '«' ∉ (operationDisplay op).toList := by
  cases op <;> decide +kernel

/-- The Rust operation names and con-leche operation names have identical components. -/
theorem operationLeanName_read (op : nbe.NatOp) :
    operationName op = ConLeche.Name.ofLeanName (operationLeanName op) := by
  cases op <;> rfl

/-- A dispatched occupied display slot reads as exactly the operation's
structural name. The successful arena lookup is part of the actual dispatch
step; no condition is placed on an abstract world's absent handles. -/
theorem dispatch_name_of_rendering {V : Type v} {W : World} {R : Reading V}
    (rendered : Reader.NamesRendered R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    {n op text} (slot : (Spec.arenaData R.env.names)[n.val]? = some text)
    (operation : W.natOp n = some op) : Spec.CNameReads R.env n (operationName op) := by
  obtain ⟨nm, display, reading, shown, equation⟩ := rendered n text slot
  have run := hd n text slot
  rw [operation] at run
  have exactDisplay := nat_op_display run
  have expected := operationDisplay_reads op
  rw [← exactDisplay] at expected
  have same := Spec.StrReads.functional shown expected
  rw [same] at equation
  have namesEqual := Reader.renderName_injective_escapeFree
    (show '«' ∉ Reader.renderName (operationLeanName op) by
      rw [← operationDisplay_render]; exact operationDisplay_escapeFree op)
    ((operationDisplay_render op).symm.trans equation)
  subst nm
  exact ⟨operationLeanName op, reading, operationLeanName_read op⟩

/-- Exact display rendering proves the structural native-dispatch property
from the engine's concrete dispatch equation on occupied slots. -/
theorem nativeDispatchNames_of_rendering {V : Type v} {W : World} {R : Reading V}
    (rendered : Reader.NamesRendered R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n)) : NativeDispatchNames W R := by
  intro n op text slot operation
  exact dispatch_name_of_rendering rendered hd slot operation

end Kernel.Proof.Native
