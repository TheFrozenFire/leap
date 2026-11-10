import Proof.Reader.DeclarationCapture
import Proof.Inductive.HistoryBridge

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Reader
open Spec

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Flagged declarations leave the typing queue and term storage untouched. Their signatures and optional bodies pass the structural validator, with self-reference scoped to definition bodies. -/
theorem declaration_uninterpreted {before after : parse.Input} {decl : env.Decl}
    {value : Option U32} {theoremFlag : Bool}
    (flagged : decl.unsafe_ = true ∨ decl.partial = true)
    (called : parse.Input.declaration before decl value theoremFlag = ok (.Ok (), after)) :
    after.jobs = before.jobs ∧ after.t = before.t ∧
      parse.Input.check_uninterpreted_expr before decl.ty (alloc.vec.Vec.deref decl.params) none = ok (.Ok ()) ∧
      ∀ id, value = some id → parse.Input.check_uninterpreted_expr before id
        (alloc.vec.Vec.deref decl.params)
        (match decl.kind with | .Definition .. => some decl.name | _ => none) = ok (.Ok ()) := by
  cases unsafeEq : decl.unsafe_ <;> cases partialEq : decl.partial
  all_goals simp only [unsafeEq, partialEq, Bool.false_eq_true, Bool.true_eq_true, false_or, or_false] at flagged
  all_goals cases value <;> cases kindEq : decl.kind <;> unfold parse.Input.declaration at called
  all_goals simp only [unsafeEq, partialEq, kindEq, Bool.false_eq_true, Bool.true_eq_true,
    ↓reduceIte] at called ⊢
  all_goals repeat' dependency_step called
  all_goals cases Result.ok_injective called
  all_goals refine ⟨rfl, rfl, by assumption, ?_⟩
  all_goals intro handle body
  all_goals first
  | cases body
  | (cases Option.some.inj body; assumption)

/-- The actual flagged declaration path supplies the structural installation certificate from its source and prefix readings. It creates no typing obligation. -/
def uninterpretedInstalled_of_call {history entry source before after decl value theoremFlag}
    (reading : PlainInputReads before decl value theoremFlag source)
    (flagged : source.Flagged)
    (beforeRead : HistorySnapshot history before.t before.env)
    (afterRead : HistorySnapshot (history ++ [entry]) after.t after.env)
    (called : parse.Input.declaration before decl value theoremFlag = ok (.Ok (), after)) :
    UninterpretedInstalled history entry source := by
  have rawFlag : decl.unsafe_ = true ∨ decl.partial = true := by
    rcases flagged with unsafeFlag | partialFlag
    · exact .inl (reading.2.2.2.2.2.2.1.trans unsafeFlag)
    · exact .inr (reading.2.2.2.2.2.2.2.trans partialFlag)
  obtain ⟨queue, _, signature, body⟩ := declaration_uninterpreted rawFlag called
  exact ⟨before, after, decl, value, theoremFlag, reading, flagged, signature, body,
    called, queue, beforeRead, afterRead⟩

end
end Kernel.Proof.Reader
