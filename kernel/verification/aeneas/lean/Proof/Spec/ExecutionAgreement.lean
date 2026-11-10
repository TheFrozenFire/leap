import Proof.Spec.ExecutionSupport
import Proof.Nbe.Support

open Aeneas Aeneas.Std ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {R : Reading V} {allowed : Name → Prop}

/-- The checking frame is supported at every scoped judgment. -/
theorem ScopedDerives.frameSupport {W Δ J} (derivation : ScopedDerives W R allowed Δ J) :
    Supported R allowed (.frame Δ) := by
  cases derivation <;> assumption

/-- The complete judgment is supported at every scoped rule. -/
theorem ScopedDerives.formSupport {W Δ J} (derivation : ScopedDerives W R allowed Δ J) :
    Supported R allowed (.form J) := by
  cases derivation <;> assumption

/-- Each input and output of a scoped evaluation retains its structural support. -/
theorem supported_eval_parts {σ e value}
    (support : Supported R allowed (.form (.eval σ e value))) :
    Supported R allowed (.capture σ) ∧ Supported R allowed (.term e) ∧
      Supported R allowed (.value value) :=
  ⟨support.child (by simp [subjectChildren, formSubjects]),
    support.child (by simp [subjectChildren, formSubjects]),
    support.child (by simp [subjectChildren, formSubjects])⟩

/-- Agreement replay changes only the input environment. All recursive
judgments stay scoped when the replacement environment's full capture is
supported, including every unmentioned cell. -/
private theorem scoped_agree_closed {W Δ J} (derivation : ScopedDerives W R allowed Δ J) :
    match J with
    | .eval σ e value => ∀ τ, Agree W e σ τ → Supported R allowed (.capture τ) →
        ScopedDerives W R allowed Δ (.eval τ e value)
    | _ => True := by
  induction derivation <;> try exact True.intro
  case bound node cell frame support =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .bound node ((agreement.2 _ (.bound node)).symm.trans cell) frame
      (supported_eval captures sourceSupport result)
  case free node entry frame support =>
    intro τ _ captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .free node entry frame (supported_eval captures sourceSupport result)
  case sort node level equal frame support =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .sort node level (by rw [equal, Lvl.under_congr agreement.1]) frame
      (supported_eval captures sourceSupport result)
  case const node args fits equal frame support =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    refine .const node args fits ?_ frame (supported_eval captures sourceSupport result)
    rw [equal, List.map_congr_left fun u _ => Lvl.under_congr agreement.1 u]
  case nat node literal frame support =>
    intro τ _ captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .nat node literal frame (supported_eval captures sourceSupport result)
  case str node frame support =>
    intro τ _ captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .str node frame (supported_eval captures sourceSupport result)
  case lam node oldAgreement frame support =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .lam node (agreement.symm.trans oldAgreement) frame
      (supported_eval captures sourceSupport result)
  case pi node oldAgreement frame support =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .pi node (agreement.symm.trans oldAgreement) frame
      (supported_eval captures sourceSupport result)
  case app node fn arg applyFn frame support ihFn ihArg _ =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .app node (ihFn τ (agreement.sub fun _ use => .appF node use) captures)
      (ihArg τ (agreement.sub fun _ use => .appA node use) captures) applyFn frame
      (supported_eval captures sourceSupport result)
  case letE node value body frame support ihValue ihBody =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    have valueSupport := (supported_eval_parts value.formSupport).2.2
    exact .letE node (ihValue τ (agreement.sub fun _ use => .letV node use) captures)
      (ihBody _ (agreement.under (fun _ use => .letB node use) _)
        (captures.capture_push valueSupport)) frame (supported_eval captures sourceSupport result)
  case proj node record project frame support ihStructure _ =>
    intro τ agreement captures
    obtain ⟨_, sourceSupport, result⟩ := supported_eval_parts support
    exact .proj node (ihStructure τ (agreement.sub fun _ use => .proj node use) captures)
      project frame (supported_eval captures sourceSupport result)

/-- A dependency-scoped evaluation memo can replay at a supported source
capture agreeing with its normalized key. -/
theorem ScopedDerives.eval_agree {W Δ σ τ e value}
    (derivation : ScopedDerives W R allowed Δ (.eval σ e value))
    (agreement : Agree W e σ τ) (capture : Supported R allowed (.capture τ)) :
    ScopedDerives W R allowed Δ (.eval τ e value) :=
  scoped_agree_closed derivation τ agreement capture

end Kernel.Proof.ModelConstruction
