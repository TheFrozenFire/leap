import Proof.Nbe.Judgments
import Proof.Nbe.Rebuild

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! ## Agreement on a term's support -/

theorem Agree.refl (W : World) (e : Std.U32) (σ : CEnv) : Agree W e σ σ :=
  ⟨rfl, fun _ _ => rfl⟩

theorem Agree.symm {W e σ σ'} (h : Agree W e σ σ') : Agree W e σ' σ :=
  ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩

theorem Agree.trans {W e σ σ' σ''} (h : Agree W e σ σ') (h' : Agree W e σ' σ'') :
    Agree W e σ σ'' :=
  ⟨h.1.trans h'.1, fun i hi => (h.2 i hi).trans (h'.2 i hi)⟩

/-- Agreement on a term restricts to a direct subterm with the same binders. -/
theorem Agree.sub {W e c σ σ'} (h : Agree W e σ σ')
    (hm : ∀ i, Mentions W c i → Mentions W e i) : Agree W c σ σ' :=
  ⟨h.1, fun i hi => h.2 i (hm i hi)⟩

/-- Agreement on a term restricts to a subterm under one more binder. -/
theorem Agree.under {W e c σ σ'} (h : Agree W e σ σ')
    (hm : ∀ i, Mentions W c (i + 1) → Mentions W e i) (x : CVal) :
    Agree W c (σ.push x) (σ'.push x) := by
  refine ⟨h.1, fun i hi => ?_⟩
  cases i with
  | zero => rfl
  | succ i => exact h.2 i (hm i hi)

theorem Lvl.under_congr {σ σ' : CEnv} (h : σ.subst = σ'.subst) (u : Lvl) :
    u.under σ = u.under σ' := by
  unfold Lvl.under; rw [h]

/-- An evaluation judgment is invariant under agreement of its environment on
the term's support; every other judgment holds as it is. -/
def Form.AgreeClosed (W : World) (Δ : Ctx) : Form → Prop
  | .eval σ e v => ∀ σ', Agree W e σ σ' → Derives W Δ (.eval σ' e v)
  | f => Derives W Δ f

theorem Form.AgreeClosed.derives {W Δ f} (h : Form.AgreeClosed W Δ f) : Derives W Δ f := by
  cases f <;> first | exact h | exact h _ (Agree.refl _ _ _)

open Lean Elab Tactic Meta in
/-- Add the derivation each `Form.AgreeClosed` hypothesis carries. -/
elab "agree_ihs" : tactic => withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).getAppFn.isConstOf ``Form.AgreeClosed then
      evalTactic (← `(tactic| have := Form.AgreeClosed.derives $(mkIdent d.userName)))

theorem Derives.agreeClosed {W Δ f} (h : Derives W Δ f) : f.AgreeClosed W Δ := by
  induction h
  case bound hn hv =>
    intro σ' hA
    exact .bound hn ((hA.2 _ (.bound hn)).symm.trans hv)
  case free hn hl => intro σ' _; exact .free hn hl
  case sort hn hl hv =>
    intro σ' hA
    exact .sort hn hl (by rw [hv, Lvl.under_congr hA.1])
  case const hn ha hc hv =>
    intro σ' hA
    refine .const hn ha hc ?_
    rw [hv, List.map_congr_left fun u _ => Lvl.under_congr hA.1 u]
  case nat hn hk => intro σ' _; exact .nat hn hk
  case str hn => intro σ' _; exact .str hn
  case lam hn ha => intro σ' hA; exact .lam hn (hA.symm.trans ha)
  case pi hn ha => intro σ' hA; exact .pi hn (hA.symm.trans ha)
  case app hn _ _ hr ihf iha _ =>
    intro σ' hA
    exact .app hn (ihf σ' (hA.sub fun _ h => .appF hn h))
      (iha σ' (hA.sub fun _ h => .appA hn h)) hr
  case letE hn _ _ ihv ihb =>
    intro σ' hA
    exact .letE hn (ihv σ' (hA.sub fun _ h => .letV hn h))
      (ihb _ (hA.under (fun _ h => .letB hn h) _))
  case proj hn _ hp ihs _ =>
    intro σ' hA
    exact .proj hn (ihs σ' (hA.sub fun _ h => .proj hn h)) hp
  all_goals
    agree_ihs
    apply_case_rule Derives <;> assumption

/-- `infer_support` for evaluation: a successful evaluation transports to every
environment agreeing on the term's support, so evaluation under a pruned key
environment specifies evaluation under the full one. -/
theorem EvalD.agree {W Δ σ σ' e v} (h : EvalD W Δ σ e v) (hA : Agree W e σ σ') :
    EvalD W Δ σ' e v :=
  h.agreeClosed σ' hA

end Kernel.Proof.Nbe
