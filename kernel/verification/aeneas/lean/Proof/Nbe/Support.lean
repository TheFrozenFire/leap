import Proof.Nbe.Judgments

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

/-- An evaluation judgment is invariant under agreement of its environment on the term's support. -/
def EForm.AgreeClosed (W : World) (Δ : Ctx) : EForm → Prop
  | .eval σ e v => ∀ σ', Agree W e σ σ' → Evals W Δ (.eval σ' e v)
  | f => Evals W Δ f

theorem Evals.agreeClosed {W Δ f} (h : Evals W Δ f) : f.AgreeClosed W Δ := by
  induction h with
  | bound hn hv =>
    intro σ' hA
    exact .bound hn ((hA.2 _ (.bound hn)).symm.trans hv)
  | free hn hl => intro σ' _; exact .free hn hl
  | sort hn hl =>
    intro σ' hA
    rw [Lvl.under_congr hA.1]
    exact .sort hn hl
  | @const σ e n us ls hn ha =>
    intro σ' hA
    rw [show ls.map (·.under σ) = ls.map (·.under σ') from
      List.map_congr_left fun u _ => Lvl.under_congr hA.1 u]
    exact .const hn ha
  | nat hn hk => intro σ' _; exact .nat hn hk
  | str hn => intro σ' _; exact .str hn
  | lam hn ha => intro σ' hA; exact .lam hn (hA.symm.trans ha)
  | pi hn ha => intro σ' hA; exact .pi hn (hA.symm.trans ha)
  | app hn _ _ _ ihf iha ihr =>
    intro σ' hA
    exact .app hn (ihf σ' (hA.sub fun _ h => .appF hn h))
      (iha σ' (hA.sub fun _ h => .appA hn h)) ihr
  | letE hn _ _ ihv ihb =>
    intro σ' hA
    exact .letE hn (ihv σ' (hA.sub fun _ h => .letV hn h))
      (ihb _ (hA.under (fun _ h => .letB hn h) _))
  | proj hn _ _ ihs ihp =>
    intro σ' hA
    exact .proj hn (ihs σ' (hA.sub fun _ h => .proj hn h)) ihp
  | beta _ ih => exact .beta (ih _ (Agree.refl _ _ _))
  | succLit hn => exact .succLit hn
  | neutralApp hs => exact .neutralApp hs
  | ctorProj hd hc hp hr => exact .ctorProj hd hc hp hr
  | neutralProj hs => exact .neutralProj hs

/-- `infer_support` for evaluation: a successful evaluation transports to every
environment agreeing on the term's support, so evaluation under a pruned key
environment specifies evaluation under the full one. -/
theorem EvalD.agree {W Δ σ σ' e v} (h : EvalD W Δ σ e v) (hA : Agree W e σ σ') :
    EvalD W Δ σ' e v :=
  h.agreeClosed σ' hA

end Kernel.Proof.Nbe
