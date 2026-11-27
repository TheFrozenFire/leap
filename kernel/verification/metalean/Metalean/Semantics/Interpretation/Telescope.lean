/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Interpretation

@[expose] public section

namespace Metalean.CoherentShape

open CategoryTheory IndSig

variable {ζ : Sigs} {E : Env ζ} {ℓ b m : Nat} {P : Level ℓ → Prop}

theorem rawInterpret_ctxLam (D : CodeAssignment E ℓ) {Γ : CtxCat E ℓ}
    (Δ : Ctx ζ ℓ Γ.as.len m) (hΔ : TeleWF E P Γ.as.ctx Δ) (hb : Δ.headRank < b)
    (body : Expr ζ ℓ m) :
    rawInterpret D Γ (Ctx.lam body Δ) =
      RawFamily.ctxLam D (fun Γ e _ => rawInterpret D Γ e) Γ Δ hΔ hb
        (rawInterpret D (CtxCat.extendTele Γ Δ hΔ) body) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    exact (ih hΔ.init (lt_of_le_of_lt (le_max_left _ _) hb) (.lam t body)).trans
      (congrArg (RawFamily.ctxLam D _ Γ Δ hΔ.init _) (rawInterpret_lam D hΔ.last.choose_spec.2))

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}

theorem recursor_unfold (D : CodeAssignment E ℓ) (hd : RecDecl E η ls l)
    (s : ι.SortIdx) :
    recursor D hd s =
      RawFamily.ctxLam D (fun Γ e _ => rawInterpret D Γ e) (CtxCat.nil E ℓ) _
        (hd.block.allRecrTele s) (recrTele_headRank_lt η ls s)
        (recursorBody D (fun Γ e _ => rawInterpret D Γ e) hd (recursor D hd) s) :=
  congrFun (recursorWith_unfold D _ hd).symm s

theorem recursorHyp_eq (D : CodeAssignment E ℓ) (hd : RecDecl E η ls l) (hrel : l.rel = true)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) :
    recursorHyp D (fun Γ e _ => rawInterpret D Γ e) hd (recursor D hd) s c f =
      RawFamily.ctxLam D (fun Γ e _ => rawInterpret D Γ e) (CtxCat.recr hd s) _
        ((RecTyping.generic hd s).block.allFieldTele s c (CtxCat.recr hd s).as.wf
          (RecTyping.generic hd s).param)
        (allFieldTele_headRank_lt (CtxCat.recr hd s) (fun p => .var (RecrBinder.param p).resolve)
          (fun _ => Expr.headRank_var_le _) s c)
        (rawInterpret D (CtxCat.allCtorFields (RecTyping.generic hd s).toIndData s c)
          (genericIH (RecTyping.generic hd s).toIndData l
            (fun t => .var (RecrBinder.motive t).resolve)
            (fun t c₁ => .var (RecrBinder.case t c₁).resolve) s c f)) := by
  rw [genericIH_eq_lam, rawInterpret_ctxLam D _ (allFieldTelescope_wf _ s c f)
      (allFieldTelescope_headRank_lt _ (fun _ => Expr.headRank_var_le _) s c f),
    rawInterpret_recr D ((RecTyping.generic hd s).toRecData.allIhTyping s c f) hrel]
  rfl

end Metalean.CoherentShape
