/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Soundness.Structure.Evaluation
public import Metalean.Semantics.Soundness.Structure.Reconstruction
import Metalean.Typing.InstLevel
import Metalean.Semantics.Soundness.Rules.Core

@[expose] public section

namespace Metalean.CoherentShape

open CategoryTheory Presheaf CodeAssignment

variable {ζ₀ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₂ : Env ζ₂} {ℓ : Nat}
  {ι : IndSig} {I₀ : Inductive ζ₀ ι} {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
  {η : Head ζ₂ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {Γ : CtxCat E₂ ℓ} {ps : Fin ι.nparams → Expr ζ₂ ℓ Γ.as.len} {maj : Expr ζ₂ ℓ Γ.as.len}

private abbrev stepIndEta (I₀ : Inductive ζ₀ ι) :
    E₀.as ⟶ (E₀.snoc (.inductive I₀)).as :=
  Env.Prefix.step Env.Prefix.refl

private theorem block_eq_map_eta {η : Head ζ₂ (.inductive ι)}
    (hη : η = Head.here.map pre₀.sigs) :
    (E₂.get η).block = I₀.map (stepIndEta I₀ ≫ pre₀).sigs := by
  subst hη
  rw [Env.get_block_eq_map pre₀]
  rfl

theorem structure_projection_properties
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs)
    (hs : (E₂.get η).block.IsStructure s c) (hB : InductiveWF E₂ η)
    (f : Fin (ι.ctors s c).nfields) (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pmaj : RawTyped Γ maj (.ind η s ls ps hs.indices)) :
    StructureProjection hs ls f Γ ps maj := by
  have hblock := block_eq_map_eta hη
  induction f using Fin.strong_induction_on generalizing Γ with
  | h f ih =>
    have hprev : StructureProjection.Prev hs ls f := by
      intro g _ _ _ hR' pps' pmaj'
      exact ih (g.castLE f.isLt.le) g.isLt hR' pps' pmaj'
    have hps (p : Fin ι.nparams) := (pps p).typed
    have hbody := structure_projection_body_properties hsoundF.pred hI₀ hblock hs hB hR pps pmaj f hprev
    have hresult := (hs.projection_spec hB Γ.as.wf hps pmaj.typed f).result
    have hp : RawInterpretationProperties Γ (hs.projTerm η ls ps f maj) ∧
        HasFixedness Γ (hs.projTerm η ls ps f maj)
          (Inductive.motiveResult (hs.projectionMotives η ls ps f maj (.inl s)) hs.indices maj) := by
      rw [hs.projTerm_eq_recr]
      cases hrel : Level.rel (((E₂.get η).block.ctors s c).ordinary f).level{ls} with
      | false =>
        exact ⟨⟨HasIdeality.recr_prop hrel, HasSubstitution.recr_prop hrel⟩,
          HasFixedness.recr_prop hrel⟩
      | true =>
        have hargs := structure_projection_recrArgs hsoundF hE₀ hI₀ hη hs hB hR pps pmaj f hrel hprev
        have hrec := RecTyping.structure_projection hs hB hps pmaj.typed f
        exact ⟨⟨hsoundF.recr_ideal hE₀ hI₀ hη hrec fun v => (hargs v).1.ideal,
            HasSubstitution.recr hrec fun v => (hargs v).1.subst⟩,
          hsoundF.recr_fixed hE₀ hI₀ hη hrec (fun v => (hargs v).1) fun v => (hargs v).2⟩
    have pt := structure_projection_type_properties hsoundF.pred hI₀ hblock hs hB pps f
      fun g => (hprev g hR pps pmaj).toRawTyped
    exact ⟨⟨hs.projTerm_hasType hB f Γ.as.wf hps pmaj.typed, pt.term, hp.1,
      HasFixedness.convert hp.2 (.ofDefEq hresult)
        (HasEquality.structure_projection_motive_beta hs hps pmaj f hbody.term.ideal hbody.term.subst)⟩,
      fun σ ρ hρ => rawInterpret_structure_projection_of_previous hsoundF hE₀ hI₀ hη hs hB hR pps
        pmaj f hprev σ ρ hρ⟩

theorem RawJudgment.etaStruct
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs)
    (hs : (E₂.get η).block.IsStructure s c) (hB : InductiveWF E₂ η)
    (hR : RawTeleProperties E₂ .nil Γ.as.ctx)
    (pps : ∀ p, RawTyped Γ (ps p) ((E₂.get η).block.paramType ls ps p))
    (pmaj : RawTyped Γ maj (.ind η s ls ps hs.indices))
    (prebuild : RawTyped Γ (hs.rebuildTerm η ls ps maj)
      (.ind η s ls ps hs.indices)) :
    RawJudgment Γ (hs.rebuildTerm η ls ps maj) maj (.ind η s ls ps hs.indices) :=
  have hblock := block_eq_map_eta hη
  have pfn (d : Fin (ι.nctors s)) := RawSound.ctorTypeFnProperties η hsoundF.pred hI₀ hblock s d ls
  ⟨.etaStruct hs (fun p => (pps p).typed) pmaj.typed prebuild.typed,
    prebuild.type, prebuild.term, pmaj.term,
    HasEquality.structure_eta_of_projections hs hB pfn pps pmaj fun f =>
      (structure_projection_properties hsoundF hE₀ hI₀ hη hs hB f hR pps pmaj).value,
    prebuild.fixed⟩

end Metalean.CoherentShape
