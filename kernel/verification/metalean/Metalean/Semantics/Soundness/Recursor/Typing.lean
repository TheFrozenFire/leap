/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Semantics.Interpretation.Telescope
public import Metalean.Semantics.Soundness.Recursor.Case
public import Metalean.Semantics.Soundness.Recursor.Recovery
public import Metalean.Semantics.Soundness.Telescope.Beta
import Metalean.Semantics.Domain.Decoder.FixedPoint
import Metalean.Semantics.Soundness.Rules.Core
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

open CoherentShape CodeAssignment CategoryTheory Presheaf IndSig

variable {ζ₀ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₂ : Env ζ₂} {ℓ : Nat}
  {ι : IndSig} {I₀ : Inductive ζ₀ ι} {pre₀ : (E₀.snoc (.inductive I₀)).as ⟶ E₂.as}
  {η : Head ζ₂ (.inductive ι)}
  {s : ι.SortIdx} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {Γ : CtxCat E₂ ℓ}
  {ps ps₁ ps₂ : Fin ι.nparams → Expr ζ₂ ℓ Γ.as.len} {ms ms₁ ms₂ : ι.SortIdx → Expr ζ₂ ℓ Γ.as.len}
  {mins mins₁ mins₂ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ₂ ℓ Γ.as.len}
  {is is₁ is₂ : Fin (ι.allNindices s) → Expr ζ₂ ℓ Γ.as.len} {maj maj₁ maj₂ : Expr ζ₂ ℓ Γ.as.len}

private abbrev stepIndRec (I₀ : Inductive ζ₀ ι) :
    E₀.as ⟶ (E₀.snoc (.inductive I₀)).as :=
  Env.Prefix.step Env.Prefix.refl

private theorem block_eq_map_rec {η : Head ζ₂ (.inductive ι)}
    (hη : η = Head.here.map pre₀.sigs) :
    (E₂.get η).block = I₀.map (stepIndRec I₀ ≫ pre₀).sigs := by
  subst hη
  rw [Env.get_block_eq_map pre₀]
  rfl

theorem RawSoundR.recrTeleProperties
    (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
    (hη : η = Head.here.map pre₀.sigs) (hd : RecDecl E₂ η ls l) (s : ι.SortIdx) :
    RawTeleProperties E₂ .nil (E₂.allRecrTele η s ls l) := by
  have hblock := block_eq_map_rec hη
  have hI := hd.block
  -- Segment 1: parameters
  let P₁ : CtxCat E₂ ℓ := ⟨(E₂.get η).block.params{ls}, hI.paramClosedWF ls⟩
  have pP₁ : RawTeleProperties E₂ .nil P₁.as.ctx :=
    RawSound.paramTeleProperties hsoundF.pred hI₀ hblock ls
  have heq₁ (p : Fin ι.nparams) :
      Ctx.get p P₁.as.ctx = (E₂.get η).block.paramType ls Expr.var p := by
    change Ctx.get p (E₂.get η).block.params{ls} = _
    rw [← Ctx.get_instL, ← Inductive.paramType_eq_get_subst]
    exact (Expr.subst_id _).symm
  have pps₁ (p : Fin ι.nparams) :
      RawTyped P₁ (.var p) ((E₂.get η).block.paramType ls Expr.var p) :=
    heq₁ p ▸ (RawJudgment.var pP₁ p).toRawTyped
  -- Segment 2: primary motives
  have hM₁ : TeleWF E₂ (fun _ => True) P₁.as.ctx (E₂.primaryMotiveBinders η ls l) := by
    apply TeleWF.ofTypes
    intro s₀
    obtain ⟨v, ht⟩ := Ctx.pi_isType
      ((hI.allMotiveTele (.inl s₀) P₁.as.wf fun p => (pps₁ p).typed).appendCtxWF P₁.as.wf)
      (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have pM₁ : RawTeleProperties E₂ P₁.as.ctx (E₂.primaryMotiveBinders η ls l) :=
    RawTeleProperties.ofTypes (Γ₁ := P₁) hM₁ fun s₀ =>
      RawInterpretationProperties.pi (Src := P₁)
        (E₂.allMotiveTele η ls Expr.var (.inl s₀))
        (hI.allMotiveTele (.inl s₀) P₁.as.wf fun p => (pps₁ p).typed)
        (hsoundF.allMotiveTeleProperties hE₀ hI₀ hη hI pps₁ (.inl s₀))
        (.sort l) .sortDF (RawInterpretationProperties.sort _ l)
  let P₂ := CtxCat.extendTele P₁ _ hM₁
  have pP₂ : RawTeleProperties E₂ .nil P₂.as.ctx :=
    pP₁.append ((Tele.nil_append P₁.as.ctx).symm ▸ pM₁)
  let ps₂ : Fin ι.nparams → Expr ζ₂ ℓ (ι.nparams + ι.nsorts) := fun p => .var (p.castAdd ι.nsorts)
  have pps₂ (p : Fin ι.nparams) : RawTyped P₂ (ps₂ p) ((E₂.get η).block.paramType ls ps₂ p) := by
    have q := (SemanticHom.teleProjection hM₁).typed (pps₁ p)
    simp only [Inductive.paramType_subst] at q
    exact q
  -- Segment 3: auxiliary motives
  have hM₂ : TeleWF E₂ (fun _ => True) P₂.as.ctx (E₂.auxMotiveBinders η ls l) := by
    apply TeleWF.ofTypes
    intro a
    obtain ⟨v, ht⟩ := Ctx.pi_isType
      ((hI.allMotiveTele (.inr a) P₂.as.wf fun p => (pps₂ p).typed).appendCtxWF P₂.as.wf)
      (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have pM₂ : RawTeleProperties E₂ P₂.as.ctx (E₂.auxMotiveBinders η ls l) :=
    RawTeleProperties.ofTypes (Γ₁ := P₂) hM₂ fun a =>
      RawInterpretationProperties.pi (Src := P₂)
        (E₂.allMotiveTele η ls ps₂ (.inr a))
        (hI.allMotiveTele (.inr a) P₂.as.wf fun p => (pps₂ p).typed)
        (hsoundF.allMotiveTeleProperties hE₀ hI₀ hη hI pps₂ (.inr a))
        (.sort l) .sortDF (RawInterpretationProperties.sort _ l)
  let P₃ := CtxCat.extendTele P₂ _ hM₂
  have pP₃ : RawTeleProperties E₂ .nil P₃.as.ctx :=
    pP₂.append ((Tele.nil_append P₂.as.ctx).symm ▸ pM₂)
  let ps₃ : Fin ι.nparams → Expr ζ₂ ℓ ι.motivesEnd :=
    fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested)
  let ms₃ : ι.SortIdx → Expr ζ₂ ℓ ι.motivesEnd := fun
    | .inl t => .var ((t.natAdd ι.nparams).castAdd ι.nnested)
    | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts))
  have pps₃ (p : Fin ι.nparams) : RawTyped P₃ (ps₃ p) ((E₂.get η).block.paramType ls ps₃ p) := by
    have q := (SemanticHom.teleProjection hM₂).typed (pps₂ p)
    simp only [Inductive.paramType_subst] at q
    exact q
  have pms₃ (t : ι.SortIdx) :
      RawTyped P₃ (ms₃ t) (E₂.allMotiveType η ls ps₃ l t) := by
    cases t with
    | inl s₀ =>
      have hv := (RawJudgment.var pP₂ (Fin.natAdd ι.nparams s₀)).toRawTyped
      have heq : Ctx.get (Fin.natAdd ι.nparams s₀) P₂.as.ctx =
          E₂.allMotiveType η ls ps₂ l (.inl s₀) := by
        change Ctx.get (Fin.natAdd ι.nparams s₀) (P₁.as.ctx ++ E₂.primaryMotiveBinders η ls l) = _
        simp [Env.primaryMotiveBinders]
        rfl
      rw [heq] at hv
      have q := (SemanticHom.teleProjection hM₂).typed hv
      simp only [Env.allMotiveType_subst] at q
      exact q
    | inr a =>
      have hv := (RawJudgment.var pP₃ (Fin.natAdd (ι.nparams + ι.nsorts) a)).toRawTyped
      have heq : Ctx.get (Fin.natAdd (ι.nparams + ι.nsorts) a) P₃.as.ctx =
          E₂.allMotiveType η ls ps₃ l (.inr a) := by
        change Ctx.get (Fin.natAdd (ι.nparams + ι.nsorts) a)
          (P₂.as.ctx ++ E₂.auxMotiveBinders η ls l) = _
        simp [Env.auxMotiveBinders]
        rfl
      rwa [heq] at hv
  -- Segment 4: primary minor premises
  have hI₃ : IndData P₃ η ls ps₃ := ⟨hI, fun p => (pps₃ p).typed⟩
  have hC₁ : TeleWF E₂ (fun _ => True) P₃.as.ctx (E₂.primaryCaseBinders η ls) := by
    apply TeleWF.ofTypes
    intro tag
    obtain ⟨⟨s₀, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.nctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    rw [Fin.decodeSigma_encodeSigma]
    obtain ⟨v, ht⟩ := (hI.allCaseFnType_congr (.inl s₀) c P₃.as.wf
      (fun p => (pps₃ p).typed) (fun t => (pms₃ t).typed)).left
    exact ⟨v, trivial, ht⟩
  have pC₁ : RawTeleProperties E₂ P₃.as.ctx (E₂.primaryCaseBinders η ls) := by
    refine RawTeleProperties.ofTypes (Γ₁ := P₃) hC₁ ?_
    intro tag
    obtain ⟨⟨s₀, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.nctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    rw [Fin.decodeSigma_encodeSigma]
    have hΔ := hI.allCaseTele (.inl s₀) c P₃.as.wf hI₃.param fun t => (pms₃ t).typed
    obtain ⟨_, _, hsort⟩ := Ctx.pi_isType_inv (E₂.allCaseTele η ls ps₃ ms₃ (.inl s₀) c) P₃.as.wf
      (hI.allCaseFnType_congr (.inl s₀) c P₃.as.wf hI₃.param fun t => (pms₃ t).typed).left.choose_spec
    exact .pi _ hΔ (hsoundF.allCaseTeleProperties hE₀ hI₀ hη (.inl s₀) c hI₃ pP₃ pps₃ pms₃)
      _ hsort (hsoundF.allCaseTypeProperties hE₀ hI₀ hη hI₃ pP₃ pps₃ pms₃ (.inl s₀) c _)
  let P₄ := CtxCat.extendTele P₃ _ hC₁
  have pP₄ : RawTeleProperties E₂ .nil P₄.as.ctx :=
    pP₃.append ((Tele.nil_append P₃.as.ctx).symm ▸ pC₁)
  let ps₄ : Fin ι.nparams → Expr ζ₂ ℓ (ι.motivesEnd + Fin.sum ι.nctors) :=
    fun p => .var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
  let ms₄ : ι.SortIdx → Expr ζ₂ ℓ (ι.motivesEnd + Fin.sum ι.nctors) := fun
    | .inl t => .var (((t.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
    | .inr a => .var ((a.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors))
  have pps₄ (p : Fin ι.nparams) : RawTyped P₄ (ps₄ p) ((E₂.get η).block.paramType ls ps₄ p) := by
    have q := (SemanticHom.teleProjection hC₁).typed (pps₃ p)
    simp only [Inductive.paramType_subst] at q
    exact q
  have pms₄ (t : ι.SortIdx) :
      RawTyped P₄ (ms₄ t) (E₂.allMotiveType η ls ps₄ l t) := by
    have q := (SemanticHom.teleProjection hC₁).typed (pms₃ t)
    simp only [Env.allMotiveType_subst] at q
    cases t <;> exact q
  -- Segment 5: auxiliary minor premises
  have hI₄ : IndData P₄ η ls ps₄ := ⟨hI, fun p => (pps₄ p).typed⟩
  have hC₂ : TeleWF E₂ (fun _ => True) P₄.as.ctx (E₂.auxCaseBinders η ls) := by
    apply TeleWF.ofTypes
    intro tag
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.auxNctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    rw [Fin.decodeSigma_encodeSigma]
    obtain ⟨v, ht⟩ := (hI.allCaseFnType_congr (.inr a) c P₄.as.wf
      (fun p => (pps₄ p).typed) (fun t => (pms₄ t).typed)).left
    exact ⟨v, trivial, ht⟩
  have pC₂ : RawTeleProperties E₂ P₄.as.ctx (E₂.auxCaseBinders η ls) := by
    refine RawTeleProperties.ofTypes (Γ₁ := P₄) hC₂ ?_
    intro tag
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.auxNctors point = tag :=
      ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    rw [Fin.decodeSigma_encodeSigma]
    have hΔ := hI.allCaseTele (.inr a) c P₄.as.wf hI₄.param fun t => (pms₄ t).typed
    obtain ⟨_, _, hsort⟩ := Ctx.pi_isType_inv (E₂.allCaseTele η ls ps₄ ms₄ (.inr a) c) P₄.as.wf
      (hI.allCaseFnType_congr (.inr a) c P₄.as.wf hI₄.param fun t => (pms₄ t).typed).left.choose_spec
    exact .pi _ hΔ (hsoundF.allCaseTeleProperties hE₀ hI₀ hη (.inr a) c hI₄ pP₄ pps₄ pms₄)
      _ hsort (hsoundF.allCaseTypeProperties hE₀ hI₀ hη hI₄ pP₄ pps₄ pms₄ (.inr a) c _)
  let P₅ := CtxCat.extendTele P₄ _ hC₂
  have pP₅ : RawTeleProperties E₂ .nil P₅.as.ctx :=
    pP₄.append ((Tele.nil_append P₄.as.ctx).symm ▸ pC₂)
  -- Segment 6: indices and major premise
  let ps₅ : Fin ι.nparams → Expr ζ₂ ℓ ι.casesEnd :=
    fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  have pps₅ (p : Fin ι.nparams) : RawTyped P₅ (ps₅ p) ((E₂.get η).block.paramType ls ps₅ p) := by
    have q := (SemanticHom.teleProjection hC₂).typed (pps₄ p)
    simp only [Inductive.paramType_subst] at q
    exact q
  exact pP₅.append (by
    simpa [Env.allRecrTele, Env.allMotiveTele] using
      hsoundF.allMotiveTeleProperties hE₀ hI₀ hη hI pps₅ s)

section Generic

variable (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
  (hη : η = Head.here.map pre₀.sigs) (hd : RecDecl E₂ η ls l) (s : ι.SortIdx)

include hsoundF hE₀ hI₀ hη

theorem RawSoundR.genericTyped (b : RecrBinder ι s) :
    RawTyped (CtxCat.recr hd s) (.var b.resolve)
      (E₂.recrBinderType η ls l (fun p => .var (RecrBinder.param p).resolve)
        (fun t => .var (RecrBinder.motive t).resolve) (fun i => .var (RecrBinder.index i).resolve) b) := by
  have ht := E₂.allRecrTele_get_subst η ls l
    (fun p => .var (RecrBinder.param p).resolve) (fun t => .var (RecrBinder.motive t).resolve)
    (fun t c => .var (RecrBinder.case t c).resolve) (fun i => .var (RecrBinder.index i).resolve)
    (.var RecrBinder.major.resolve) b
  rw [Inductive.recrSubst_vars, Expr.subst_id] at ht
  rw [← ht]
  simpa [CtxCat.recr, CtxCat.extendTele, CtxCat.nil] using
    (RawJudgment.var (Γ₁ := CtxCat.recr hd s)
      (RawTeleProperties.append .nil (hsoundF.recrTeleProperties hE₀ hI₀ hη hd s)) b.resolve).toRawTyped

theorem RawSoundR.recrBodyProperties :
    RawInterpretationProperties (CtxCat.recr hd s) (ι.recrBody s) :=
  have hg := RecTyping.generic hd s
  have pps := fun p => hsoundF.genericTyped hE₀ hI₀ hη hd s (.param p)
  have pms := fun t => hsoundF.genericTyped hE₀ hI₀ hη hd s (.motive t)
  have pis := fun i => hsoundF.genericTyped hE₀ hI₀ hη hd s (.index i)
  RawInterpretationProperties.motiveResult hd.block hg.param hg.index hg.major (hg.motive s)
    (hsoundF.allMotiveTeleProperties hE₀ hI₀ hη hd.block pps s)
    (pms s).term (pms s).fixed (fun i => (pis i).term) (fun i => (pis i).fixed)
    (hsoundF.genericTyped hE₀ hI₀ hη hd s .major).term

theorem RawSoundR.recursorPayload_isDirected (hrel : l.rel = true) {V : RecApprox E₂ ℓ ι}
    (hV : ∀ t {Ξ : CtxCat E₂ ℓ} (σ : Ξ ⟶ CtxCat.nil E₂ ℓ) (ρ : RawValuation Ξ),
      ((V t).app _ σ.op ρ).IsDirected)
    ⦃Ξ : CtxCat E₂ ℓ⦄ (σ : Ξ ⟶ CtxCat.recr hd s) (υ : RawValuation Ξ)
    (hυ : SourceAdmissible σ υ) :
    ((recursorPayload (piLimit E₂ ℓ) (fun Γ e _ => rawInterpret (piLimit E₂ ℓ) Γ e) hd V s).app _
      σ.op υ).IsDirected := by
  have hg := RecTyping.generic hd s
  have hR := RawTeleProperties.append .nil (hsoundF.recrTeleProperties hE₀ hI₀ hη hd s)
  have pps := fun p => hsoundF.genericTyped hE₀ hI₀ hη hd s (.param p)
  have pms := fun t => hsoundF.genericTyped hE₀ hI₀ hη hd s (.motive t)
  have pmins := fun t c => hsoundF.genericTyped hE₀ hI₀ hη hd s (.case t c)
  have hvar (v : Fin (ι.recrEnd s)) {Ξ' : CtxCat E₂ ℓ} (σ' : Ξ' ⟶ CtxCat.recr hd s)
      (υ' : RawValuation Ξ') (hυ' : SourceAdmissible σ' υ') : (υ' (Var.db v)).IsDirected :=
    SourceAdmissible.variable_isDirected hυ' v
  have hideal (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c))
      (v : Fin (ι.recrEnd (ι.allCtorIhTarget s c f))) :=
    hsoundF.allFieldTargetArgProperties hE₀ hI₀ hη s c hg.toIndData hR pps pms pmins f v
  unfold recursorPayload
  rw [RawActionFamily.apply_app, rawRecCaseFamily_value]
  apply rawRecCase_isDirected
  rotate_left
  · exact recoverMajor_isDirected hg.toRecData hrel s _ _ _ _ σ υ (fun _ => hvar _ σ υ hυ) (hvar _ σ υ hυ)
  · intro c Γ₃ σ₂
    exact hvar _ (σ₂ ≫ σ) (υ.pullback σ₂) (hυ.pullback σ₂)
  intro c f Γ₃ σ₂
  exact RawFamily.ctxLam_isDirected _ _
    (hsoundF.allFieldTeleProperties hE₀ hI₀ hη s c hg.toIndData pps) _
    (fun _ σ' υ' hυ' => RawFamily.ctxLam_isDirected _ _
      (hsoundF.allFieldTelescopeProperties hE₀ hI₀ hη s c hg.toIndData hR f pps) _
      (fun _ σ'' υ'' hυ'' => by
        rw [RawFamily.closedApps_value]
        exact rawApps_isDirected ⟨_, hV _ _ _⟩ _ fun v => ⟨_, (hideal c f v).term.ideal σ'' υ'' hυ''⟩)
      σ' υ' hυ')
    (σ₂ ≫ σ) (υ.pullback σ₂) (hυ.pullback σ₂)

theorem RawSoundR.recursorBody_isDirected (hrel : l.rel = true) {V : RecApprox E₂ ℓ ι}
    (hV : ∀ t {Ξ : CtxCat E₂ ℓ} (σ : Ξ ⟶ CtxCat.nil E₂ ℓ) (ρ : RawValuation Ξ),
      ((V t).app _ σ.op ρ).IsDirected)
    ⦃Ξ : CtxCat E₂ ℓ⦄ (σ : Ξ ⟶ CtxCat.recr hd s) (υ : RawValuation Ξ)
    (hυ : SourceAdmissible σ υ) :
    ((recursorBody (piLimit E₂ ℓ) (fun Γ e _ => rawInterpret (piLimit E₂ ℓ) Γ e) hd V s).app _
      σ.op υ).IsDirected := by
  apply (piLimit E₂ ℓ).rawExtend_isDirected
  · exact (hsoundF.recrBodyProperties hE₀ hI₀ hη hd s).ideal σ υ hυ
  · exact hsoundF.recursorPayload_isDirected hE₀ hI₀ hη hd s hrel hV σ υ hυ

theorem RawSoundR.recursor_isDirected (hrel : l.rel = true) (t : ι.SortIdx)
    {Ξ : CtxCat E₂ ℓ} (σ : Ξ ⟶ CtxCat.nil E₂ ℓ) (ρ : RawValuation Ξ) :
    ((recursor (piLimit E₂ ℓ) hd t).app _ σ.op ρ).IsDirected := by
  let step := recursorStep (piLimit E₂ ℓ) (fun Γ e _ => rawInterpret (piLimit E₂ ℓ) Γ e) hd
  have hiter (n : Nat) : ∀ t {Ξ : CtxCat E₂ ℓ} (σ : Ξ ⟶ CtxCat.nil E₂ ℓ) (ρ : RawValuation Ξ),
      ((step^[n] ⊥ t).app _ σ.op ρ).IsDirected := by
    induction n with
    | zero => exact fun _ _ _ _ => ΩLower.isDirected_bot
    | succ n ih =>
      intro t Ξ σ ρ
      rw [Function.iterate_succ_apply']
      exact RawFamily.ctxLam_isDirected _ _ (hsoundF.recrTeleProperties hE₀ hI₀ hη hd t)
        (recrTele_headRank_lt η ls t)
        (hsoundF.recursorBody_isDirected hE₀ hI₀ hη hd t hrel ih) σ ρ (.nil σ ρ)
  have hmono : Monotone fun n => step^[n] ⊥ := Monotone.monotone_iterate_of_le_map step.monotone bot_le
  change ((OrderHom.lfp step t).app _ σ.op ρ).IsDirected
  rw [fixedPoints.lfp_eq_sSup_iterate step (recursorStep_ωScottContinuous _ _ hd),
    RecApprox.iSup_apply, ΩLower.homObj_iSup_app]
  exact ΩLower.IsDirected.iSup
    (Monotone.directed_le fun _ _ hab => hmono hab t _ σ.op ρ) fun n => hiter n t σ ρ

end Generic

theorem CoherentShape.HasIdeality.recr_prop (hrel : l.rel = false) :
    HasIdeality Γ (.recr η s ls l ps ms mins is maj) := fun _ _ _ _ => by
  rw [rawInterpret_recr_prop _ hrel]
  exact ΩLower.isDirected_bot

theorem CoherentShape.HasSubstitution.recr_prop (hrel : l.rel = false) :
    HasSubstitution Γ (.recr η s ls l ps ms mins is maj) := fun _ _ σ _ _ _ _ _ => by
  change (rawInterpret (piLimit E₂ ℓ) _ (.recr η s ls l (fun p => (ps p).subst σ.subst)
    (fun s₁ => (ms s₁).subst σ.subst) (fun s₁ c₁ => (mins s₁ c₁).subst σ.subst)
    (fun i => (is i).subst σ.subst) (maj.subst σ.subst))).app _ _ _ = _
  rw [rawInterpret_recr_prop _ hrel, rawInterpret_recr_prop _ hrel]
  rfl

theorem CoherentShape.HasFixedness.recr_prop (hrel : l.rel = false) :
    HasFixedness Γ (.recr η s ls l ps ms mins is maj) (Inductive.motiveResult (ms s) is maj) :=
  fun _ _ _ _ _ => by
    rw [rawInterpret_recr_prop _ hrel]
    exact rawExtend_bottom_payload piLimit_isPayloadStrict _ _

theorem CoherentShape.HasSubstitution.recr (h : RecTyping Γ η s ls l ps ms mins is maj)
    (pargs : ∀ v, HasSubstitution Γ (Inductive.recrSubst ps ms mins is maj v)) :
    HasSubstitution Γ (.recr η s ls l ps ms mins is maj) := by
  intro Γ₂ Γ₃ σ₁ σ₂ ρs ρt hσ hadm
  cases hrel : l.rel with
  | false => exact HasSubstitution.recr_prop hrel σ₁ σ₂ ρs ρt hσ hadm
  | true =>
    have hterm (v : Fin (ι.recrEnd s)) :=
      congrFun (Inductive.recrSubst_comp (ps₁ := ps) (ms₁ := ms) (mins₁ := mins) (is₁ := is)
        (maj₁ := maj) σ₁.subst) v
    change (rawInterpret (piLimit E₂ ℓ) Γ₂ (.recr η s ls l (fun p => (ps p).subst σ₁.subst)
      (fun t => (ms t).subst σ₁.subst) (fun t c => (mins t c).subst σ₁.subst)
      (fun i => (is i).subst σ₁.subst) (maj.subst σ₁.subst))).app _ σ₂.op ρt = _
    rw [rawInterpret_recr _ (h.subst σ₁) hrel, rawInterpret_recr _ h hrel, RawFamily.closedApps_value,
      RawFamily.closedApps_value]
    congr 1
    · exact congrArg (fun τ => (recursor (piLimit E₂ ℓ) h.toRecDecl s).app _ (Quiver.Hom.op τ) fun _ => ⊥)
        (CtxCat.hom_nil_eq _ _)
    · funext v
      rw [op_comp, Functor.map_comp_apply, Tm.map_label]
      refine congr((Tm E₂ ℓ).map σ₂.op (Tm.label _ (e := $((hterm v).symm)) (t := $(?_)) _))
      simp [RecTyping.recrHom, Inductive.recrSubst_comp]
    · funext v
      rw [← hterm v]
      exact pargs v σ₁ σ₂ ρs ρt hσ hadm

theorem CoherentShape.HasEquality.recr (h₁ : RecTyping Γ η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
    (h₂ : RecTyping Γ η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
    (hargs : ∀ v, E₂[Γ.as.ctx] ⊢ Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁ v ≡
      Inductive.recrSubst ps₂ ms₂ mins₂ is₂ maj₂ v :
      (Ctx.get v (E₂.allRecrTele η s ls l)).subst (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁))
    (eargs : ∀ v, HasEquality Γ (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁ v)
      (Inductive.recrSubst ps₂ ms₂ mins₂ is₂ maj₂ v)) :
    HasEquality Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) := by
  intro Ξ σ ρ hρ
  cases hrel : l.rel with
  | false => rw [rawInterpret_recr_prop _ hrel, rawInterpret_recr_prop _ hrel]
  | true =>
    have hσ : E₂[Γ.as.ctx] ⊢ Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁ ≡
        Inductive.recrSubst ps₂ ms₂ mins₂ is₂ maj₂ ⊣ (CtxCat.recr h₁.toRecDecl s).as.ctx :=
      fun v => (congrArg (fun X => E₂[Γ.as.ctx] ⊢ _ : (Ctx.get v X).subst _)
        (Tele.nil_append _)).mpr (hargs v)
    rw [rawInterpret_recr _ h₁ hrel, rawInterpret_recr _ h₂ hrel, RawFamily.closedApps_value,
      RawFamily.closedApps_value]
    congr 1
    · funext v
      exact congrArg _ (Tm.label_eq (TypeEq.substitution_congr (CtxCat.recr h₁.toRecDecl s).as.wf hσ
        (IsType.typeEq ((CtxCat.recr h₁.toRecDecl s).as.wf.var v).regular)) (hσ v))
    · funext v
      exact eargs v σ ρ hρ

variable (hsoundF : RawSoundR E₂ ℓ .noRec pre₀) (hE₀ : EnvWF E₀) (hI₀ : InductiveBlockWF E₀ I₀)
  (hη : η = Head.here.map pre₀.sigs)

include hsoundF hE₀ hI₀ hη

section RecrArgs

variable (h : RecTyping Γ η s ls l ps ms mins is maj)
  (pargs : ∀ v, RawInterpretationProperties Γ (Inductive.recrSubst ps ms mins is maj v))
  (fargs : ∀ v, HasFixedness Γ (Inductive.recrSubst ps ms mins is maj v)
    ((Ctx.get v (E₂.allRecrTele η s ls l)).subst (Inductive.recrSubst ps ms mins is maj)))

include h in
theorem RawSoundR.recr_ideal (iargs : ∀ v, HasIdeality Γ (Inductive.recrSubst ps ms mins is maj v)) :
    HasIdeality Γ (.recr η s ls l ps ms mins is maj) := by
  intro Ξ σ ρ hρ
  cases hrel : l.rel with
  | false => exact HasIdeality.recr_prop hrel σ ρ hρ
  | true =>
    rw [rawInterpret_recr _ h hrel, RawFamily.closedApps_value]
    exact rawApps_isDirected ⟨_, hsoundF.recursor_isDirected hE₀ hI₀ hη h.toRecDecl hrel s _ _⟩ _
      fun v => ⟨_, iargs v σ ρ hρ⟩

include h pargs fargs in
theorem RawSoundR.recrHom_admissible
    {Ξ : CtxCat E₂ ℓ} (σ : Ξ ⟶ Γ) (ρ : RawValuation Ξ) (hρ : SourceAdmissible σ ρ) :
    SourceAdmissible (σ ≫ RawCtx.toCtx.map h.recrHom)
        (RawValuation.pushFin (fun _ => ⊥)
          fun v => (rawInterpret (piLimit E₂ ℓ) Γ (Inductive.recrSubst ps ms mins is maj v)).app _ σ.op ρ) :=
  RawTeleProperties.admissible_of_images (CtxCat.recr h.toRecDecl s).as.wf
    (RawTeleProperties.append .nil (hsoundF.recrTeleProperties hE₀ hI₀ hη h.toRecDecl s))
    h.recrHom σ ρ hρ pargs fun v =>
      (congrArg (fun X => HasFixedness Γ _ ((Ctx.get v X).subst _)) (Tele.nil_append _)).mpr (fargs v)

include h pargs fargs in
theorem RawSoundR.recr_value (hrel : l.rel = true)
    {Ξ : CtxCat E₂ ℓ} (σ : Ξ ⟶ Γ) (ρ : RawValuation Ξ) (hρ : SourceAdmissible σ ρ) :
    (rawInterpret (piLimit E₂ ℓ) Γ (.recr η s ls l ps ms mins is maj)).app _ σ.op ρ =
      (piLimit E₂ ℓ).rawExtend
        ((rawInterpret (piLimit E₂ ℓ) Γ (Inductive.motiveResult (ms s) is maj)).app _ σ.op ρ)
        ((Tm E₂ ℓ).map σ.op (Tm.label Γ.as h.typed))
        ((recursorPayload (piLimit E₂ ℓ) (fun Γ e _ => rawInterpret (piLimit E₂ ℓ) Γ e) h.toRecDecl
          (recursor (piLimit E₂ ℓ) h.toRecDecl) s).app _ (σ ≫ RawCtx.toCtx.map h.recrHom).op
          (RawValuation.pushFin (fun _ => ⊥)
          fun v => (rawInterpret (piLimit E₂ ℓ) Γ (Inductive.recrSubst ps ms mins is maj v)).app _ σ.op ρ)) := by
  have hlabel : (Tm E₂ ℓ).map (σ ≫ RawCtx.toCtx.map h.recrHom).op
      (Tm.label (CtxCat.recr h.toRecDecl s).as ((RecTyping.generic h.toRecDecl s).typed)) =
      (Tm E₂ ℓ).map σ.op (Tm.label Γ.as h.typed) := by
    rw [op_comp, Functor.map_comp_apply, Tm.map_label]
    congr 2
    · change (Inductive.motiveResult (.var (RecrBinder.motive (s := s) s).resolve)
        (fun i => .var (RecrBinder.index i).resolve) (.var RecrBinder.major.resolve)).subst
        (Inductive.recrSubst ps ms mins is maj) = Inductive.motiveResult (ms s) is maj
      rw [Inductive.motiveResult_subst]
      congr 1
      · exact Inductive.recrSubst_motive ps ms mins is maj s
      · funext i; exact Inductive.recrSubst_index ps ms mins is maj i
      · exact Inductive.recrSubst_major ps ms mins is maj
    · change Expr.recr η s ls l
        (fun p => Inductive.recrSubst ps ms mins is maj (RecrBinder.param (s := s) p).resolve)
        (fun t => Inductive.recrSubst ps ms mins is maj (RecrBinder.motive (s := s) t).resolve)
        (fun t c => Inductive.recrSubst ps ms mins is maj (RecrBinder.case (s := s) t c).resolve)
        (fun i => Inductive.recrSubst ps ms mins is maj (RecrBinder.index i).resolve)
        (Inductive.recrSubst ps ms mins is maj (RecrBinder.major (s := s)).resolve) = _
      congr 1
      · funext p; exact Inductive.recrSubst_param ps ms mins is maj p
      · funext t; exact Inductive.recrSubst_motive ps ms mins is maj t
      · funext t c; exact Inductive.recrSubst_case ps ms mins is maj t c
      · funext i; exact Inductive.recrSubst_index ps ms mins is maj i
      · exact Inductive.recrSubst_major ps ms mins is maj
  have hd := h.toRecDecl
  have hβ := RawFamily.ctxLam_openBeta (Γ₁ := CtxCat.nil E₂ ℓ)
    (E₂.allRecrTele η s ls l) (k := ι.recrEnd s) (by simp) (hd.block.allRecrTele s)
    (hsoundF.recrTeleProperties hE₀ hI₀ hη hd s)
    (recrTele_headRank_lt η ls s)
    (recursorBody (piLimit E₂ ℓ) (fun Γ e _ => rawInterpret (piLimit E₂ ℓ) Γ e) hd
      (recursor (piLimit E₂ ℓ) hd) s)
    (recursorBody_isFinitary _ _ hd (fun Γ e _ => rawInterpret_isFinitary _ Γ e) _ s)
    (hsoundF.recursorBody_isDirected hE₀ hI₀ hη hd s hrel
      (hsoundF.recursor_isDirected hE₀ hI₀ hη hd hrel))
    (σ ≫ RawCtx.toCtx.map h.recrHom) (fun _ => ⊥)
    (fun v => (rawInterpret (piLimit E₂ ℓ) Γ (Inductive.recrSubst ps ms mins is maj v)).app _ σ.op ρ)
    (hsoundF.recrHom_admissible hE₀ hI₀ hη h pargs fargs σ ρ hρ)
  rw [rawInterpret_recr _ h hrel, RawFamily.closedApps_value, recursor_unfold]
  have htype := (hsoundF.recrBodyProperties hE₀ hI₀ hη h.toRecDecl s).subst h.recrHom σ _ ρ
    (SemanticSubstitution.ofHom (CtxCat.recr h.toRecDecl s).as.wf h.recrHom σ ρ
      (fun v => (pargs v).subst) hρ)
    (hsoundF.recrHom_admissible hE₀ hI₀ hη h pargs fargs σ ρ hρ)
  simp only [show h.recrHom.subst = Inductive.recrSubst ps ms mins is maj from rfl,
    IndSig.recrBody_subst] at htype
  rw [htype]
  refine Eq.trans (Eq.trans ?_ hβ) ?_
  · congr 1
    · exact congrArg (fun τ => (RawFamily.ctxLam (piLimit E₂ ℓ) _ (CtxCat.nil E₂ ℓ) _ (hd.block.allRecrTele s)
        (recrTele_headRank_lt η ls s) _).app _ (Quiver.Hom.op τ) fun _ => ⊥) (CtxCat.hom_nil_eq _ _)
    · funext v
      rw [op_comp, Functor.map_comp_apply]
      simp only [CtxCat.nil, Fin.natAdd, Nat.zero_add, Fin.cast_mk]
      exact congrArg ((Tm E₂ ℓ).map σ.op) (Tm.map_varLabel h.recrHom v).symm
  · rw [recursorBody, RawFamily.decode_app_hom_coe, hlabel]

include h pargs fargs in
theorem RawSoundR.recr_fixed :
    HasFixedness Γ (.recr η s ls l ps ms mins is maj) (Inductive.motiveResult (ms s) is maj) := by
  intro Ξ he σ ρ hρ
  cases hrel : l.rel with
  | false => exact HasFixedness.recr_prop hrel he σ ρ hρ
  | true =>
    have hadm := hsoundF.recrHom_admissible hE₀ hI₀ hη h pargs fargs σ ρ hρ
    have hT : ((rawInterpret (piLimit E₂ ℓ) Γ (Inductive.motiveResult (ms s) is maj)).app _ σ.op ρ).IsDirected := by
      have ht := (hsoundF.recrBodyProperties hE₀ hI₀ hη h.toRecDecl s).subst h.recrHom σ _ ρ
        (SemanticSubstitution.ofHom (CtxCat.recr h.toRecDecl s).as.wf h.recrHom σ ρ
          (fun v => (pargs v).subst) hρ) hadm
      simp only [show h.recrHom.subst = Inductive.recrSubst ps ms mins is maj from rfl,
        IndSig.recrBody_subst] at ht
      rw [ht]
      exact fun {_} => (hsoundF.recrBodyProperties hE₀ hI₀ hη h.toRecDecl s).ideal _ _ hadm
    rw [hsoundF.recr_value hE₀ hI₀ hη h pargs fargs hrel σ ρ hρ]
    exact (piLimit E₂ ℓ).rawExtend_idempotent piLimit_isIdempotent _ hT
      (hsoundF.recursorPayload_isDirected hE₀ hI₀ hη h.toRecDecl s hrel
        (hsoundF.recursor_isDirected hE₀ hI₀ hη h.toRecDecl hrel) _ _ hadm)

end RecrArgs

theorem CoherentShape.RawJudgment.recrDF (h₁ : RecTyping Γ η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
    (h₂ : RecTyping Γ η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
    (hrec : E₂[Γ.as.ctx] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
      Inductive.motiveResult (ms₁ s) is₁ maj₁)
    (pargs : ∀ v, RawJudgment Γ (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁ v)
      (Inductive.recrSubst ps₂ ms₂ mins₂ is₂ maj₂ v)
      ((Ctx.get v (E₂.allRecrTele η s ls l)).subst (Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁)))
    (ptype : RawJudgment Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    RawJudgment Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) where
  syntactic := hrec
  type := ptype.left
  left := ⟨hsoundF.recr_ideal hE₀ hI₀ hη h₁ fun v => (pargs v).left.ideal,
    HasSubstitution.recr h₁ fun v => (pargs v).left.subst⟩
  right := ⟨hsoundF.recr_ideal hE₀ hI₀ hη h₂ fun v => (pargs v).right.ideal,
    HasSubstitution.recr h₂ fun v => (pargs v).right.subst⟩
  equal := HasEquality.recr h₁ h₂ (fun v => (pargs v).syntactic) fun v => (pargs v).equal
  fixed := hsoundF.recr_fixed hE₀ hI₀ hη h₁ (fun v => (pargs v).left) fun v => (pargs v).fixed

end Metalean
