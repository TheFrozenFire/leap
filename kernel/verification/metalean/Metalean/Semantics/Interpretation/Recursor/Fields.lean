/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.InstLevel
public import Metalean.Semantics.Interpretation.Recursor.Typing
public import Metalean.TypeTheory.Syntactic.Telescope
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

theorem Inductive.paramType_var {k : Nat} {ι : IndSig} {I : Inductive ζ ι}
    {ls : Fin ι.nlevels → Level ℓ} {Δ : Ctx ζ ι.nlevels ι.nparams (ι.nparams + k)}
    (p : Fin ι.nparams) :
    E[(I.params ++ Δ){ls}] ⊢ ok →
    E[(I.params ++ Δ){ls}] ⊢ .var (p.castAdd k) :
      I.paramType ls (fun q => .var (q.castAdd k)) p := by
  intro hΓ
  have hv := SubstWF.id hΓ (p.castAdd k)
  have hrestrict : (fun w : Var p.val =>
      Subst.id (w.castLE (show p.val ≤ ι.nparams + k by omega))) =
      fun w : Var p.val =>
        (Expr.var ((w.castLE (show p.val ≤ ι.nparams by omega)).castAdd k) :
          Expr ζ ℓ (ι.nparams + k)) :=
    funext fun _ => congrArg Expr.var (Fin.ext rfl)
  rw [Ctx.get_subst _ _ (p.castAdd k) p.val (by omega) rfl, hrestrict] at hv
  simpa [Inductive.paramType, Subst.id] using hv

theorem SubstWF.wkN {n m k : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m}
    {Δ : Ctx ζ ℓ m (m + k)} {σ : Subst ζ ℓ n m} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₂ ++ Δ] ⊢ (fun v => (σ v).wkN k) ⊣ Γ₁ := by
  intro hσ v
  have heq : ((Γ₁.get v).subst σ).wkN k = (Γ₁.get v).subst fun w => (σ w).wkN k := by
    simp only [Expr.wkN_eq_rename, Expr.subst_rename]
    rfl
  have hv : E[Γ₂ ++ Δ] ⊢ (σ v).wkN k : ((Γ₁.get v).subst σ).wkN k := Defeq.wkN (hσ v)
  rwa [heq] at hv

namespace CoherentShape

open CategoryTheory Presheaf

variable {Γ₁ Γ₂ : CtxCat E ℓ} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len}

section PrimarySource

variable (E : Env ζ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
  (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)

abbrev recursiveSourceTele :
    Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields)
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) :=
  ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
    (fun p => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p).wkN (ι.ctors s c).nfields)
    (Expr.boundVars ι.nparams (ι.ctors s c).nfields 0)

theorem recursiveSourceTele_subst {n : Nat} (ps : Fin ι.nparams → Expr ζ ℓ n) :
    Ctx.substN (Subst.liftN ps (ι.ctors s c).nfields) (ι.ctors s c).nrecFields
        (recursiveSourceTele E η ls s c) =
      ((E.get η).block.ctors s c).recursiveFieldTele (E.get η).block η ls
        (fun p => (ps p).wkN (ι.ctors s c).nfields)
        (Expr.boundVars n (ι.ctors s c).nfields 0) := by
  rw [Ctor.recursiveFieldTeleAux_subst]
  have h := Expr.boundVars_subst ps (ι.ctors s c).nfields 0
  simp only [Subst.liftN] at h
  rw [h]
  simp [Subst.id]

end PrimarySource

section PrimaryFields

variable (h : IndData Γ₁ η ls ps) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  (f : Fin (ι.ctors s c).nrecFields)

abbrev CtxCat.ctorSource : CtxCat E ℓ :=
  ⟨((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls},
    h.block.ordinaryClosedWF s c ls _ le_rfl⟩

theorem recursiveSourceTele_wf :
    TeleWF E (fun _ => True) (CtxCat.ctorSource h s c).as.ctx (recursiveSourceTele E η ls s c) := by
  let := Subst.category ζ ℓ
  have hparams := h.block.paramClosedWF ls
  have hfield := h.block.fieldTele s c hparams
    (ps := (Subst.id : Subst ζ ℓ ι.nparams ι.nparams))
    (fun p => Inductive.paramType_var (k := 0) (Δ := #t[]) p hparams)
  have hsplit := (TeleWF.of_append hfield).2
  have hctx : (E.get η).block.params{ls} ++
      ((E.get η).block.ctors s c).ordinaryFieldTele η ls (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) =
      ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} :=
    (congrArg ((E.get η).block.params{ls} ++ ·)
      ((Ctx.substFunctor _).map_id_apply _ _)).trans
    (Ctx.instL_append _ _ _).symm
  rwa [hctx] at hsplit

theorem sourceTelescope_wf :
    TeleWF E (fun _ => True) (CtxCat.ctorSource h s c).as.ctx
      (((E.get η).block.ctors s c).recursive f).tele{ls} :=
  (h.block.recField_tele s c f).instLevel ls fun _ => trivial

abbrev CtxCat.sourceFieldTarget : CtxCat E ℓ :=
  CtxCat.extendTele (CtxCat.ctorSource h s c) (((E.get η).block.ctors s c).recursive f).tele{ls}
    (sourceTelescope_wf h s c f)

theorem sourceIndexTyping (i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f))) :
    E[(CtxCat.sourceFieldTarget h s c f).as.ctx] ⊢
      ((((E.get η).block.ctors s c).recursive f).indices i |>.instSelf η){ls} :
      E.allIndexType η ls ((ι.ctors s c).recursiveTarget f)
        (fun p => ((Expr.var (p.castAdd (ι.ctors s c).nfields))).wkN ((ι.ctors s c).recursiveArity f))
        (fun j => ((((E.get η).block.ctors s c).recursive f).indices j |>.instSelf η){ls}) i := by
  have hi := h.block.recField_instantiatedIndices s c f
    (fun _ => rfl) i (SubstWF.id (CtxCat.ctorSource h s c).as.wf)
  simp only [RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id] at hi
  exact hi

abbrev CtxCat.ctorFields : CtxCat E ℓ :=
  CtxCat.extendTele Γ₁ (((E.get η).block.ctors s c).fieldTele (E.get η).block η ls ps)
    (h.block.fieldTele s c Γ₁.as.wf h.param)

def CtxCat.ctorFieldsProjection : (CtxCat.ctorFields h s c).as ⟶ Γ₁.as :=
  RawCtx.Hom.teleProjection (h.block.fieldTele s c Γ₁.as.wf h.param)

def CtxCat.ctorFieldsHom : (CtxCat.ctorFields h s c).as ⟶ (CtxCat.ctorSource h s c).as where
  subst := Fin.append ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary
  typed := h.block.primaryFieldTargetSubst s c h.param

theorem CtxCat.ctorFieldsHom_subst :
    (CtxCat.ctorFieldsHom h s c).subst =
      fun v => (Subst.liftN ps (ι.ctors s c).nfields v).wkN (ι.ctors s c).nrecFields := by
  funext v
  cases v using Fin.addCases with
  | left p => simp [CtxCat.ctorFieldsHom, CtorSig.fieldParams]
  | right f => simp [CtxCat.ctorFieldsHom, CtorSig.fieldOrdinary]

def CtorInstance.generic :
    CtorInstance (CtxCat.ctorFields h s c) η s c ls ((ι.ctors s c).fieldParams ps) where
  fds := (ι.ctors s c).fieldOrdinary
  recFds := (ι.ctors s c).fieldRecursive
  typed.ordinary := (h.block.primaryFieldOrdinary s c · h.param)
  typed.recursive := (h.block.primaryFieldRecursive s c · Γ₁.as.wf h.param)

end PrimaryFields

section AllFields

variable (h : IndData Γ₁ η ls ps)

/-- Weakened parameters inside the unified field context for `(s, c)`. -/
def allFieldParams {n : Nat} (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (ps : Fin ι.nparams → Expr ζ ℓ n) :
    Fin ι.nparams → Expr ζ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) :=
  fun p => ((ps p).wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c)

abbrev CtxCat.allCtorFields (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : CtxCat E ℓ :=
  CtxCat.extendTele Γ₁ (E.allFieldTele η ls ps s c)
    (h.block.allFieldTele s c Γ₁.as.wf h.param)

def CtxCat.allCtorFieldsProjection (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (CtxCat.allCtorFields h s c).as ⟶ Γ₁.as :=
  RawCtx.Hom.teleProjection (h.block.allFieldTele s c Γ₁.as.wf h.param)

include h in
theorem auxFieldClosedWF (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    E[((E.get η).block.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls}] ⊢ ok := by
  have hΓp := h.block.paramClosedWF ls
  have hvarp : ∀ p, E[(E.get η).block.params{ls}] ⊢ (.var p : Expr ζ ℓ ι.nparams) :
      (E.get η).block.paramType ls .var p := fun p => by simpa using hΓp.var p
  have htele := h.block.allFieldTele (.inr a) c hΓp hvarp
  rw [Ctx.instL_append, Env.allFieldTele_instL]
  exact htele.appendCtxWF hΓp

abbrev CtxCat.auxCtorSource (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) : CtxCat E ℓ :=
  ⟨((E.get η).block.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls},
    auxFieldClosedWF h a c⟩

theorem auxFieldSubstWF (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢
      Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps) (ι.auxCtors a c).fieldOrdinary)
        (ι.auxCtors a c).fieldRecursive ⊣
      (CtxCat.auxCtorSource h a c).as.ctx := by
  let I := (E.get η).block
  let aux := I.auxSorts a
  let I_a := (E.get aux.head).block
  let c' := c.cast aux.nctors_eq.symm
  have hB_a := h.block.auxInductiveWF a
  have hΓp := h.block.paramClosedWF ls
  have hvarp : ∀ p, E[I.params{ls}] ⊢ (.var p : Expr ζ ℓ ι.nparams) : I.paramType ls .var p :=
    fun p => by simpa using hΓp.var p
  have htele_a := hB_a.fieldTele aux.sort c' hΓp (h.block.auxParams_typed a · hvarp)
  have haux_ord_tele := hB_a.ordinaryFieldTele aux.sort c' (h.block.auxParams_typed a · hvarp)
  have hps_f : ∀ p, E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢
      (ι.auxCtors a c).fieldParams ps p :
      I.paramType ls ((ι.auxCtors a c).fieldParams ps) p :=
    fun p => InductiveWF.auxFieldParams a c p h.param
  have hpsEq := Inductive.paramSubstEq hps_f
  have hfields := fun f => h.block.auxFieldOrdinary a c f h.param
  have hrecFields := fun f => h.block.auxFieldRecursive a c f Γ₁.as.wf h.param
  change E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢ _ ⊣
    ((I.params ++ E.allFieldTele η Level.param .var (.inr a) c){ls})
  rw [Ctx.instL_append, Env.allFieldTele_instL]
  have hcore : ∀ {no nr : Nat}
      (ho : (aux.containerSig.ctors aux.sort c').nfields = no)
      (hr : (aux.containerSig.ctors aux.sort c').nrecFields = nr)
      (fds : Fin no → Expr ζ ℓ (CtxCat.allCtorFields h (.inr a) c).as.len)
      (recFds : Fin nr → Expr ζ ℓ (CtxCat.allCtorFields h (.inr a) c).as.len),
      (∀ f : Fin no, E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢ fds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast ho.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
            fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
      (∀ f : Fin nr, E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢ recFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast hr.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
          (Fin.append (I.auxParams η a ls ((ι.auxCtors a c).fieldParams ps))
            fun g => fds (g.cast ho))) →
      E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢
        Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps) fds) recFds ⊣
        I.params{ls} ++ Tele.castEnd (by dsimp only; omega)
          ((I_a.ctors aux.sort c').fieldTele I_a aux.head (I.auxLevels a ls)
            (I.auxParams η a ls .var)) := by
    rintro _ _ rfl rfl fds recFds hf hrf
    rw [Tele.castEnd_rfl, Ctor.fieldTele, ← Tele.append_assoc]
    have h1 : E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢
        Fin.append ((ι.auxCtors a c).fieldParams ps) fds ≡
        Fin.append ((ι.auxCtors a c).fieldParams ps) fds ⊣
        I.params{ls} ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls .var) := by
      refine SubstEq.extendFamily haux_ord_tele hpsEq fun f => ?_
      rw [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
        Ctx.entry_substN _ _ _ f.val (by omega) (by omega) (by omega) (by omega),
        ← Ctx.entry_instL]
      have hcomp_aux : Subst.comp (fun x => (E.get η).block.auxParams η a ls .var x)
          ((ι.auxCtors a c).fieldParams ps) =
          (E.get η).block.auxParams η a ls ((ι.auxCtors a c).fieldParams ps) := by
        funext q; simp [Subst.comp, Inductive.auxParams_subst]
      simpa [hcomp_aux, Expr.subst_subst] using hf f
    have hrec_tele : TeleWF E (fun _ => True)
        (I.params{ls} ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls .var))
        ((I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
          (fun p => (I.auxParams η a ls .var p).wkN _)
          (Expr.boundVars ι.nparams _ 0)) :=
      (TeleWF.of_append (by simpa [Ctor.fieldTele] using htele_a)).2
    have h2 : E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢
        Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps) fds) recFds ≡
        Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps) fds) recFds ⊣
        I.params{ls} ++ (I_a.ctors aux.sort c').ordinaryFieldTele aux.head
          (I.auxLevels a ls) (I.auxParams η a ls .var) ++
        (I_a.ctors aux.sort c').recursiveFieldTele I_a aux.head (I.auxLevels a ls)
          (fun p => (I.auxParams η a ls .var p).wkN _)
          (Expr.boundVars ι.nparams _ 0) := by
      refine SubstEq.extendFamily hrec_tele h1 fun f => ?_
      rw [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes,
        Expr.wkN_subst_append, RecField.instantiatedType_subst]
      simpa [Expr.boundVars, Inductive.auxParams_subst, Fin.append_comp] using hrf f
    exact h2.left
  exact hcore (aux.ctorArity_eq c).1 (aux.ctorArity_eq c).2 _ _ hfields hrecFields

def CtxCat.auxCtorFieldsHom (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    (CtxCat.allCtorFields h (.inr a) c).as ⟶ (CtxCat.auxCtorSource h a c).as where
  subst := Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps)
    (ι.auxCtors a c).fieldOrdinary) (ι.auxCtors a c).fieldRecursive
  typed := auxFieldSubstWF h a c

def allFieldTelescope (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) :
    Ctx ζ ℓ (CtxCat.allCtorFields h s c).as.len
      ((CtxCat.allCtorFields h s c).as.len + ι.allCtorIhArity s c f) :=
  match s with
  | .inl s₀ =>
    (((E.get η).block.ctors s₀ c).recursive f).instantiatedTelescope ls
      (Fin.append ((ι.ctors s₀ c).fieldParams ps) (ι.ctors s₀ c).fieldOrdinary)
  | .inr a =>
    (((E.get η).block.auxSorts a).ctors c).instantiatedIhTele η ls
      (Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps) (ι.auxCtors a c).fieldOrdinary)
        (ι.auxCtors a c).fieldRecursive) f

theorem allFieldTelescope_wf (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) :
    TeleWF E (fun _ => True) (CtxCat.allCtorFields h s c).as.ctx (allFieldTelescope h s c f) := by
  cases s with
  | inl s₀ =>
    exact (sourceTelescope_wf h s₀ c f).substitution (CtxCat.ctorFieldsHom h s₀ c).typed
  | inr a =>
    exact ((h.block.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls
      fun _ => trivial).substitution (CtxCat.auxCtorFieldsHom h a c).typed

abbrev CtxCat.allCtorFieldTarget (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) : CtxCat E ℓ :=
  CtxCat.extendTele (CtxCat.allCtorFields h s c) (allFieldTelescope h s c f)
    (allFieldTelescope_wf h s c f)

def allFieldIndices (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    Fin (ι.allNindices (ι.allCtorIhTarget s c f)) →
      Expr ζ ℓ (CtxCat.allCtorFieldTarget h s c f).as.len :=
  match s with
  | .inl s₀ =>
    (((E.get η).block.ctors s₀ c).recursive f).instantiatedIndices η ls
      (Fin.append ((ι.ctors s₀ c).fieldParams ps) (ι.ctors s₀ c).fieldOrdinary)
  | .inr a =>
    (((E.get η).block.auxSorts a).ctors c).instantiatedIhIndices η ls
      (Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps) (ι.auxCtors a c).fieldOrdinary)
        (ι.auxCtors a c).fieldRecursive) f

def allAppliedMajor (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    Expr ζ ℓ (CtxCat.allCtorFieldTarget h s c f).as.len :=
  match s with
  | .inl s₀ =>
    ((ι.ctors s₀ c).fieldRecursive f).applyBound ((ι.ctors s₀ c).recursiveArity f)
  | .inr a =>
    (Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive
      ((ι.auxCtors a c).ihFieldPos f)).applyBound ((ι.auxCtors a c).ihArity f)

theorem allIndexTyping (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c))
    (i : Fin (ι.allNindices (ι.allCtorIhTarget s c f))) :
    E[(CtxCat.allCtorFieldTarget h s c f).as.ctx] ⊢ allFieldIndices h s c f i :
      E.allIndexType η ls (ι.allCtorIhTarget s c f)
        (fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
        (allFieldIndices h s c f) i := by
  cases s with
  | inl s₀ =>
    exact h.block.recField_instantiatedIndices s₀ c f (fun p => Fin.append_left _ _ p) i
      (h.block.primaryFieldTargetSubst s₀ c h.param)
  | inr a =>
    have htele := (h.block.auxCtor_ihTele_raw a c f).instLevel (Q := fun _ => True) ls
      fun _ => trivial
    have hσ := (CtxCat.auxCtorFieldsHom h a c).typed
    have hσLift := SubstWF.liftN htele hσ
    have hpsEq :
        (fun p : Fin ι.nparams =>
          Subst.liftN (Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps)
            (ι.auxCtors a c).fieldOrdinary) (ι.auxCtors a c).fieldRecursive)
            ((ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
          fun p => ((ι.auxCtors a c).fieldParams ps p).wkN ((ι.auxCtors a c).ihArity f) := by
      funext p
      rw [show (⟨p.val, by omega⟩ :
        Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
          (ι.auxCtors a c).ihArity f)) =
          ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
            ((ι.auxCtors a c).ihArity f) by ext; rfl,
        Subst.liftN_castAdd]
      simp
    have hi := ((h.block.auxCtor_ihIndices_raw a c f i).instLevel ls).substitution (by
      rw [Ctx.instL_append]; exact hσLift)
    dsimp only [allFieldIndices, allFieldTelescope, allFieldParams,
      IndSig.allCtorIhTarget, IndSig.allCtorIhArity, CtxCat.auxCtorFieldsHom] at hi ⊢
    unfold AuxCtor.instantiatedIhIndices AuxCtor.instantiatedIhTele
    simpa [AuxCtorSig.fieldParams, IndSig.allCtorNfields, IndSig.allCtorNrecFields, hpsEq] using hi

theorem allAppliedMajor_typed (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) :
    E[(CtxCat.allCtorFieldTarget h s c f).as.ctx] ⊢ allAppliedMajor h s c f :
      (E.get η).block.sortType η (ι.allCtorIhTarget s c f) ls
        (fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
        (allFieldIndices h s c f) := by
  cases s with
  | inl s₀ =>
    have hfield := h.block.primaryFieldRecursive s₀ c f Γ₁.as.wf h.param
    rw [RecField.instantiatedType] at hfield
    have ⟨_, hpi⟩ := hfield.regular
    have ⟨_, _, hind⟩ := Ctx.pi_isType_inv _ (CtxCat.allCtorFields h (.inl s₀) c).as.wf hpi
    exact Ctx.pi_applyBound (CtxCat.allCtorFieldTarget h (.inl s₀) c f).as.wf hind hfield
  | inr a =>
    let ac := ((E.get η).block.auxSorts a).ctors c
    have hσ := (CtxCat.auxCtorFieldsHom h a c).typed
    have hconv := ((h.block.auxCtor_ihConv_raw a c f).instLevel ls).substitution hσ
    have hvar_j := hσ ⟨ι.nparams + ((ι.auxCtors a c).ihFieldPos f).val,
      by dsimp [IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
    have hpsEq :
        (fun p : Fin ι.nparams =>
          Subst.liftN (Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps)
            (ι.auxCtors a c).fieldOrdinary) (ι.auxCtors a c).fieldRecursive)
            ((ι.auxCtors a c).ihArity f) ⟨p.val, by omega⟩) =
          fun p => ((ι.auxCtors a c).fieldParams ps p).wkN ((ι.auxCtors a c).ihArity f) := by
      funext p
      rw [show (⟨p.val, by omega⟩ :
        Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields +
          (ι.auxCtors a c).ihArity f)) =
          ((p.castAdd (ι.auxCtors a c).ctorNfields).castAdd (ι.auxCtors a c).ctorNrecFields).castAdd
            ((ι.auxCtors a c).ihArity f) by ext; rfl,
        Subst.liftN_castAdd]
      simp
    have hvar_val_gen (pos : Fin ((ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) :
        Fin.append (Fin.append ((ι.auxCtors a c).fieldParams ps)
          (ι.auxCtors a c).fieldOrdinary) (ι.auxCtors a c).fieldRecursive
          ⟨ι.nparams + pos.val, by omega⟩ =
        Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive pos := by
      cases pos using Fin.addCases with
      | left j =>
        have heq : (⟨ι.nparams + (j.castAdd (ι.auxCtors a c).ctorNrecFields).val, by omega⟩ :
            Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) =
            (Fin.natAdd ι.nparams j).castAdd (ι.auxCtors a c).ctorNrecFields := by
          ext; simp [Fin.natAdd]
        rw [heq]
        simp
      | right j =>
        have heq : (⟨ι.nparams + (Fin.natAdd (ι.auxCtors a c).ctorNfields j).val, by omega⟩ :
            Fin (ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields)) =
            Fin.natAdd (ι.nparams + (ι.auxCtors a c).ctorNfields) j := by
          ext; simp [Fin.natAdd, Nat.add_assoc]
        rw [heq]
        simp
    have hvar_val := hvar_val_gen ((ι.auxCtors a c).ihFieldPos f)
    have hrf : E[(CtxCat.allCtorFields h (.inr a) c).as.ctx] ⊢
        Fin.append (ι.auxCtors a c).fieldOrdinary (ι.auxCtors a c).fieldRecursive
          ((ι.auxCtors a c).ihFieldPos f) :
        Ctx.pi ((E.get η).block.sortType η ((ι.auxCtors a c).ihTarget f) ls
          (fun p => ((ι.auxCtors a c).fieldParams ps p).wkN ((ι.auxCtors a c).ihArity f))
          (allFieldIndices h (.inr a) c f))
          (allFieldTelescope h (.inr a) c f) := by
      rw [← hvar_val]
      have hc := hconv.conv (by simpa [Ctx.get_instL] using hvar_j)
      dsimp only [allFieldTelescope, allFieldIndices, CtxCat.auxCtorFieldsHom] at hc ⊢
      unfold AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
      simpa [hpsEq] using hc
    have hpsWk := InductiveWF.paramsWkN (Θ := allFieldTelescope h (.inr a) c f)
      (fun p => InductiveWF.auxFieldParams a c p h.param)
    exact Ctx.pi_applyBound (CtxCat.allCtorFieldTarget h (.inr a) c f).as.wf
      (h.block.sortType_congr _ hpsWk (allIndexTyping h (.inr a) c f)) hrf

def CtxCat.allCtorFieldTargetHom (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) :
    (CtxCat.allCtorFieldTarget h s c f).as ⟶ Γ₁.as where
  subst v := ((CtxCat.allCtorFieldsProjection h s c).subst v).wkN (ι.allCtorIhArity s c f)
  typed := SubstWF.wkN (CtxCat.allCtorFieldsProjection h s c).typed

theorem CtxCat.allCtorFieldTargetHom_param (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) (e : Expr ζ ℓ Γ₁.as.len) :
    e.subst (CtxCat.allCtorFieldTargetHom h s c f).subst =
      ((e.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c)).wkN (ι.allCtorIhArity s c f) := by
  simp only [CtxCat.allCtorFieldTargetHom, CtxCat.allCtorFieldsProjection,
    RawCtx.Hom.teleProjection, Expr.var_wkN]
  simp [Expr.wkN_eq_rename]
  rfl

theorem allCtorFieldTargetHom_params (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) :
    (fun p => (ps p).subst (CtxCat.allCtorFieldTargetHom h s c f).subst) =
      fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f) :=
  funext fun p => CtxCat.allCtorFieldTargetHom_param h s c f (ps p)

def AuxCtorInstance.generic (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    AuxCtorInstance (CtxCat.allCtorFields h (.inr a) c) η a c ls
      ((ι.auxCtors a c).fieldParams ps) where
  fds := (ι.auxCtors a c).fieldOrdinary
  recFds := (ι.auxCtors a c).fieldRecursive
  typed := {
    ordinary := fun f => by
      simpa [Ctor.ordinaryFieldExpr] using
        h.block.auxFieldOrdinary a c (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).1) h.param
    recursive := fun f => by
      simpa [Ctor.recursiveFieldExpr] using
        h.block.auxFieldRecursive a c (f.cast (((E.get η).block.auxSorts a).ctorArity_eq c).2) Γ₁.as.wf h.param }

def genericIH (l : Level ℓ) (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    Expr ζ ℓ (CtxCat.allCtorFields h s c).as.len :=
  match s with
  | .inl s₀ =>
    (CtorInstance.generic h s₀ c).ih l
      (fun t => ((ms t).wkN (ι.ctors s₀ c).nfields).wkN (ι.ctors s₀ c).nrecFields)
      (fun t c₁ => ((mins t c₁).wkN (ι.ctors s₀ c).nfields).wkN (ι.ctors s₀ c).nrecFields) f
  | .inr a =>
    (AuxCtorInstance.generic h a c).ih l
      (fun t => ((ms t).wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields)
      (fun t c₁ => ((mins t c₁).wkN (ι.auxCtors a c).ctorNfields).wkN (ι.auxCtors a c).ctorNrecFields) f

def genericIHType (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    Expr ζ ℓ (CtxCat.allCtorFields h s c).as.len :=
  match s with
  | .inl s₀ => ((E.get η).block.ctors s₀ c).ihType η ls ps ms f
  | .inr a => (((E.get η).block.auxSorts a).ctors c).ihType η ls ps ms f

theorem genericIH_eq_lam (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    genericIH h l ms mins s c f =
      (allFieldTelescope h s c f).lam
        (.recr η (ι.allCtorIhTarget s c f) ls l
          (fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
          (fun t => (ms t).subst (CtxCat.allCtorFieldTargetHom h s c f).subst)
          (fun t c₁ => (mins t c₁).subst (CtxCat.allCtorFieldTargetHom h s c f).subst)
          (allFieldIndices h s c f) (allAppliedMajor h s c f)) := by
  cases s with
  | inl s₀ =>
    simp only [CtxCat.allCtorFieldTargetHom_param]
    cases ((E.get η).block.ctors s₀ c).recursive f
    rfl
  | inr a =>
    simp only [CtxCat.allCtorFieldTargetHom_param]
    rfl

theorem genericIHType_eq_pi (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    genericIHType h ms s c f =
      (allFieldTelescope h s c f).pi
        (Inductive.motiveResult
          ((ms (ι.allCtorIhTarget s c f)).subst (CtxCat.allCtorFieldTargetHom h s c f).subst)
          (allFieldIndices h s c f) (allAppliedMajor h s c f)) := by
  cases s with
  | inl s₀ =>
    simp only [genericIHType, Ctor.ihType, Ctor.ihTypeWith, CtxCat.allCtorFieldTargetHom_param,
      allFieldTelescope, allFieldIndices, allAppliedMajor]
    cases ((E.get η).block.ctors s₀ c).recursive f
    rfl
  | inr a =>
    simp only [genericIHType, AuxCtor.ihType, AuxCtor.ihTypeWith, CtxCat.allCtorFieldTargetHom_param,
      allFieldTelescope, allFieldIndices, allAppliedMajor]

/-! ### Primary-sort convenience aliases -/

abbrev fieldTelescope (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :=
  allFieldTelescope h (.inl s) c f

theorem fieldTelescope_wf (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    TeleWF E (fun _ => True) (CtxCat.ctorFields h s c).as.ctx (fieldTelescope h s c f) :=
  allFieldTelescope_wf h (.inl s) c f

abbrev CtxCat.ctorFieldTarget (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) : CtxCat E ℓ :=
  CtxCat.allCtorFieldTarget h (.inl s) c f

abbrev fieldIndices (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :=
  allFieldIndices h (.inl s) c f

abbrev appliedMajor (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :=
  allAppliedMajor h (.inl s) c f

abbrev CtxCat.ctorFieldTargetHom (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) : (CtxCat.ctorFieldTarget h s c f).as ⟶ Γ₁.as :=
  CtxCat.allCtorFieldTargetHom h (.inl s) c f

theorem CtorInstance.generic_ih_eq_lam (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len) :
    (generic h s c).ih l
      (fun s₁ => ((ms s₁).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      (fun s₁ c₁ => ((mins s₁ c₁).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields) f =
      (fieldTelescope h s c f).lam
        (.recr η ((ι.ctors s c).recursiveTarget f) ls l
          (fun p => ((ι.ctors s c).fieldParams ps p).wkN ((ι.ctors s c).recursiveArity f))
          (fun s₁ => (ms s₁).subst (CtxCat.ctorFieldTargetHom h s c f).subst)
          (fun s₁ c₁ => (mins s₁ c₁).subst (CtxCat.ctorFieldTargetHom h s c f).subst)
          (fieldIndices h s c f) (appliedMajor h s c f)) :=
  genericIH_eq_lam h ms mins (.inl s) c f

theorem CtorInstance.generic_ihType_eq_pi (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len) :
    ((E.get η).block.ctors s c).ihTypeWith η ls
      (fun s₁ => ((ms s₁).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      ((ι.ctors s c).fieldParams ps) (ι.ctors s c).fieldOrdinary (ι.ctors s c).fieldRecursive f =
      (fieldTelescope h s c f).pi
        (Inductive.motiveResult
          ((ms ((ι.ctors s c).recursiveTarget f)).subst (CtxCat.ctorFieldTargetHom h s c f).subst)
          (fieldIndices h s c f) (appliedMajor h s c f)) :=
  genericIHType_eq_pi h ms (.inl s) c f

end AllFields

section RecDataFields

variable {ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len}
  {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len}
  (h : RecData Γ₁ η ls l ps ms mins)

theorem RecData.allFields (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    RecData (CtxCat.allCtorFields h.toIndData s c) η ls l (allFieldParams s c ps)
      (fun s₁ => ((ms s₁).wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c))
      fun s₁ c₁ => ((mins s₁ c₁).wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c) := by
  have hsub := h.subst (CtxCat.allCtorFieldsProjection h.toIndData s c)
  have hwk (e : Expr ζ ℓ Γ₁.as.len) :
      e.subst (CtxCat.allCtorFieldsProjection h.toIndData s c).subst =
        (e.wkN (ι.allCtorNfields s c)).wkN (ι.allCtorNrecFields s c) := by
    simp only [CtxCat.allCtorFieldsProjection, RawCtx.Hom.teleProjection, Expr.wkN_eq_rename,
      Expr.subst_vars, Expr.rename_rename]
    rfl
  unfold allFieldParams
  simpa only [hwk] using hsub

theorem RecData.fields (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    RecData (CtxCat.ctorFields h.toIndData s c) η ls l ((ι.ctors s c).fieldParams ps)
      (fun s₁ => ((ms s₁).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      fun s₁ c₁ => ((mins s₁ c₁).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields :=
  h.allFields (.inl s) c

theorem RecData.allIhTyping (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) :
    RecTyping (CtxCat.allCtorFieldTarget h.toIndData s c f) η (ι.allCtorIhTarget s c f) ls l
      (fun p => (allFieldParams s c ps p).wkN (ι.allCtorIhArity s c f))
      (fun s₁ => (ms s₁).subst (CtxCat.allCtorFieldTargetHom h.toIndData s c f).subst)
      (fun s₁ c₁ => (mins s₁ c₁).subst (CtxCat.allCtorFieldTargetHom h.toIndData s c f).subst)
      (allFieldIndices h.toIndData s c f) (allAppliedMajor h.toIndData s c f) := by
  have h' := h.subst (CtxCat.allCtorFieldTargetHom h.toIndData s c f)
  rw [allCtorFieldTargetHom_params] at h'
  exact ⟨h', allIndexTyping h.toIndData s c f, allAppliedMajor_typed h.toIndData s c f⟩

theorem RecData.ihTyping (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    RecTyping (CtxCat.ctorFieldTarget h.toIndData s c f) η ((ι.ctors s c).recursiveTarget f) ls l
      (fun p => ((ι.ctors s c).fieldParams ps p).wkN ((ι.ctors s c).recursiveArity f))
      (fun s₁ => (ms s₁).subst (CtxCat.ctorFieldTargetHom h.toIndData s c f).subst)
      (fun s₁ c₁ => (mins s₁ c₁).subst (CtxCat.ctorFieldTargetHom h.toIndData s c f).subst)
      (fieldIndices h.toIndData s c f) (appliedMajor h.toIndData s c f) :=
  h.allIhTyping (.inl s) c f

theorem genericIH_typed (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    E[(CtxCat.allCtorFields h.toIndData s c).as.ctx] ⊢
      genericIH h.toIndData l ms mins s c f :
      genericIHType h.toIndData ms s c f := by
  rw [genericIH_eq_lam, genericIHType_eq_pi]
  exact Ctx.lam_congr (CtxCat.allCtorFieldTarget h.toIndData s c f).as.wf
    (h.allIhTyping s c f).typed

noncomputable def genericIHName (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (f : Fin (ι.allCtorNIhs s c)) : Tm_ (CtxCat.allCtorFields h.toIndData s c) :=
  Tm.label (CtxCat.allCtorFields h.toIndData s c).as (genericIH_typed h s c f)

end RecDataFields

end CoherentShape

end Metalean
