/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive
public import Metalean.Syntax.Inductive.Recursor.Substitution
public import Metalean.Semantics.Interpretation.Inductive
public import Metalean.Semantics.Interpretation.Recursor.Telescope

@[expose] public section

namespace Metalean.CoherentShape

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

open CategoryTheory Presheaf IndSig

variable {Γ₁ Γ₂ : CtxCat E ℓ} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s₀ : Fin ι.nsorts} {s : ι.SortIdx}
  {c₀ : Fin (ι.nctors s₀)} {c : Fin (ι.allNctors s)}
  {a : Fin ι.nnested} {ca : Fin (ι.auxNctors a)}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len}
  {ms₁ ms₂ : ι.SortIdx → Expr ζ ℓ Γ₁.as.len}
  {mins₁ mins₂ : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len}
  {is₁ is₂ : Fin (ι.allNindices s) → Expr ζ ℓ Γ₁.as.len} {maj₁ maj₂ : Expr ζ ℓ Γ₁.as.len}
  {fds : Fin (ι.ctors s₀ c₀).nfields → Expr ζ ℓ Γ₁.as.len}
  {recFds : Fin (ι.ctors s₀ c₀).nrecFields → Expr ζ ℓ Γ₁.as.len}

/-- Public constructor head observed by the recursor for primary or auxiliary `(s, c)`. -/
def allCtorHead (E : Env ζ) (η : Head ζ (.inductive ι)) :
    (s : ι.SortIdx) → Fin (ι.allNctors s) → CtorHead ζ
  | .inl s₀, c => ⟨η, s₀, c⟩
  | .inr a, c =>
    let aux := (E.get η).block.auxSorts a
    ⟨aux.head, aux.sort, c.cast aux.nctors_eq.symm⟩

@[simp] theorem allCtorHead_inl (E : Env ζ) (η : Head ζ (.inductive ι))
    (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) :
    allCtorHead E η (.inl s₀) c = ⟨η, s₀, c⟩ := rfl

@[simp] theorem allCtorHead_inr (E : Env ζ) (η : Head ζ (.inductive ι))
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    allCtorHead E η (.inr a) c =
      ⟨((E.get η).block.auxSorts a).head, ((E.get η).block.auxSorts a).sort,
        c.cast ((E.get η).block.auxSorts a).nctors_eq.symm⟩ := rfl

theorem allCtorHead_injective {E : Env ζ} {η : Head ζ (.inductive ι)}
    {s : ι.SortIdx} {c₁ c₂ : Fin (ι.allNctors s)}
    (h : allCtorHead E η s c₁ = allCtorHead E η s c₂) : c₁ = c₂ := by
  cases s with
  | inl s₀ =>
    cases h
    rfl
  | inr a =>
    simp only [allCtorHead_inr, CtorHead.mk.injEq] at h
    have hc : c₁.cast ((E.get η).block.auxSorts a).nctors_eq.symm =
        c₂.cast ((E.get η).block.auxSorts a).nctors_eq.symm :=
      eq_of_heq h.2.2.2
    exact Fin.ext (by simpa using congrArg Fin.val hc)

theorem allCtorHead_arity (E : Env ζ) (η : Head ζ (.inductive ι))
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (allCtorHead E η s c).arity = ι.allCtorNfields s c + ι.allCtorNrecFields s c := by
  cases s with
  | inl s₀ => rfl
  | inr a =>
    have h := ((E.get η).block.auxSorts a).ctorArity_eq c
    simp only [allCtorHead_inr, CtorHead.arity, CtorHead.sig,
      IndSig.allCtorNfields, IndSig.allCtorNrecFields]
    rw [h.1, h.2]

/-- Structure predicate for the public constructor head of primary or auxiliary `(s, c)`. -/
abbrev AllIsStructure (E : Env ζ) (η : Head ζ (.inductive ι))
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Prop :=
  (E.get (allCtorHead E η s c).η).block.IsStructure (allCtorHead E η s c).s (allCtorHead E η s c).c

theorem AllIsStructure.ctor_unique {s : ι.SortIdx} {c : Fin (ι.allNctors s)}
    (hs : AllIsStructure E η s c) (c' : Fin (ι.allNctors s)) : c' = c := by
  cases s with
  | inl s₀ => exact Inductive.IsStructure.ctor_unique hs c'
  | inr a =>
    have h := Inductive.IsStructure.ctor_unique hs
      (c'.cast ((E.get η).block.auxSorts a).nctors_eq.symm)
    exact Fin.ext (by simpa using congrArg Fin.val h)

structure IndData (Γ₁ : CtxCat E ℓ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len) : Prop where
  block : InductiveWF E η
  param (p : Fin ι.nparams) : E[Γ₁.as.ctx] ⊢ ps p : (E.get η).block.paramType ls ps p

theorem IndData.auxIndData (h : IndData Γ₁ η ls ps₁) (a : Fin ι.nnested) :
    IndData Γ₁ ((E.get η).block.auxSorts a).head ((E.get η).block.auxLevels a ls)
      ((E.get η).block.auxParams η a ls ps₁) where
  block := h.block.auxInductiveWF a
  param q := h.block.auxParams_typed a q h.param

structure RecDecl (E : Env ζ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (l : Level ℓ) : Prop where
  block : InductiveWF E η
  allowed : (E.get η).block.RecAllowed ls l

structure RecData (Γ₁ : CtxCat E ℓ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len)
    (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len) : Prop
    extends IndData Γ₁ η ls ps, RecDecl E η ls l where
  motive (s₁ : ι.SortIdx) : E[Γ₁.as.ctx] ⊢ ms s₁ : E.allMotiveType η ls ps l s₁
  case (s₁ : ι.SortIdx) (c : Fin (ι.allNctors s₁)) :
    E[Γ₁.as.ctx] ⊢ mins s₁ c : E.allCaseFnType η ls ps ms s₁ c

structure RecTyping (Γ₁ : CtxCat E ℓ) (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len)
    (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len)
    (is : Fin (ι.allNindices s) → Expr ζ ℓ Γ₁.as.len) (maj : Expr ζ ℓ Γ₁.as.len) : Prop
    extends RecData Γ₁ η ls l ps ms mins where
  index (i : Fin (ι.allNindices s)) : E[Γ₁.as.ctx] ⊢ is i : E.allIndexType η ls s ps is i
  major : E[Γ₁.as.ctx] ⊢ maj : (E.get η).block.sortType η s ls ps is

abbrev CtxCat.recr (hd : RecDecl E η ls l) (s : ι.SortIdx) :
    CtxCat E ℓ :=
  CtxCat.extendTele (CtxCat.nil E ℓ) (E.allRecrTele η s ls l) (hd.block.allRecrTele s)

namespace RecData

theorem subst (h : RecData Γ₁ η ls l ps₁ ms₁ mins₁) (σ : Γ₂.as ⟶ Γ₁.as) :
    RecData Γ₂ η ls l (fun p => (ps₁ p).subst σ.subst) (fun s₁ => (ms₁ s₁).subst σ.subst)
      fun s₁ c₁ => (mins₁ s₁ c₁).subst σ.subst where
  block := h.block
  allowed := h.allowed
  param p := by simpa using (h.param p).substitution σ.typed
  motive s₁ := by simpa using (h.motive s₁).substitution σ.typed
  case s₁ c₁ := by simpa using (h.case s₁ c₁).substitution σ.typed

end RecData

namespace RecTyping

theorem left (hB : InductiveWF E η) (hallowed : (E.get η).block.RecAllowed ls l)
    (hps : ∀ p, E[Γ₁.as.ctx] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hms : ∀ s₁, E[Γ₁.as.ctx] ⊢ ms₁ s₁ ≡ ms₂ s₁ : E.allMotiveType η ls ps₁ l s₁)
    (hmins : ∀ s₁ c₁, E[Γ₁.as.ctx] ⊢ mins₁ s₁ c₁ ≡ mins₂ s₁ c₁ :
      E.allCaseFnType η ls ps₁ ms₁ s₁ c₁)
    (his : ∀ i, E[Γ₁.as.ctx] ⊢ is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i)
    (hmaj : E[Γ₁.as.ctx] ⊢ maj₁ ≡ maj₂ : (E.get η).block.sortType η s ls ps₁ is₁) :
    RecTyping Γ₁ η s ls l ps₁ ms₁ mins₁ is₁ maj₁ where
  block := hB
  allowed := hallowed
  param p := (hps p).left
  motive s₁ := (hms s₁).left
  case s₁ c₁ := (hmins s₁ c₁).left
  index i := (his i).left
  major := hmaj.left

theorem right (hB : InductiveWF E η) (hallowed : (E.get η).block.RecAllowed ls l)
    (hΓ : E[Γ₁.as.ctx] ⊢ ok)
    (hps : ∀ p, E[Γ₁.as.ctx] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hms : ∀ s₁, E[Γ₁.as.ctx] ⊢ ms₁ s₁ ≡ ms₂ s₁ : E.allMotiveType η ls ps₁ l s₁)
    (hmins : ∀ s₁ c₁, E[Γ₁.as.ctx] ⊢ mins₁ s₁ c₁ ≡ mins₂ s₁ c₁ :
      E.allCaseFnType η ls ps₁ ms₁ s₁ c₁)
    (his : ∀ i, E[Γ₁.as.ctx] ⊢ is₁ i ≡ is₂ i : E.allIndexType η ls s ps₁ is₁ i)
    (hmaj : E[Γ₁.as.ctx] ⊢ maj₁ ≡ maj₂ : (E.get η).block.sortType η s ls ps₁ is₁) :
    RecTyping Γ₁ η s ls l ps₂ ms₂ mins₂ is₂ maj₂ where
  block := hB
  allowed := hallowed
  param := (hB.paramType_conv · hps)
  motive s₁ := (hB.allMotiveType_congr s₁ hΓ hps).conv (hms s₁).right
  case s₁ c₁ := hB.allCaseFnType_conv s₁ c₁ hΓ hps hms (hmins s₁ c₁)
  index := (hB.allIndexType_conv s · hps his)
  major := (TypeEq.ofDefEq (hB.sortType_congr s hps his)).conv hmaj.right

theorem iota (hB : InductiveWF E η) (hallowed : (E.get η).block.RecAllowed ls l)
    (hΓ : E[Γ₁.as.ctx] ⊢ ok)
    (hps : ∀ p, E[Γ₁.as.ctx] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p)
    (hms : ∀ s₁, E[Γ₁.as.ctx] ⊢ ms₁ s₁ : E.allMotiveType η ls ps₁ l s₁)
    (hmins : ∀ s₁ c₁, E[Γ₁.as.ctx] ⊢ mins₁ s₁ c₁ : E.allCaseFnType η ls ps₁ ms₁ s₁ c₁)
    (hfds : ∀ f, E[Γ₁.as.ctx] ⊢ fds f :
      ((E.get η).block.ctors s₀ c₀).ordinaryFieldExpr ls ps₁ fds f)
    (hrecFds : ∀ f, E[Γ₁.as.ctx] ⊢ recFds f :
      ((E.get η).block.ctors s₀ c₀).recursiveFieldExpr (E.get η).block η ls ps₁ fds f) :
    RecTyping Γ₁ η (.inl s₀) ls l ps₁ ms₁ mins₁
      (fun i => ((E.get η).block.ctors s₀ c₀).targetIndex ls ps₁ fds i)
      (.ctor η s₀ c₀ ls ps₁ fds recFds) where
  block := hB
  allowed := hallowed
  param := hps
  motive := hms
  case := hmins
  index := (hB.targetIndex s₀ c₀ · (Ctor.forall_ordinarySubst le_rfl hps hfds))
  major :=
    Defeq.ctorDF hps hfds hrecFds
      (hB.ordinaryFieldExpr s₀ c₀ · hps hfds)
      (fun f => (hB.recursiveFieldExpr s₀ c₀ f hΓ hps hfds).choose_spec)
      (.indDF hps (hB.targetIndex s₀ c₀ · (Ctor.forall_ordinarySubst le_rfl hps hfds)))

theorem auxIota (hB : InductiveWF E η) (hallowed : (E.get η).block.RecAllowed ls l)
    (hΓ : E[Γ₁.as.ctx] ⊢ ok)
    (hps : ∀ p, E[Γ₁.as.ctx] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p)
    (hms : ∀ s₁, E[Γ₁.as.ctx] ⊢ ms₁ s₁ : E.allMotiveType η ls ps₁ l s₁)
    (hmins : ∀ s₁ c₁, E[Γ₁.as.ctx] ⊢ mins₁ s₁ c₁ : E.allCaseFnType η ls ps₁ ms₁ s₁ c₁)
    {afds : Fin (ι.auxCtors a ca).ctorNfields → Expr ζ ℓ Γ₁.as.len}
    {arecFds : Fin (ι.auxCtors a ca).ctorNrecFields → Expr ζ ℓ Γ₁.as.len}
    (hfields : ∀ f : Fin (ι.auxCtors a ca).ctorNfields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      E[Γ₁.as.ctx] ⊢ afds f :
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq ca).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps₁) fun previous : Fin f.val =>
            afds (previous.castLE f.isLt.le)))
    (hrecFields : ∀ f : Fin (ι.auxCtors a ca).ctorNrecFields,
      let I := (E.get η).block
      let aux := I.auxSorts a
      let I_a := (E.get aux.head).block
      let c' := ca.cast aux.nctors_eq.symm
      E[Γ₁.as.ctx] ⊢ arecFds f :
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq ca).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps₁)
          (Fin.append (I.auxParams η a ls ps₁) fun g => afds (g.cast (aux.ctorArity_eq ca).1))) :
    RecTyping Γ₁ η (.inr a) ls l ps₁ ms₁ mins₁
      (fun i => E.allTargetIndex η ls ps₁ (.inr a) ca afds i)
      ((E.get η).block.auxCtorTerm η ls ps₁ a ca afds arecFds) := by
  have hB_a := hB.auxInductiveWF a
  let I := (E.get η).block
  let aux := I.auxSorts a
  let c' := ca.cast aux.nctors_eq.symm
  have hauxPs := (hB.auxParams_typed a · hps)
  have hauxOrd := fun f => hfields (Fin.cast (aux.ctorArity_eq ca).1 f)
  have hauxRec := fun f => hrecFields (Fin.cast (aux.ctorArity_eq ca).2 f)
  have his : ∀ i, E[Γ₁.as.ctx] ⊢ E.allTargetIndex η ls ps₁ (.inr a) ca afds i :
      E.allIndexType η ls (.inr a) ps₁ (E.allTargetIndex η ls ps₁ (.inr a) ca afds) i := by
    intro i
    simpa [Env.allTargetIndex, Env.allIndexType] using
      hB_a.targetIndex_congr aux.sort c' (i.cast aux.nindices_eq.symm)
        hauxPs (fun f => by simpa using hauxOrd f)
  have htarget := Defeq.indDF hauxPs fun i => by
    simpa [Env.allTargetIndex, Env.allIndexType] using his (i.cast aux.nindices_eq)
  have hmaj : E[Γ₁.as.ctx] ⊢ I.auxCtorTerm η ls ps₁ a ca afds arecFds :
      I.sortType η (.inr a) ls ps₁ (E.allTargetIndex η ls ps₁ (.inr a) ca afds) := by
    simpa [Inductive.auxCtorTerm, Inductive.sortType, Env.allTargetIndex] using
      Defeq.ctorDF hauxPs (fun f => by simpa using hauxOrd f)
        (fun f => by simpa using hauxRec f)
        (fun f => hB_a.ordinaryFieldExpr aux.sort c' f hauxPs (fun g => by simpa using hauxOrd g))
        (fun f => (hB_a.recursiveFieldExpr aux.sort c' f hΓ hauxPs (fun g => by simpa using hauxOrd g)).choose_spec)
        htarget
  exact {
    block := hB
    allowed := hallowed
    param := hps
    motive := hms
    case := hmins
    index := his
    major := hmaj }

theorem subst (h : RecTyping Γ₁ η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (σ : Γ₂.as ⟶ Γ₁.as) :
    RecTyping Γ₂ η s ls l (fun p => (ps₁ p).subst σ.subst) (fun s₁ => (ms₁ s₁).subst σ.subst)
      (fun s₁ c₁ => (mins₁ s₁ c₁).subst σ.subst) (fun i => (is₁ i).subst σ.subst)
      (maj₁.subst σ.subst) where
  __ := h.toRecData.subst σ
  index i := by simpa using (h.index i).substitution σ.typed
  major := by simpa using h.major.substitution σ.typed

def recrHom (h : RecTyping Γ₁ η s ls l ps₁ ms₁ mins₁ is₁ maj₁) :
    Γ₁.as ⟶ (CtxCat.recr h.toRecDecl s).as :=
  ⟨Inductive.recrSubst ps₁ ms₁ mins₁ is₁ maj₁, by
    simpa [CtxCat.recr, CtxCat.extendTele, CtxCat.nil] using
      E.forall_recrSubst h.param h.motive h.case h.index h.major⟩

theorem generic (hd : RecDecl E η ls l) (s : ι.SortIdx) :
    RecTyping (CtxCat.recr hd s) η s ls l (fun p => .var (RecrBinder.param p).resolve)
      (fun t => .var (RecrBinder.motive t).resolve) (fun t c => .var (RecrBinder.case t c).resolve)
      (fun i => .var (RecrBinder.index i).resolve) (.var RecrBinder.major.resolve) := by
  have ht b := E.allRecrTele_get_subst (s := s) η ls l
    (fun p => .var (RecrBinder.param p).resolve) (fun t => .var (RecrBinder.motive t).resolve)
    (fun t c => .var (RecrBinder.case t c).resolve) (fun i => .var (RecrBinder.index i).resolve)
    (.var RecrBinder.major.resolve) b
  rw [Inductive.recrSubst_vars] at ht
  simp only [Expr.subst_id] at ht
  have hvar (b : RecrBinder ι s) : E[(CtxCat.recr hd s).as.ctx] ⊢ .var b.resolve :
      E.recrBinderType η ls l (fun p => .var (RecrBinder.param p).resolve)
        (fun t => .var (RecrBinder.motive t).resolve) (fun i => .var (RecrBinder.index i).resolve) b := by
    rw [← ht b]
    simpa [CtxCat.recr, CtxCat.extendTele, CtxCat.nil] using (CtxCat.recr hd s).as.wf.var b.resolve
  exact {
    block := hd.block
    allowed := hd.allowed
    param p := hvar (.param p)
    motive t := hvar (.motive t)
    case t c := hvar (.case t c)
    index i := hvar (.index i)
    major := hvar .major }

theorem typed (h : RecTyping Γ₁ η s ls l ps₁ ms₁ mins₁ is₁ maj₁) :
    E[Γ₁.as.ctx] ⊢ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ : Inductive.motiveResult (ms₁ s) is₁ maj₁ :=
  .recrDF h.allowed h.param h.motive h.case h.index h.major
    (h.block.motiveResult_congr s Γ₁.as.wf h.param (h.motive s) h.index h.major)

end RecTyping

structure CtorInstance (Γ₁ : CtxCat E ℓ) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len) where
  fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ Γ₁.as.len
  recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ Γ₁.as.len
  typed : CtorTyping Γ₁ η s c ls ps fds recFds

namespace CtorInstance

def ih (inst : CtorInstance Γ₁ η s₀ c₀ ls ps₁) (l : Level ℓ)
    (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len)
    (f : Fin (ι.ctors s₀ c₀).nrecFields) : Expr ζ ℓ Γ₁.as.len :=
  (E.get η).block.iotaIHs η ls l ps₁ ms mins s₀ c₀ inst.fds inst.recFds f

theorem ih_typed (h : RecData Γ₁ η ls l ps₁ ms₁ mins₁)
    (inst : CtorInstance Γ₁ η s₀ c₀ ls ps₁) (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    E[Γ₁.as.ctx] ⊢ inst.ih l ms₁ mins₁ f :
      ((E.get η).block.ctors s₀ c₀).ihTypeWith η ls ms₁ ps₁ inst.fds inst.recFds f :=
  h.block.recField_iotaIH s₀ c₀ f h.allowed (by simp) Γ₁.as.wf
    h.param h.motive h.case (Ctor.forall_ordinarySubst le_rfl h.param inst.typed.ordinary)
    (inst.typed.recursive f)

noncomputable def ihName (h : RecData Γ₁ η ls l ps₁ ms₁ mins₁)
    (inst : CtorInstance Γ₁ η s₀ c₀ ls ps₁) (f : Fin (ι.ctors s₀ c₀).nrecFields) :
    Tm_ Γ₁ :=
  Tm.label Γ₁.as (inst.ih_typed h f)

end CtorInstance

structure AuxCtorInstance (Γ₁ : CtxCat E ℓ) (η : Head ζ (.inductive ι)) (a : Fin ι.nnested)
    (c : Fin (ι.auxNctors a)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ Γ₁.as.len) where
  fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ Γ₁.as.len
  recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ Γ₁.as.len
  typed :
    let I := (E.get η).block
    let aux := I.auxSorts a
    let c' := c.cast aux.nctors_eq.symm
    let h := aux.ctorArity_eq c
    CtorTyping Γ₁ aux.head aux.sort c' (I.auxLevels a ls) (I.auxParams η a ls ps)
      (fun f => fds (f.cast h.1)) (fun f => recFds (f.cast h.2))

namespace AuxCtorInstance

def toCtorInstance (inst : AuxCtorInstance Γ₁ η a ca ls ps₁) :
    CtorInstance Γ₁ ((E.get η).block.auxSorts a).head ((E.get η).block.auxSorts a).sort
      (ca.cast ((E.get η).block.auxSorts a).nctors_eq.symm)
      ((E.get η).block.auxLevels a ls) ((E.get η).block.auxParams η a ls ps₁) where
  fds f := inst.fds (f.cast (((E.get η).block.auxSorts a).ctorArity_eq ca).1)
  recFds f := inst.recFds (f.cast (((E.get η).block.auxSorts a).ctorArity_eq ca).2)
  typed := inst.typed

def ih (inst : AuxCtorInstance Γ₁ η a ca ls ps₁) (l : Level ℓ)
    (ms : ι.SortIdx → Expr ζ ℓ Γ₁.as.len)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ Γ₁.as.len)
    (f : Fin (ι.auxCtors a ca).nIhs) : Expr ζ ℓ Γ₁.as.len :=
  (E.get η).block.auxIotaIHs η ls l ps₁ ms mins a ca inst.fds inst.recFds f

theorem ih_typed (h : RecData Γ₁ η ls l ps₁ ms₁ mins₁)
    (inst : AuxCtorInstance Γ₁ η a ca ls ps₁) (f : Fin (ι.auxCtors a ca).nIhs) :
    E[Γ₁.as.ctx] ⊢ inst.ih l ms₁ mins₁ f :
      (((E.get η).block.auxSorts a).ctors ca).ihTypeWith η ls ps₁ ms₁ inst.fds inst.recFds f :=
  h.block.auxCtor_iotaIH a ca h.allowed f Γ₁.as.wf h.param h.motive h.case
    (fun g => by simpa [Ctor.ordinaryFieldExpr] using inst.typed.ordinary (g.cast (((E.get η).block.auxSorts a).ctorArity_eq ca).1.symm))
    (fun g => by simpa [Ctor.recursiveFieldExpr] using inst.typed.recursive (g.cast (((E.get η).block.auxSorts a).ctorArity_eq ca).2.symm))

noncomputable def ihName (h : RecData Γ₁ η ls l ps₁ ms₁ mins₁)
    (inst : AuxCtorInstance Γ₁ η a ca ls ps₁) (f : Fin (ι.auxCtors a ca).nIhs) :
    Tm_ Γ₁ :=
  Tm.label Γ₁.as (inst.ih_typed h f)

end AuxCtorInstance

end Metalean.CoherentShape
