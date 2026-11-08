module

public import Proof.Native.Hints
public import ConLeche.Kernel.Level

@[expose] public section

namespace Kernel.Proof.Native

/-- Instantiate the signature of a declaration reading at its universe
arguments. Its parameters are bound by this operation. -/
def instantiateSignature (cv : ConLeche.ConstantVal) (us : List ConLeche.Level) :
    ConLeche.ConstantVal :=
  {cv with levelParams := [], type := cv.type.instantiateLevelParams cv.levelParams us}

/-- Instantiate the type, definition body and recursor rule bodies of a
`Spec.DeclReads` image. Its capability and rule metadata are the fixed values
of that reading, so they have no additional bound universe occurrences. -/
def instantiateReading (ci : ConLeche.ConstantInfo) (us : List ConLeche.Level) :
    ConLeche.ConstantInfo :=
  match ci with
  | .axiomInfo cv => .axiomInfo (instantiateSignature cv us)
  | .thmInfo cv => .thmInfo (instantiateSignature cv us)
  | .defnInfo cv body hint => .defnInfo (instantiateSignature cv us)
      (body.instantiateLevelParams cv.levelParams us) hint
  | .indInfo cv caps => .indInfo (instantiateSignature cv us) caps
  | .ctorInfo cv np nf => .ctorInfo (instantiateSignature cv us) np nf
  | .recInfo cv major rulePrefix rules => .recInfo (instantiateSignature cv us) major rulePrefix
      (rules.map fun rule => {rule with rhs := rule.rhs.instantiateLevelParams cv.levelParams us})

@[simp] theorem instantiateReading_signature (ci : ConLeche.ConstantInfo)
    (us : List ConLeche.Level) :
    (instantiateReading ci us).toConstantVal = instantiateSignature ci.toConstantVal us := by
  cases ci <;> rfl

/-- Equality of `Spec.DeclReads` images up to renaming of universe parameters
and reducibility hints, at each common universe instantiation. The parameter
lists bind their names independently;
their arities, declaration names, types, kinds, bodies and rules agree. -/
def BoundReadingEq (a b : ConLeche.ConstantInfo) : Prop :=
  a.toConstantVal.levelParams.length = b.toConstantVal.levelParams.length ∧
    ∀ us, us.length = a.toConstantVal.levelParams.length →
      ReadingEq (instantiateReading a us) (instantiateReading b us)

theorem BoundReadingEq.refl (a : ConLeche.ConstantInfo) : BoundReadingEq a a :=
  ⟨rfl, fun _ _ => .refl _⟩

theorem BoundReadingEq.symm {a b : ConLeche.ConstantInfo} (h : BoundReadingEq a b) :
    BoundReadingEq b a :=
  ⟨h.1.symm, fun us hu => (h.2 us (hu.trans h.1.symm)).symm⟩

theorem BoundReadingEq.trans {a b c : ConLeche.ConstantInfo}
    (h : BoundReadingEq a b) (h' : BoundReadingEq b c) : BoundReadingEq a c :=
  ⟨h.1.trans h'.1, fun us hu => (h.2 us hu).trans (h'.2 us (hu.trans h.1))⟩

/-- Positional universe binding and hint erasure retain constructor kind and
the constructor's parameter and field counts. -/
theorem BoundReadingEq.constructor {a : ConLeche.ConstantInfo} {cv : ConLeche.ConstantVal}
    {np nf : Nat} (h : BoundReadingEq a (.ctorInfo cv np nf)) :
    ∃ actual, a = .ctorInfo actual np nf := by
  have hi := h.2 (List.replicate a.toConstantVal.levelParams.length .zero) (by simp)
  cases a <;> simp only [ReadingEq, instantiateReading, eraseHint, reduceCtorEq] at hi
  case ctorInfo actual p f =>
    obtain ⟨_, rfl, rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj hi
    exact ⟨actual, rfl⟩

private theorem level_subst_empty (u : ConLeche.Level) :
    ConLeche.Level.subst [] [] u = u := by
  induction u <;> simp_all [ConLeche.Level.subst, ConLeche.Level.subst.go]

private theorem instantiate_empty (e : ConLeche.Expr) :
    e.instantiateLevelParams [] [] = e := by
  have hl : ConLeche.Level.subst [] [] = id := funext level_subst_empty
  induction e <;> simp_all [ConLeche.Expr.instantiateLevelParams, hl]

private theorem instantiateSignature_empty (cv : ConLeche.ConstantVal)
    (hp : cv.levelParams = []) : instantiateSignature cv [] = cv := by
  cases cv
  simp_all [instantiateSignature, instantiate_empty]

private theorem instantiateReading_empty (ci : ConLeche.ConstantInfo)
    (hp : ci.toConstantVal.levelParams = []) : instantiateReading ci [] = ci := by
  cases ci <;> simp only [ConLeche.ConstantInfo.toConstantVal] at hp <;>
    simp [instantiateReading, instantiateSignature_empty _ hp, hp, instantiate_empty]

/-- A bound reading of a parameter-free reference differs only in its
reducibility hint; positional binding introduces no renaming in this case. -/
theorem BoundReadingEq.parameter_free {a b : ConLeche.ConstantInfo}
    (h : BoundReadingEq a b) (hp : b.toConstantVal.levelParams = []) : ReadingEq a b := by
  have ha : a.toConstantVal.levelParams = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [h.1, hp]
    rfl
  have hi := h.2 [] (by rw [ha]; rfl)
  simpa only [instantiateReading_empty a ha, instantiateReading_empty b hp] using hi

/-- The types read identically after positional universe instantiation. -/
theorem BoundReadingEq.type {a b : ConLeche.ConstantInfo} (h : BoundReadingEq a b)
    (us : List ConLeche.Level) (hu : us.length = a.toConstantVal.levelParams.length) :
    a.toConstantVal.type.instantiateLevelParams a.toConstantVal.levelParams us =
      b.toConstantVal.type.instantiateLevelParams b.toConstantVal.levelParams us := by
  have hs := congrArg ConLeche.ConstantVal.type (h.2 us hu).signature
  simpa only [instantiateReading_signature, instantiateSignature] using hs

/-- Definition bodies read identically after positional universe instantiation;
the declaration's reducibility hint has no role in this equality. -/
theorem BoundReadingEq.definition_bodies {a b : ConLeche.ConstantVal}
    {body body' : ConLeche.Expr} {ha hb : ConLeche.ReducibilityHint}
    (h : BoundReadingEq (.defnInfo a body ha) (.defnInfo b body' hb))
    (us : List ConLeche.Level) (hu : us.length = a.levelParams.length) :
    body.instantiateLevelParams a.levelParams us = body'.instantiateLevelParams b.levelParams us :=
  (readingEq_definition _ _ _ _ _ _).mp (h.2 us hu) |>.2

/-- Equality up to hints commutes with instantiation of the reading. -/
theorem ReadingEq.instantiate {a b : ConLeche.ConstantInfo} (h : ReadingEq a b)
    (us : List ConLeche.Level) :
    ReadingEq (instantiateReading a us) (instantiateReading b us) := by
  cases a <;> cases b <;> simp only [ReadingEq, eraseHint] at h ⊢ <;>
    cases h <;> rfl

/-- Reading equality up to hints implies equality with independently bound
universe parameter lists. -/
theorem ReadingEq.bound {a b : ConLeche.ConstantInfo} (h : ReadingEq a b) :
    BoundReadingEq a b :=
  ⟨congrArg (fun cv => cv.levelParams.length) h.signature, fun us _ => h.instantiate us⟩

/-- Instantiating corresponding bound universe parameters yields exactly the
same type, even when their structural names differ. -/
theorem instantiated_parameter_types (u v : ConLeche.Name) (level : ConLeche.Level) :
    ConLeche.Expr.instantiateLevelParams [u] [level] (.sort (.param u)) =
      ConLeche.Expr.instantiateLevelParams [v] [level] (.sort (.param v)) := by
  simp [ConLeche.Expr.instantiateLevelParams, ConLeche.Level.subst, ConLeche.Level.subst.go]

/-- Bound reading equality identifies a renaming of a declaration's universe
parameter, while preserving its instantiated type. -/
theorem boundReadingEq_parameter_names (nm u v : ConLeche.Name) :
    BoundReadingEq (.axiomInfo ⟨nm, [u], .sort (.param u)⟩)
      (.axiomInfo ⟨nm, [v], .sort (.param v)⟩) := by
  refine ⟨rfl, ?_⟩
  intro us hu
  change us.length = 1 at hu
  obtain ⟨level, rfl⟩ := List.length_eq_one_iff.mp hu
  simp only [ReadingEq, eraseHint, instantiateReading, instantiateSignature,
    ConLeche.ConstantInfo.axiomInfo.injEq, ConLeche.ConstantVal.mk.injEq, true_and]
  exact instantiated_parameter_types u v level

end Kernel.Proof.Native
