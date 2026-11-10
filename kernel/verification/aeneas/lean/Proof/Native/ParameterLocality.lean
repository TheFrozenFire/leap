import Proof.Native.ParameterSemantics
import Proof.Nbe.SemanticReading

open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Native

open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The source environment's parameter dependence law supplies the semantic
model-construction locality field under explicit agreement of the interpreted constant leaves. -/
theorem cvalParameterLocality_of_conLeche {R : Reading V}
    (m : ConLeche.Model.EnvModel V R.image) (ρ : Nat → V)
    (hcval : ∀ n φ, R.cval n φ = Semantics.interp V ρ (m.acval n φ)) :
    (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ) := by
  intro n ci hf φ ψ hp
  rw [hcval, hcval, m.acval_params n ci hf φ ψ hp]

/-- A parameter-free constant's exact denotation is its constant valuation at
the ambient assignment. -/
theorem denotes_parameter_free_const {R : Reading V} {n : Name} {ci : ConstantInfo}
    (hf : R.image.find? n = some ci) (hp : ci.toConstantVal.levelParams = [])
    (φ : Assign) (ρ : Nat → V) :
    Denotes R.cval R.image φ ρ (.const n []) (R.cval n φ) := by
  have h : Denotes R.cval R.image φ ρ (.const n [])
      (R.cval n (Level.substFn φ ci.toConstantVal.levelParams [])) :=
    .const hf (by simp [hp])
  simpa only [hp, Level.substFn] using h

/-- A general crossing from instantiated syntax to its positional assignment
must preserve parameter-free constant meanings under that assignment change.
`ConstDen`'s use of `Level.substFn` alone does not supply this property. -/
theorem instantiation_crossing_requires_locality {R : Reading V} {n : Name} {ci : ConstantInfo}
    (hf : R.image.find? n = some ci) (hp : ci.toConstantVal.levelParams = [])
    (hcross : ∀ (φ : Assign) (ps : List Name) (us : List Level) (ρ : Nat → V) e x,
      Denotes R.cval R.image (Level.substFn φ ps us) ρ e x →
      Denotes R.cval R.image φ ρ (e.instantiateLevelParams ps us) x)
    (φ : Assign) (ps : List Name) (us : List Level) :
    R.cval n (Level.substFn φ ps us) = R.cval n φ := by
  have hx := denotes_parameter_free_const hf hp (Level.substFn φ ps us) (fun _ => pt)
  have hy := hcross φ ps us (fun _ => pt) (.const n []) _ hx
  exact Denotes_functional hy (denotes_parameter_free_const hf hp φ (fun _ => pt))


private theorem instantiate_natCtor (ps : List Name) (us : List Level) (n : Nat) :
    (natLitToConstructor n).instantiateLevelParams ps us = natLitToConstructor n := by
  cases n <;> rfl

private theorem instantiate_strCtor (ps : List Name) (us : List Level) (s : String) :
    (strLitToConstructor s).instantiateLevelParams ps us = strLitToConstructor s := by
  unfold strLitToConstructor
  simp only [Expr.instantiateLevelParams, List.map_nil]
  congr 1
  induction s.toList with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldr_cons, Expr.instantiateLevelParams, List.map_cons, List.map_nil,
      Level.subst, ih]

/-- Exact denotation crosses universe instantiation at the positional
assignment. Constant leaves use their declaration's parameter-locality law;
literals use their fixed constructor forms. -/
theorem denotes_instantiateLevelParams {R : Reading V} (hl : (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ))
    (φ : Assign) (ps : List Name) (us : List Level) {ρ : Nat → V} {e : Expr} {x : V}
    (h : Denotes R.cval R.image (Level.substFn φ ps us) ρ e x) :
    Denotes R.cval R.image φ ρ (e.instantiateLevelParams ps us) x := by
  induction h with
  | bvar => exact .bvar
  | @sort ρ u => simpa only [Expr.instantiateLevelParams, Level.eval_subst] using
      (Denotes.sort (cval := R.cval) (env := R.image) (φ := φ) (ρ := ρ)
        (u := Level.subst ps us u))
  | @const ρ n vs ci hf hlen =>
    have he := hl n ci hf
      (Level.substFn φ ci.toConstantVal.levelParams (vs.map (Level.subst ps us)))
      (Level.substFn (Level.substFn φ ps us) ci.toConstantVal.levelParams vs)
      (fun p hp => Level.substFn_map_subst hlen hp)
    simpa only [Expr.instantiateLevelParams, he] using
      (Denotes.const (cval := R.cval) (φ := φ) (ρ := ρ) (us := vs.map (Level.subst ps us))
        hf (by simpa using hlen))
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihF => exact .lam ihA ihF
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | letE _ _ ihv ihb => exact .letE ihv ihb
  | proj_table ht _ ih => exact .proj_table ht ih
  | natLit _ ih => exact .natLit (by simpa only [instantiate_natCtor] using ih)
  | strLit _ ih => exact .strLit (by simpa only [instantiate_strCtor] using ih)

/-- Exact denotation also crosses positional universe instantiation in the
reverse direction under the model construction's parameter-locality field. -/
theorem denotes_of_instantiateLevelParams {R : Reading V} (hl : (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ))
    (φ : Assign) (ps : List Name) (us : List Level) {ρ : Nat → V} {e : Expr} {x : V}
    (h : Denotes R.cval R.image φ ρ (e.instantiateLevelParams ps us) x) :
    Denotes R.cval R.image (Level.substFn φ ps us) ρ e x := by
  generalize he : e.instantiateLevelParams ps us = t at h
  induction h generalizing e with
  | bvar => cases e <;> cases he; exact .bvar
  | @sort ρ u =>
    cases e <;> cases he
    rw [Level.eval_subst]
    exact .sort
  | @const ρ n vs ci hf hlen =>
    cases e <;> cases he
    rename_i ws
    have heq := hl n ci hf
      (Level.substFn φ ci.toConstantVal.levelParams (ws.map (Level.subst ps us)))
      (Level.substFn (Level.substFn φ ps us) ci.toConstantVal.levelParams ws)
      (fun p hp => Level.substFn_map_subst (by simpa using hlen) hp)
    rw [heq]
    exact .const hf (by simpa using hlen)
  | app _ _ ihf iha =>
    cases e <;> cases he
    exact .app (ihf rfl) (iha rfl)
  | lam _ _ ihA ihF =>
    cases e <;> cases he
    exact .lam (ihA rfl) (fun x hx => ihF x hx rfl)
  | pi _ _ ihA ihB =>
    cases e <;> cases he
    exact .pi (ihA rfl) (fun x hx => ihB x hx rfl)
  | letE _ _ ihv ihb =>
    cases e <;> cases he
    exact .letE (ihv rfl) (ihb rfl)
  | proj_table ht _ ih =>
    cases e <;> cases he
    exact .proj_table ht (ih rfl)
  | @natLit ρ n X _ ih =>
    cases e <;> cases he
    exact .natLit (ih (instantiate_natCtor ps us n))
  | @strLit ρ s X _ ih =>
    cases e <;> cases he
    exact .strLit (ih (instantiate_strCtor ps us s))

/-- Universe instantiation preserves and reflects exact denotation at the
positional assignment supplied by the declaration's parameter list. -/
theorem denotes_instantiateLevelParams_iff {R : Reading V} (hl : (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ))
    (φ : Assign) (ps : List Name) (us : List Level) (ρ : Nat → V) (e : Expr) (x : V) :
    Denotes R.cval R.image φ ρ (e.instantiateLevelParams ps us) x ↔
      Denotes R.cval R.image (Level.substFn φ ps us) ρ e x :=
  ⟨denotes_of_instantiateLevelParams hl φ ps us, denotes_instantiateLevelParams hl φ ps us⟩

/-- Bound reading equality transports type denotation, including its
existence, with each declaration's own positional assignment. -/
theorem BoundReadingEq.denotes_type_iff {R : Reading V} (hl : (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ))
    {a b : ConstantInfo} (h : BoundReadingEq a b) (us : List Level)
    (hu : us.length = a.toConstantVal.levelParams.length) (φ : Assign) (ρ : Nat → V) (x : V) :
    Denotes R.cval R.image (Level.substFn φ a.toConstantVal.levelParams us)
      ρ a.toConstantVal.type x ↔
    Denotes R.cval R.image (Level.substFn φ b.toConstantVal.levelParams us)
      ρ b.toConstantVal.type x := by
  rw [← denotes_instantiateLevelParams_iff hl, ← denotes_instantiateLevelParams_iff hl,
    h.type us hu]

/-- Bound reading equality transports definition-body denotation, including
its existence, independently of reducibility hints and bound parameter names. -/
theorem BoundReadingEq.denotes_definition_iff {R : Reading V} (hl : (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ))
    {a b : ConstantVal} {body body' : Expr} {ha hb : ReducibilityHint}
    (h : BoundReadingEq (.defnInfo a body ha) (.defnInfo b body' hb)) (us : List Level)
    (hu : us.length = a.levelParams.length) (φ : Assign) (ρ : Nat → V) (x : V) :
    Denotes R.cval R.image (Level.substFn φ a.levelParams us) ρ body x ↔
      Denotes R.cval R.image (Level.substFn φ b.levelParams us) ρ body' x := by
  rw [← denotes_instantiateLevelParams_iff hl, ← denotes_instantiateLevelParams_iff hl,
    h.definition_bodies us hu]

/-- Bound-equivalent types have equal exact denotations at their respective
positional assignments. Universe parameter names and reducibility hints do
not enter the equality. -/
theorem boundReadingEq_type_denotations {R : Reading V} (hl : (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ))
    {a b : ConstantInfo} (h : BoundReadingEq a b) (us : List Level)
    (hu : us.length = a.toConstantVal.levelParams.length) (φ : Assign) (ρ : Nat → V) {X Y : V}
    (hX : Denotes R.cval R.image (Level.substFn φ a.toConstantVal.levelParams us)
      ρ a.toConstantVal.type X)
    (hY : Denotes R.cval R.image (Level.substFn φ b.toConstantVal.levelParams us)
      ρ b.toConstantVal.type Y) : X = Y := by
  have hx := denotes_instantiateLevelParams hl φ _ us hX
  have hy := denotes_instantiateLevelParams hl φ _ us hY
  rw [h.type us hu] at hx
  exact Denotes_functional hx hy

/-- Bound-equivalent definition bodies have equal exact denotations at the
assignments their own parameter lists induce by position. -/
theorem boundReadingEq_definition_denotations {R : Reading V} (hl : (∀ n ci, R.image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → R.cval n φ = R.cval n ψ))
    {a b : ConstantVal} {body body' : Expr} {ha hb : ReducibilityHint}
    (h : BoundReadingEq (.defnInfo a body ha) (.defnInfo b body' hb)) (us : List Level)
    (hu : us.length = a.levelParams.length) (φ : Assign) (ρ : Nat → V) {X Y : V}
    (hX : Denotes R.cval R.image (Level.substFn φ a.levelParams us) ρ body X)
    (hY : Denotes R.cval R.image (Level.substFn φ b.levelParams us) ρ body' Y) : X = Y := by
  have hx := denotes_instantiateLevelParams hl φ _ us hX
  have hy := denotes_instantiateLevelParams hl φ _ us hY
  rw [h.definition_bodies us hu] at hx
  exact Denotes_functional hx hy

end Kernel.Proof.Native
