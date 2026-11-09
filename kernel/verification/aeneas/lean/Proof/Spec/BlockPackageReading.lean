import Proof.Spec.BlockHoleReading
import Proof.Spec.BlockPackageModel

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (renameLocals LocalSupport Avoids IndependentPositive FamilyApp occurs Local apps
  Checking Opens FullTelescope)

/-! ## Telescope layouts -/

/-- A telescope's locals placed at consecutive levels from `base`. -/
def place (xs : List Local) (base : Nat) : List (Nat × Nat) :=
  (xs.map Local.id).zip (List.range' base xs.length)

theorem lookup_place {xs : List Local} {base : Nat} (nodup : (xs.map Local.id).Nodup) :
    ∀ {i : Nat} {x : Local}, xs[i]? = some x → (place xs base).lookup x.id = some (base + i) := by
  induction xs generalizing base with
  | nil => intro i x h; exact nomatch h
  | cons y ys ih =>
    intro i x h
    simp only [List.map_cons, List.nodup_cons] at nodup
    cases i with
    | zero =>
      obtain rfl := Option.some.inj h
      simp [place, List.range'_succ, List.lookup]
    | succ i =>
      have hx : x ∈ ys := List.mem_of_getElem? h
      have hne : (x.id == y.id) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun heq => nodup.1 (heq ▸ List.mem_map_of_mem hx)
      have := ih (base := base + 1) nodup.2 h
      simp only [place, List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons, List.lookup, hne]
      rw [show base + (i + 1) = base + 1 + i by omega]
      exact this

theorem lookup_append_left {xs ys : List (Nat × Nat)} {i lv : Nat} (h : xs.lookup i = some lv) :
    (xs ++ ys).lookup i = some lv := by
  induction xs with
  | nil => exact nomatch h
  | cons p ps ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    split <;> simp_all

theorem lookup_place_none {xs : List Local} {base i : Nat} (h : i ∉ xs.map Local.id) :
    (place xs base).lookup i = none := by
  induction xs generalizing base with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (i == y.id) = false := by simp [h.1]
    simp only [place, List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons, List.lookup, hne]
    exact ih h.2

theorem lookup_append_right {xs ys : List (Nat × Nat)} {i : Nat} (h : xs.lookup i = none) :
    (xs ++ ys).lookup i = ys.lookup i := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h <;> simp_all

/-! ## Readings -/

/-- The reading of an expression at depth `d`, its locals at the levels `pairs`. -/
noncomputable def readAt (acval : Name → (Name → Nat) → Term) (env : Env) (pairs : List (Nat × Nat)) (d : Nat)
    (e : ConLeche.Expr) (ψ : Name → Nat) : Term :=
  (denote acval env ψ d (renameLocals (levelOf pairs) e)).getD default

/-- The readings of a telescope's local types, each at its own depth. -/
noncomputable def readTele (acval : Name → (Name → Nat) → Term) (env : Env) (pairs : List (Nat × Nat)) :
    Nat → List Local → (Name → Nat) → List Term
  | _, [], _ => []
  | d, x :: xs, ψ => readAt acval env pairs d x.type ψ :: readTele acval env pairs (d + 1) xs ψ

theorem readTele_length {acval : Name → (Name → Nat) → Term} {env : Env} {pairs : List (Nat × Nat)}
    (ψ : Name → Nat) : ∀ (d : Nat) (xs : List Local), (readTele acval env pairs d xs ψ).length = xs.length
  | _, [] => rfl
  | d, _ :: xs => by simp [readTele, readTele_length ψ (d + 1) xs]

theorem readTele_getElem? {acval : Name → (Name → Nat) → Term} {env : Env} {pairs : List (Nat × Nat)}
    (ψ : Name → Nat) : ∀ (d : Nat) (xs : List Local) (i : Nat),
      (readTele acval env pairs d xs ψ)[i]? = xs[i]?.map fun x => readAt acval env pairs (d + i) x.type ψ
  | _, [], _ => rfl
  | d, x :: xs, 0 => by simp [readTele]
  | d, x :: xs, i + 1 => by
    simp only [readTele, List.getElem?_cons_succ]
    rw [readTele_getElem? ψ (d + 1) xs i, show d + 1 + i = d + (i + 1) by omega]

/-! ## Telescope support -/

/-- A phase's conversion arguments mention only locals of its telescope. -/
theorem interpretation_defeq_support {environment : env.Environment} {parameters : List Name}
    {Γ : List Local} {a b : ConLeche.Expr}
    (h : (Checking.interpretation environment parameters).defeq Γ a b) :
    LocalSupport (Γ.map Local.id) a ∧ LocalSupport (Γ.map Local.id) b := by
  obtain ⟨rename, ha, hb, -⟩ := h
  refine ⟨localSupport_of_rename rename.injective ?_, localSupport_of_rename rename.injective ?_⟩
  · simpa [List.map_map, Function.comp_def, Kernel.Proof.Inductive.Local.rename] using ha
  · simpa [List.map_map, Function.comp_def, Kernel.Proof.Inductive.Local.rename] using hb

/-- An opened telescope's locals are fresh and each local type is supported by the locals before it. -/
theorem Opens.support {environment : env.Environment} {parameters : List Name} :
    ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr},
      Opens (Checking.interpretation environment parameters) Γ e xs rest → (Γ.map Local.id).Nodup →
      ((Γ ++ xs).map Local.id).Nodup ∧
        ∀ i x, xs[i]? = some x → LocalSupport ((Γ ++ xs.take i).map Local.id) x.type
  | _, _, _, _, .nil, h => ⟨by simpa using h, fun _ _ hx => nomatch hx⟩
  | Γ, _, x :: xs, _, .cons _ hdef hfresh rest, h => by
    have hnd : ((Γ ++ [x]).map Local.id).Nodup := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.mpr ⟨h, List.nodup_singleton _, by simpa using hfresh⟩
    obtain ⟨hnd', hsup⟩ := Opens.support rest hnd
    refine ⟨by simpa using hnd', fun i y hy => ?_⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hy
      simpa using (interpretation_defeq_support hdef).2
    | succ i =>
      have := hsup i y hy
      simpa using this

/-! ## The package's reading -/

open Kernel.Proof.Inductive (InstalledOrdinaryBlock recursiveLocals arguments FieldsIndependentOfRecursive
  ConstructorView Constructor Former FormerChecked LevelEq)

/-- **(Q/NAT, representation) A phase's syntax reads in the model environment**: every weak-head result and every conversion argument of the phase is readable in `env` and locally closed. The phase's constants are declared in `env` at their universe arity. -/
def PhaseSyntaxReads (env : Env) (J : Checking) : Prop :=
  (∀ Γ e w, J.whnf Γ e w → Readable env w ∧ w.looseBVarsBounded 0 = true) ∧
  (∀ Γ a b, J.defeq Γ a b → Readable env b ∧ b.looseBVarsBounded 0 = true)

variable {W : Nbe.World}

namespace Pkg

variable (b : InstalledOrdinaryBlock W)

/-- The common parameter locals. -/
def params : List Local := b.generation.checked.params

/-- The members' names in mutual order. -/
def names : List Name := b.block.names

/-- Member `c`'s constructors with their opened views, in block order. -/
def ctorsOf (c : Nat) : List (Constructor × ConstructorView) :=
  (b.block.constructors.zip b.generation.checked.views).filter
    (fun p => p.1.parent == (names b).getD c .anonymous)

/-- The phase with the type formers, at the block's universes. -/
def withFormers : Checking := Checking.interpretation b.phases.withFormers b.block.universes

/-- The phase before the block, at the block's universes. -/
def before : Checking := Checking.interpretation b.phases.before b.block.universes

/-- Member `n`'s hole level: after the parameters, in mutual order. -/
def holeLevel (n : Name) : Nat := (params b).length + (names b).idxOf n

/-- The stored layout of a constructor: parameters, then fields. -/
def storedLayout (view : ConstructorView) : List (Nat × Nat) :=
  place (params b) 0 ++ place view.fields (params b).length

/-- The hole layout of a constructor: parameters, then `k` holes, then fields. -/
def holeLayout (view : ConstructorView) : List (Nat × Nat) :=
  place (params b) 0 ++ place view.fields ((params b).length + (names b).length)

end Pkg

/-- **A block reading reads an installed ordinary block**: its members, parameters, result sort and constructors are the package's; its parameter, index and field telescopes and result indices are the package's opened locals read at their levels; and every hole field is a hole reading of the field's independent positivity derivation, with one classification of recursive fields per constructor. -/
structure BlockReadsPackage (b : InstalledOrdinaryBlock W) (acval : Name → (Name → Nat) → Term) (env : Env)
    (r : BlockReading) : Prop where
  memberNames : r.names = Pkg.names b
  paramCount : r.nP = (Pkg.params b).length
  resultSort : r.resSort = b.generation.checked.result
  constructors : ∀ c, r.ctors c = (Pkg.ctorsOf b c).map fun p => (p.1.signature, p.1.nfields)
  paramReadings : ∀ ψ, r.params ψ = readTele acval env (place (Pkg.params b) 0) 0 (Pkg.params b) ψ
  indexReadings : ∀ c, c < (Pkg.names b).length → ∃ (i : Former) (tail : ConLeche.Expr) (idx : List Local) (u : Level),
    b.block.formers[c]? = some i ∧ Opens (Pkg.before b) [] i.signature.type (Pkg.params b) tail ∧
    FullTelescope (Pkg.before b) (Pkg.params b) tail idx (.sort u) ∧ idx.length = i.nindices ∧
    LevelEq u b.generation.checked.result ∧
    ∀ ψ, r.indices c ψ = readTele acval env (place (Pkg.params b) 0 ++ place idx (Pkg.params b).length)
      (Pkg.params b).length idx ψ
  fieldReadings : ∀ c j ctor view, (Pkg.ctorsOf b c)[j]? = some (ctor, view) → ∀ ψ,
    r.fields c j ψ = readTele acval env (Pkg.storedLayout b view) (Pkg.params b).length view.fields ψ ∧
    r.results c j ψ = view.indices.map fun e =>
      readAt acval env (Pkg.storedLayout b view) ((Pkg.params b).length + view.fields.length) e ψ
  holeReadings : ∀ c j ctor view, (Pkg.ctorsOf b c)[j]? = some (ctor, view) →
    ∃ kinds : List Bool, kinds.length = view.fields.length ∧ ∀ ψ,
      (r.holeFields c j ψ).length = view.fields.length ∧
      ∀ i field, view.fields[i]? = some field → ∃ T, (r.holeFields c j ψ)[i]? = some T ∧
        HoleRead (Pkg.withFormers b) (Pkg.names b) b.block.indexCount b.block.levels (arguments (Pkg.params b))
          (recursiveLocals (view.fields.take i) kinds) acval env ψ (Pkg.holeLevel b) (Pkg.holeLayout b view)
          ((Pkg.params b).length + (Pkg.names b).length + i) (Pkg.params b ++ view.fields.take i) field.type
          (kinds.getD i false) T

end Kernel.Proof.ModelConstruction
