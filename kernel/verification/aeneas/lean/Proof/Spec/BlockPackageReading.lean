import Proof.Spec.BlockHoleReading
import Proof.Spec.BlockPackageModel

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction

universe v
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
      simp [place, List.range'_succ]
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

/-- Member `c`'s constructors with their opened views, in block order; none past the last member. -/
def ctorsOf (c : Nat) : List (Constructor × ConstructorView) :=
  if c < (names b).length then
    (b.block.constructors.zip b.generation.checked.views).filter
      (fun p => p.1.parent == (names b).getD c .anonymous)
  else []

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

/-! ## Package facts -/

theorem shiftQs_add (Q : Nat → Nat → Prop) : ∀ (i m n : Nat), shiftQs i Q (i + m) n ↔ Q m n
  | 0, m, n => by simp [shiftQs]
  | i + 1, m, n => by
    show shiftQ (shiftQs i Q) (i + 1 + m) n ↔ Q m n
    rw [show i + 1 + m = (i + m) + 1 by omega]
    exact shiftQs_add Q i m n

theorem mem_recursiveLocals : ∀ {xs : List Local} {kinds : List Bool} {i : Nat} {x : Local},
    xs[i]? = some x → kinds.getD i false = true → x.id ∈ recursiveLocals xs kinds
  | [], _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, _, hk => by simp at hk
  | y :: ys, k :: ks, 0, x, h, hk => by
    obtain rfl := Option.some.inj h
    simp only [List.getD_cons_zero] at hk
    simp [recursiveLocals, hk]
  | y :: ys, k :: ks, i + 1, x, h, hk => by
    have := mem_recursiveLocals (xs := ys) (kinds := ks) (i := i) h (by simpa using hk)
    simp only [recursiveLocals, List.zip_cons_cons, List.filterMap_cons] at this ⊢
    split <;> simp_all

theorem forall₂_zip_mem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {x y}, (x, y) ∈ xs.zip ys → R x y
  | _, _, .nil, _, _, h => nomatch h
  | _ :: _, _ :: _, .cons hxy rest, x, y, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hxy
    · exact forall₂_zip_mem rest h

theorem find?_name_of_getElem? {formers : List Former} (nodup : (formers.map (·.signature.name)).Nodup) :
    ∀ {t : Nat} {i : Former}, formers[t]? = some i →
      formers.find? (fun f => f.signature.name == i.signature.name) = some i := by
  induction formers with
  | nil => intro t i h; exact nomatch h
  | cons f fs ih =>
    intro t i h
    simp only [List.map_cons, List.nodup_cons] at nodup
    cases t with
    | zero =>
      obtain rfl := Option.some.inj h
      simp
    | succ t =>
      have hi : i ∈ fs := List.mem_of_getElem? h
      have hne : (f.signature.name == i.signature.name) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun heq => nodup.1 (heq ▸ List.mem_map_of_mem hi)
      simp [List.find?, hne, ih nodup.2 h]

theorem indexCount_of_getElem? {block : Kernel.Proof.Inductive.Block}
    (nodup : (block.formers.map (·.signature.name)).Nodup) {t : Nat} {i : Former}
    (h : block.formers[t]? = some i) : block.indexCount i.signature.name = i.nindices := by
  simp [Kernel.Proof.Inductive.Block.indexCount, find?_name_of_getElem? nodup h]

theorem exists_list {α : Type} [Inhabited α] {R : Nat → α → Prop} (n : Nat) (h : ∀ i, i < n → ∃ a, R i a) :
    ∃ xs : List α, xs.length = n ∧ ∀ i, i < n → ∃ a, xs[i]? = some a ∧ R i a := by
  have h' : ∀ i, ∃ a, i < n → R i a := fun i =>
    if hi : i < n then (h i hi).imp fun _ ha _ => ha else ⟨default, fun hi' => absurd hi' hi⟩
  choose f hf using h'
  refine ⟨(List.range n).map f, by simp, fun i hi => ⟨f i, by simp [List.getElem?_range hi], hf i hi⟩⟩

theorem Pkg.ctorsOf_facts {b : InstalledOrdinaryBlock W} {c j : Nat} {ctor : Constructor} {view : ConstructorView}
    (h : (Pkg.ctorsOf b c)[j]? = some (ctor, view)) :
    c < (Pkg.names b).length ∧ ctor.parent = (Pkg.names b).getD c .anonymous ∧
      (ctor, view) ∈ b.block.constructors.zip b.generation.checked.views := by
  unfold Pkg.ctorsOf at h
  split at h
  · rename_i hc
    have hm := List.mem_filter.mp (List.mem_of_getElem? h)
    exact ⟨hc, by simpa using hm.2, hm.1⟩
  · exact nomatch h

/-- The hole layout places a constructor's parameters and earlier fields below the depth, and only an earlier recursive field at a recursive level. -/
theorem holeLayout_facts {P F : List Local} {k i : Nat} {kinds : List Bool}
    (nd : ((P ++ F).map Local.id).Nodup) :
    (∀ x ∈ P ++ F.take i, ∃ lv, (place P 0 ++ place F (P.length + k)).lookup x.id = some lv ∧
      lv < P.length + k + i) ∧
    (∀ x ∈ P ++ F.take i, ∀ lv, (place P 0 ++ place F (P.length + k)).lookup x.id = some lv →
      ((P.length ≤ lv ∧ lv < P.length + k) ∨
        (∃ i', i' < i ∧ lv = P.length + k + i' ∧ kinds.getD i' false = true)) →
      x.id ∈ recursiveLocals (F.take i) kinds) := by
  rw [List.map_append, List.nodup_append] at nd
  obtain ⟨ndP, ndF, disj⟩ := nd
  have hP : ∀ x ∈ P, ∃ p, p < P.length ∧ (place P 0 ++ place F (P.length + k)).lookup x.id = some p := by
    intro x hx
    obtain ⟨p, hp⟩ := List.getElem?_of_mem hx
    exact ⟨p, (List.getElem?_eq_some_iff.mp hp).1, lookup_append_left (by simpa using lookup_place (base := 0) ndP hp)⟩
  have hF : ∀ x ∈ F.take i, ∃ i', i' < i ∧ F[i']? = some x ∧
      (place P 0 ++ place F (P.length + k)).lookup x.id = some (P.length + k + i') := by
    intro x hx
    obtain ⟨i', hi'⟩ := List.getElem?_of_mem hx
    have hlt : i' < i := by
      have := (List.getElem?_eq_some_iff.mp hi').1
      simp at this; omega
    rw [List.getElem?_take, ite_eq_left hlt] at hi'
    have hnot : x.id ∉ P.map Local.id := fun hm => disj _ hm _ (List.mem_map_of_mem (List.mem_of_getElem? hi')) rfl
    exact ⟨i', hlt, hi', by rw [lookup_append_right (lookup_place_none hnot)]; exact lookup_place ndF hi'⟩
  refine ⟨fun x hx => ?_, fun x hx lv hl hS => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, hp, hl⟩ := hP x hx
      exact ⟨p, hl, by omega⟩
    · obtain ⟨i', hi', -, hl⟩ := hF x hx
      exact ⟨_, hl, by omega⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, hp, hl'⟩ := hP x hx
      rw [hl'] at hl
      cases hl
      rcases hS with h | ⟨i', -, h, -⟩ <;> omega
    · obtain ⟨i', hi', hget, hl'⟩ := hF x hx
      rw [hl'] at hl
      cases hl
      rcases hS with h | ⟨i'', hi'', h, hk⟩
      · omega
      · obtain rfl : i' = i'' := by omega
        exact mem_recursiveLocals (by rw [List.getElem?_take, ite_eq_left hi']; exact hget) hk

/-- **Every installed ordinary block has a reading**, at any index-tuple sorts: it reads the package, satisfies the arity facts, and its hole fields are positive, given the fields' independence of earlier recursive fields and readable syntax in the phase with the formers. -/
theorem exists_blockReading (b : InstalledOrdinaryBlock W) {acval : Name → (Name → Nat) → Term} {env : Env}
    (hcl : ∀ n ψ, Term.Closed (acval n ψ)) (independent : FieldsIndependentOfRecursive b)
    (readable : PhaseSyntaxReads env (Pkg.withFormers b)) (indexSort : Nat → (Name → Nat) → Nat) :
    ∃ r : BlockReading, r.indexSort = indexSort ∧ BlockReadsPackage b acval env r ∧ r.Shape ∧
      r.PositiveShape := by
  classical
  have hShape := b.generation.checked.shape
  have hnamesNodup : (b.block.formers.map (·.signature.name)).Nodup := (List.nodup_append.mp hShape.2.1).1
  -- the formers' index telescopes
  have hidx : ∀ c, ∃ idx : List Local, c < (Pkg.names b).length → ∃ (i : Former) (tail : ConLeche.Expr) (u : Level),
      b.block.formers[c]? = some i ∧ Opens (Pkg.before b) [] i.signature.type (Pkg.params b) tail ∧
      FullTelescope (Pkg.before b) (Pkg.params b) tail idx (.sort u) ∧ idx.length = i.nindices ∧
      LevelEq u b.generation.checked.result := by
    intro c
    by_cases hc : c < (Pkg.names b).length
    · have hc' : c < b.block.formers.length := by
        simpa [Pkg.names, Kernel.Proof.Inductive.Block.names] using hc
      obtain ⟨i, hi⟩ : ∃ i, b.block.formers[c]? = some i := ⟨_, List.getElem?_eq_getElem hc'⟩
      obtain ⟨-, tail, idx, u, hop, hfull, hlen, hlev⟩ :=
        b.generation.checked.formers i (List.mem_of_getElem? hi)
      exact ⟨idx, fun _ => ⟨i, tail, u, hi, hop, hfull, hlen, hlev⟩⟩
    · exact ⟨[], fun h => absurd h hc⟩
  choose idxOf hidxOf using hidx
  -- the constructors' telescopes and results
  have hctor : ∀ (c j : Nat) (ctor : Constructor) (view : ConstructorView), (Pkg.ctorsOf b c)[j]? = some (ctor, view) →
      ((Pkg.params b ++ view.fields).map Local.id).Nodup ∧
      FamilyApp (Pkg.names b) b.block.indexCount b.block.levels (arguments (Pkg.params b)) view.result
        ctor.parent view.indices := by
    intro c j ctor view h
    obtain ⟨-, -, hmem⟩ := Pkg.ctorsOf_facts h
    obtain ⟨-, -, ⟨tail, hop, tail', hop', -, -⟩, -, happ, -⟩ :=
      forall₂_zip_mem b.generation.checked.constructors hmem
    have hP := (Opens.support hop (by simp)).1
    exact ⟨(Opens.support hop' (by simpa using hP)).1, happ⟩
  -- the classification of recursive fields
  have hkinds : ∀ (c j : Nat), ∃ kinds : List Bool, ∀ (ctor : Constructor) (view : ConstructorView), (Pkg.ctorsOf b c)[j]? = some (ctor, view) →
      kinds.length = view.fields.length ∧ ∀ i field, view.fields[i]? = some field →
        IndependentPositive (Pkg.withFormers b) (Pkg.names b) b.block.indexCount b.block.levels
          (arguments (Pkg.params b)) (recursiveLocals (view.fields.take i) kinds)
          (Pkg.params b ++ view.fields.take i) field.type (kinds.getD i false) := by
    intro c j
    cases h : (Pkg.ctorsOf b c)[j]? with
    | none => exact ⟨[], fun _ _ h' => nomatch h'⟩
    | some p =>
      obtain ⟨ctor, view⟩ := p
      obtain ⟨-, -, hmem⟩ := Pkg.ctorsOf_facts h
      obtain ⟨kinds, hlen, hk⟩ := independent ctor view hmem
      exact ⟨kinds, fun ctor' view' h' => by
        cases h'; exact ⟨hlen, hk⟩⟩
  choose kindsOf hkindsOf using hkinds
  -- the hole readings
  have hholes : ∀ (c j : Nat) (ψ : Name → Nat), ∃ hs : List Term, ∀ (ctor : Constructor) (view : ConstructorView),
      (Pkg.ctorsOf b c)[j]? = some (ctor, view) → hs.length = view.fields.length ∧
      ∀ i, i < view.fields.length → ∃ T, hs[i]? = some T ∧ ∀ field, view.fields[i]? = some field →
        HoleRead (Pkg.withFormers b) (Pkg.names b) b.block.indexCount b.block.levels (arguments (Pkg.params b))
          (recursiveLocals (view.fields.take i) (kindsOf c j)) acval env ψ (Pkg.holeLevel b)
          (Pkg.holeLayout b view) ((Pkg.params b).length + (Pkg.names b).length + i)
          (Pkg.params b ++ view.fields.take i) field.type ((kindsOf c j).getD i false) T := by
    intro c j ψ
    cases h : (Pkg.ctorsOf b c)[j]? with
    | none => exact ⟨[], fun _ _ h' => nomatch h'⟩
    | some p =>
      obtain ⟨ctor, view⟩ := p
      obtain ⟨nd, -⟩ := hctor c j ctor view h
      obtain ⟨-, hk⟩ := hkindsOf c j ctor view h
      obtain ⟨hs, hlen, hhs⟩ := exists_list (α := Term) (R := fun i T => ∀ field, view.fields[i]? = some field →
          HoleRead (Pkg.withFormers b) (Pkg.names b) b.block.indexCount b.block.levels
            (arguments (Pkg.params b)) (recursiveLocals (view.fields.take i) (kindsOf c j)) acval env ψ
            (Pkg.holeLevel b) (Pkg.holeLayout b view) ((Pkg.params b).length + (Pkg.names b).length + i)
            (Pkg.params b ++ view.fields.take i) field.type ((kindsOf c j).getD i false) T)
        view.fields.length fun i hi => by
          obtain ⟨field, hfield⟩ : ∃ field, view.fields[i]? = some field := ⟨_, List.getElem?_eq_getElem hi⟩
          obtain ⟨T, hT⟩ := HoleRead.exists (acval := acval) (env := env) (φ := ψ) (holeLevel := Pkg.holeLevel b)
            readable.1 (hk i field hfield) (holeLayout_facts (k := (Pkg.names b).length) (kinds := []) nd).1
          exact ⟨T, fun field' hf' => by rw [hfield] at hf'; cases hf'; exact hT⟩
      exact ⟨hs, fun ctor' view' h' => by cases h'; exact ⟨hlen, hhs⟩⟩
  choose holesOf hholesOf using hholes
  let r : BlockReading :=
    { names := Pkg.names b
      nP := (Pkg.params b).length
      resSort := b.generation.checked.result
      isProp := decide (LevelEq b.generation.checked.result .zero)
      large := decide (b.recursorUniverses ≠ b.block.universes)
      nIdxs := b.block.formers.map (·.nindices)
      ctors := fun c => (Pkg.ctorsOf b c).map fun p => (p.1.signature, p.1.nfields)
      params := readTele acval env (place (Pkg.params b) 0) 0 (Pkg.params b)
      indices := fun c => readTele acval env (place (Pkg.params b) 0 ++ place (idxOf c) (Pkg.params b).length)
        (Pkg.params b).length (idxOf c)
      indexSort := indexSort
      fields := fun c j ψ => match (Pkg.ctorsOf b c)[j]? with
        | some (_, view) => readTele acval env (Pkg.storedLayout b view) (Pkg.params b).length view.fields ψ
        | none => []
      results := fun c j ψ => match (Pkg.ctorsOf b c)[j]? with
        | some (_, view) => view.indices.map fun e =>
            readAt acval env (Pkg.storedLayout b view) ((Pkg.params b).length + view.fields.length) e ψ
        | none => []
      holeFields := holesOf }
  have hpair : ∀ (c j : Nat), j < (r.ctors c).length → ∃ (ctor : Constructor) (view : ConstructorView), (Pkg.ctorsOf b c)[j]? = some (ctor, view) := by
    intro c j hj
    have hj' : j < (Pkg.ctorsOf b c).length := by simpa [r] using hj
    exact ⟨_, _, List.getElem?_eq_getElem hj'⟩
  -- the indices' arities
  have hidxLen : ∀ t, t < (Pkg.names b).length → ∀ (i : Former), b.block.formers[t]? = some i →
      ∀ ψ, (r.indices t ψ).length = b.block.indexCount i.signature.name := by
    intro t ht i hi ψ
    obtain ⟨i', tail, u, hi', -, -, hlen, -⟩ := hidxOf t ht
    rw [hi] at hi'
    cases hi'
    show (readTele _ _ _ _ (idxOf t) ψ).length = _
    rw [readTele_length, hlen, indexCount_of_getElem? hnamesNodup hi]
  refine ⟨r, rfl, ?_, ?_, ?_⟩
  · -- the reading reads the package
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun c hc => ?_, fun c j ctor view h ψ => ?_,
      fun c j ctor view h => ?_⟩
    · obtain ⟨i, tail, u, hi, hop, hfull, hlen, hlev⟩ := hidxOf c hc
      exact ⟨i, tail, idxOf c, u, hi, hop, hfull, hlen, hlev, fun _ => rfl⟩
    · simp only [r, h, and_self]
    · obtain ⟨hklen, -⟩ := hkindsOf c j ctor view h
      refine ⟨kindsOf c j, hklen, fun ψ => ⟨(hholesOf c j ψ ctor view h).1, fun i field hf => ?_⟩⟩
      have hi : i < view.fields.length := (List.getElem?_eq_some_iff.mp hf).1
      obtain ⟨T, hT, hread⟩ := (hholesOf c j ψ ctor view h).2 i hi
      exact ⟨T, hT, hread field hf⟩
  · -- the arity facts
    refine ⟨?_, fun ψ => readTele_length ψ 0 _, fun c j ψ hj => ?_, fun c j ψ hj => ?_⟩
    · have := hShape.1
      simpa [r, Pkg.names, Kernel.Proof.Inductive.Block.names, List.length_pos_iff] using this
    · obtain ⟨ctor, view, h⟩ := hpair c j hj
      show (holesOf c j ψ).length = (match (Pkg.ctorsOf b c)[j]? with
        | some (_, view) => readTele acval env (Pkg.storedLayout b view) (Pkg.params b).length view.fields ψ
        | none => []).length
      rw [h, (hholesOf c j ψ ctor view h).1, readTele_length]
    · obtain ⟨ctor, view, h⟩ := hpair c j hj
      obtain ⟨hc, hparent, -⟩ := Pkg.ctorsOf_facts h
      obtain ⟨-, happ⟩ := hctor c j ctor view h
      have hc' : c < b.block.formers.length := by
        simpa [Pkg.names, Kernel.Proof.Inductive.Block.names] using hc
      obtain ⟨i, hi⟩ : ∃ i, b.block.formers[c]? = some i := ⟨_, List.getElem?_eq_getElem hc'⟩
      have hname : ctor.parent = i.signature.name := by
        rw [hparent]
        simp [Pkg.names, Kernel.Proof.Inductive.Block.names, List.getD_eq_getElem?_getD, hi]
      show (match (Pkg.ctorsOf b c)[j]? with
        | some (_, view) => view.indices.map fun e =>
            readAt acval env (Pkg.storedLayout b view) ((Pkg.params b).length + view.fields.length) e ψ
        | none => []).length = _
      rw [h, List.length_map, happ.2.1, hidxLen c hc i hi ψ, hname]
  · -- the hole fields are positive
    refine ⟨kindsOf, fun ψ c hc j hj i F hF => ?_⟩
    obtain ⟨ctor, view, h⟩ := hpair c j hj
    obtain ⟨nd, -⟩ := hctor c j ctor view h
    have hlenH := (hholesOf c j ψ ctor view h).1
    have hi : i < view.fields.length := by
      rw [← hlenH]; exact (List.getElem?_eq_some_iff.mp hF).1
    obtain ⟨T, hT, hread⟩ := (hholesOf c j ψ ctor view h).2 i hi
    have hTF : T = F := Option.some.inj (hT.symm.trans hF)
    subst hTF
    obtain ⟨field, hfield⟩ : ∃ field, view.fields[i]? = some field := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨hlook, havoid⟩ := holeLayout_facts (k := (Pkg.names b).length) (i := i) (kinds := kindsOf c j) nd
    have hshape := (hread field hfield).shape hcl (S := fun lv =>
        ((Pkg.params b).length ≤ lv ∧ lv < (Pkg.params b).length + (Pkg.names b).length) ∨
        (∃ i', i' < i ∧ lv = (Pkg.params b).length + (Pkg.names b).length + i' ∧ (kindsOf c j).getD i' false = true))
      hlook havoid (fun lv hlv => by rcases hlv with ⟨-, h⟩ | ⟨i', hi', rfl, -⟩ <;> omega)
      (P := unreadAt (Pkg.names b).length (kindsOf c j) i) (fun p hp => by
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        · exact ⟨by omega, Or.inr ⟨i - 1 - p, by omega, by omega, h2⟩⟩)
      (Q := shiftQs i (r.memberHoles ψ)) (fun n hn => by
        have ht : (Pkg.names b).idxOf n < (Pkg.names b).length := List.idxOf_lt_length_of_mem hn
        refine ⟨by simp only [Pkg.holeLevel]; omega, ?_⟩
        rw [show (Pkg.params b).length + (Pkg.names b).length + i - 1 - Pkg.holeLevel b n
            = i + ((Pkg.names b).length - 1 - (Pkg.names b).idxOf n) by simp only [Pkg.holeLevel]; omega,
          shiftQs_add]
        refine ⟨(Pkg.names b).idxOf n, ht, rfl, ?_⟩
        have ht' : (Pkg.names b).idxOf n < b.block.formers.length := by
          simpa [Pkg.names, Kernel.Proof.Inductive.Block.names] using ht
        have h1 : (Pkg.names b)[(Pkg.names b).idxOf n]? = some n :=
          by rw [List.getElem?_eq_getElem ht, List.getElem_idxOf]
        generalize (Pkg.names b).idxOf n = t at ht ht' h1 ⊢
        obtain ⟨f, hf⟩ : ∃ f, b.block.formers[t]? = some f := ⟨_, List.getElem?_eq_getElem ht'⟩
        have hfn : f.signature.name = n := by
          rw [show Pkg.names b = b.block.formers.map (·.signature.name) from rfl, List.getElem?_map, hf] at h1
          exact Option.some.inj h1
        rw [hidxLen _ ht f hf ψ, hfn])
    unfold FieldShape
    cases hk : (kindsOf c j).getD i false
    · exact hshape.2 hk
    · exact hshape.1 hk

/-- **The block model of an installed ordinary block.** At any index-tuple sorts the block has a reading of its package; given its leaves and the named semantic premises at that reading, the eleven least-fixed-point laws hold. -/
theorem blockModelAtValuation_of_package {V : Type v} [SetTheory V] (b : InstalledOrdinaryBlock W)
    {acval : Name → (Name → Nat) → Term} {env : Env} (hcl : ∀ n ψ, Term.Closed (acval n ψ))
    (cval : Name → (Name → Nat) → V) (agrees : ∀ n φ ρ, cval n φ = interp V ρ (acval n φ))
    (independent : FieldsIndependentOfRecursive b) (readable : PhaseSyntaxReads env (Pkg.withFormers b))
    (indexSort : Nat → (Name → Nat) → Nat) :
    ∃ r : BlockReading, r.indexSort = indexSort ∧ BlockReadsPackage b acval env r ∧
      ((∀ c, c < r.names.length → ∀ ψ : Name → Nat,
          acval (r.names.getD c .anonymous) ψ = r.memberLeaf (V := V) c ψ) →
        (∀ c, c < r.names.length → ∀ (j : Nat) (cA : ConstantVal × Nat),
          (r.ctors c)[j]? = some cA → ∀ ψ : Name → Nat, acval cA.1.name ψ = r.constructorLeaf (V := V) c j ψ) →
        r.IndexTelescopesGraded (V := V) → r.HoleFieldsGraded (V := V) → r.StoredFieldsGraded (V := V) →
        r.ResultIndicesFit (V := V) → r.FieldOverride (V := V) →
        BlockModelAtValuation cval r.names (r.data (V := V))) := by
  obtain ⟨r, hsort, hreads, shape, positive⟩ := exists_blockReading b hcl independent readable indexSort
  exact ⟨r, hsort, hreads, fun memberLeaves constructorLeaves indexGraded holeGraded storedGraded resultFit
    override => r.blockModelAtValuation_of_reading shape acval cval agrees memberLeaves constructorLeaves
      indexGraded holeGraded storedGraded resultFit override positive⟩

end Kernel.Proof.ModelConstruction
