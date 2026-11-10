import Proof.Nbe.SignatureRewind
import Proof.Nbe.StoredSyntax
import Proof.Nbe.Support

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Syntax whose children and universe references are already available in the frozen world. Stored declarations have no term-level free locals. -/
inductive FrozenTerm (W : World) : U32 → Prop
  | bound {e i} : W.node e = some (.Bound i) → FrozenTerm W e
  | sort {e j} : W.node e = some (.Sort j) → (W.level j).isSome → FrozenTerm W e
  | const {e n us} : W.node e = some (.Const n us) → (W.args us).isSome → FrozenTerm W e
  | nat {e n} : W.node e = some (.Nat n) → FrozenTerm W e
  | str {e s} : W.node e = some (.Str s) → FrozenTerm W e
  | app {e f a} : W.node e = some (.App f a) → FrozenTerm W f → FrozenTerm W a → FrozenTerm W e
  | lam {e d b} : W.node e = some (.Lam d b) → FrozenTerm W d → FrozenTerm W b → FrozenTerm W e
  | pi {e d b} : W.node e = some (.Pi d b) → FrozenTerm W d → FrozenTerm W b → FrozenTerm W e
  | letE {e t v b} : W.node e = some (.Let t v b) → FrozenTerm W t → FrozenTerm W v → FrozenTerm W b → FrozenTerm W e
  | proj {e n i s} : W.node e = some (.Proj n i s) → FrozenTerm W s → FrozenTerm W e

/-- Supported frozen syntax occupies its expression identity. -/
theorem FrozenTerm.present {W e} (term : FrozenTerm W e) : (W.node e).isSome := by
  cases term <;> apply Option.isSome_iff_exists.mpr <;> exact ⟨_, by assumption⟩

/-- Every occupied child of supported frozen syntax has the same support certificate. -/
theorem FrozenTerm.child {W e node child} (term : FrozenTerm W e)
    (stored : W.node e = some node) (member : child ∈ nodeChildren node) : FrozenTerm W child := by
  cases term with
  | bound node | sort node _ | const node _ | nat node | str node =>
    rw [node] at stored
    cases stored
    simp [nodeChildren] at member
  | app node left right | lam node left right | pi node left right =>
    rw [node] at stored
    cases stored
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> assumption
  | letE node type value body =>
    rw [node] at stored
    cases stored
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> assumption
  | proj node subject =>
    rw [node] at stored
    cases stored
    simp only [nodeChildren, List.mem_singleton] at member
    subst child
    exact subject

private theorem mapM_present {α β} {f : α → Option β} {xs : List α}
    (present : ∀ x ∈ xs, (f x).isSome) : (xs.mapM f).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp (present x (by simp))
    obtain ⟨values, rest⟩ := Option.isSome_iff_exists.mp (ih (fun x hx => present x (by simp [hx])))
    apply Option.isSome_iff_exists.mpr
    exact ⟨value :: values, by simp [List.mapM_cons, found, rest]⟩

/-- Structural universe readings have an interpretation in the matched source world. -/
theorem StructuralWorldMatches.level_present {W names engine j u}
    (matching : StructuralWorldMatches W names engine)
    (reading : LevelReads W.environment.name_keys W.terms.u.levels j u) : (W.level j).isSome := by
  have complete := matching.levelsComplete
  unfold LevelsComplete at complete
  rw [matching.storage] at complete
  cases reading
  all_goals
    obtain ⟨value, _, found⟩ := complete _ _ (by assumption)
    exact Option.isSome_iff_exists.mpr ⟨_, found⟩

/-- Original declaration syntax is supported by its recorded arena and structural world matching. -/
theorem FrozenTerm.of_read {W names engine e expr}
    (matching : StructuralWorldMatches W names engine) (stored : W.SyntaxStored)
    (reading : ExprReads W.terms W.environment noLocals e expr) : FrozenTerm W e := by
  dsimp only [World.SyntaxStored] at stored
  induction reading with
  | bound node => exact .bound (by simpa only [stored] using node)
  | free node absent => cases absent
  | sort node level => exact .sort (by simpa only [stored] using node) (matching.level_present level)
  | const node nmRead levels =>
    apply FrozenTerm.const (by simpa only [stored] using node)
    apply mapM_present
    intro j member
    obtain ⟨u, _, read⟩ := forall₂_mem_left levels member
    exact matching.level_present read
  | app node _ _ ihf iha => exact .app (by simpa only [stored] using node) ihf iha
  | lam node _ _ ihd ihb => exact .lam (by simpa only [stored] using node) ihd ihb
  | pi node _ _ ihd ihb => exact .pi (by simpa only [stored] using node) ihd ihb
  | letE node _ _ _ iht ihv ihb => exact .letE (by simpa only [stored] using node) iht ihv ihb
  | proj node nmRead _ ih => exact .proj (by simpa only [stored] using node) ih
  | nat node read => exact .nat (by simpa only [stored] using node)
  | str node => exact .str (by simpa only [stored] using node)

/-- A universe already interpreted by the source has the same interpretation after restriction. -/
theorem WorldExtends.level_source {W W'} (growth : WorldExtends W W')
    {j u} (present : (W.level j).isSome) (read : W'.level j = some u) : W.level j = some u := by
  obtain ⟨original, found⟩ := Option.isSome_iff_exists.mp present
  rw [growth.level _ _ found] at read
  cases read
  exact found

/-- A supported constant argument vector keeps precisely its source-world levels. -/
theorem WorldExtends.args_source {W W'} (growth : WorldExtends W W')
    {ids us} (present : (W.args ids).isSome) (read : W'.args ids = some us) : W.args ids = some us := by
  obtain ⟨original, found⟩ := Option.isSome_iff_exists.mp present
  have extended := WorldExtends.mapM_mono growth.level found
  change (universeIds ids).mapM W'.level = some us at read
  rw [extended] at read
  cases read
  exact found

/-- Every declaration-owned term is supported by the baseline arena, including definition bodies and recursor right-hand sides. -/
theorem StructuralWorldMatches.frozen_declaration {W names engine n info}
    (matching : StructuralWorldMatches W names engine) (stored : W.SyntaxStored)
    (declared : W.decl n = some info) :
    FrozenTerm W info.ty ∧
      (∀ value hints, info.kind = .Definition value hints → FrozenTerm W value) ∧
      (∀ np ni nm minors rules k parent, info.kind = .Recursor np ni nm minors rules k parent →
        ∀ rule ∈ rules.val, FrozenTerm W rule.rhs) := by
  obtain ⟨raw, found, infoRead⟩ := matching.declLookup declared
  obtain ⟨image, reading⟩ := matching.installedDecl found
  cases reading with
  | decl signature kind =>
    have term {handle expr} (read : ExprReads engine.t engine.env noLocals handle expr) :
        FrozenTerm W handle :=
      FrozenTerm.of_read matching stored (by simpa only [matching.storage, matching.environment] using read)
    refine ⟨?_, ?_, ?_⟩
    · rw [infoRead.ty]
      exact term signature.type
    · intro value hints defined
      rw [← infoRead.kind, defined] at kind
      cases kind with
      | definition body => exact term body
    · intro np ni nm minors rules k parent recursor rule member
      rw [← infoRead.kind, recursor] at kind
      cases kind with
      | recursor rulesRead =>
        obtain ⟨image, _, read⟩ := forall₂_mem_left rulesRead member
        cases read with
        | rule nameRead rhsRead => exact term rhsRead

/-- Frozen variable metadata restricts along with the syntax from which it is computed. -/
theorem WorldExtends.variableMask_source {W W'} (growth : WorldExtends W W')
    (closed : W.Closed) {e mask} (read : VariableMask W' e mask) (present : (W.node e).isSome) :
    VariableMask W e mask := by
  induction read with
  | bound node => exact .bound (growth.node_source present node)
  | free node => exact .free (growth.node_source present node)
  | sort node => exact .sort (growth.node_source present node)
  | const node => exact .const (growth.node_source present node)
  | nat node => exact .nat (growth.node_source present node)
  | str node => exact .str (growth.node_source present node)
  | app node _ _ ihf iha =>
    have source := growth.node_source present node
    exact .app source (ihf (closed _ _ source _ (by simp [nodeChildren])))
      (iha (closed _ _ source _ (by simp [nodeChildren])))
  | lam node _ _ ihd ihb =>
    have source := growth.node_source present node
    exact .lam source (ihd (closed _ _ source _ (by simp [nodeChildren])))
      (ihb (closed _ _ source _ (by simp [nodeChildren])))
  | pi node _ _ ihd ihb =>
    have source := growth.node_source present node
    exact .pi source (ihd (closed _ _ source _ (by simp [nodeChildren])))
      (ihb (closed _ _ source _ (by simp [nodeChildren])))
  | letE node _ _ _ iht ihv ihb =>
    have source := growth.node_source present node
    exact .letE source (iht (closed _ _ source _ (by simp [nodeChildren])))
      (ihv (closed _ _ source _ (by simp [nodeChildren])))
      (ihb (closed _ _ source _ (by simp [nodeChildren])))
  | proj node _ ih =>
    have source := growth.node_source present node
    exact .proj source (ih (closed _ _ source _ (by simp [nodeChildren])))

end Kernel.Proof.Nbe
