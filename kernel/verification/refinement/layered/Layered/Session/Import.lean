import Layered.Session.TermBuilders
import Layered.Nbe.Physical.InvBatchC1
import Layered.Terms.AbstractRange
import Layered.Check.GenerateInner
import Layered.Check.TermsPrivExt

/-!
# The physical core across a diagnostic import

Importing a worker's diagnostic into the owner's terms rebuilds every expression and universe the diagnostic refers to, children before parents, through the owner's ordinary node, constant and level builders, memoizing each source handle's target. Each builder call has children among the target's cells, so the owner's physical core is kept and its old cells stay where they were.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- Every target of a memo table lies below `n`. -/
def MemoBelow (m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (n : Nat) : Prop :=
  ∀ s d, (s, d) ∈ m.contents.entries → d.val < n

theorem MemoBelow.mono {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n n' : Nat} (h : MemoBelow m n) (hn : n ≤ n') : MemoBelow m n' :=
  fun s d hm => Nat.lt_of_lt_of_le (h s d hm) hn

theorem MemoBelow.insert {m m' : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : Nat} {k v : U32} {old : Option U32} (h : MemoBelow m n) (hv : v.val < n)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) : MemoBelow m' n := by
  intro s d hm
  rcases hashmap_insert_mem_u32 hins s d hm with ⟨-, rfl⟩ | hold
  · exact hv
  · exact h s d hold

/-- A memo lookup that returns lies below the memo's bound. -/
theorem MemoBelow.index {m : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : Nat} {k v : U32} (h : MemoBelow m n)
    (hx : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index core.cmp.EqU32
      U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k = Result.ok v) : v.val < n := by
  unfold std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index at hx
  obtain ⟨found, hf, hx⟩ := bind_eq_ok hx
  cases found with
  | none => simp at hx
  | some w =>
    cases Result.ok_injective hx
    exact h k _ (hashmap_get_mem_u32 hf)

/-- The state maintained by the diagnostic importer in its target terms. -/
structure ImportTermsOK (terms : term.Terms) : Prop where
  store : StoreOK terms.u.levels terms.scope
  levels : LevelArenaWF terms.u.levels
  inst : InstOK terms

/-- The target keeps every old cell, and memoized handles are live target handles. -/
structure ImporterOK (entry : term.Terms) (i : error.Importer) : Prop where
  terms : ImportTermsOK i.target
  nodesKept : TermArenasExtend entry.scope i.target.scope
  levelsKept : ArenaExtends entry.u.levels i.target.u.levels
  growth : TermArenaGrowth entry i.target
  mapKept : i.target.u.map.base.flat = entry.u.map.base.flat
  exprs : MemoBelow i.exprs (termLen i.target.scope)
  levels : MemoBelow i.levels (arenaLen i.target.u.levels)

/-- A later importer state: same source, no fewer target cells. -/
structure ImporterGrows (i i' : error.Importer) : Prop where
  source : i'.source = i.source
  nodes : termLen i.target.scope ≤ termLen i'.target.scope
  levels : arenaLen i.target.u.levels ≤ arenaLen i'.target.u.levels

theorem ImporterGrows.refl (i : error.Importer) : ImporterGrows i i := ⟨rfl, le_refl _, le_refl _⟩

theorem ImporterGrows.trans {i₁ i₂ i₃ : error.Importer} (h₁ : ImporterGrows i₁ i₂) (h₂ : ImporterGrows i₂ i₃) :
    ImporterGrows i₁ i₃ :=
  ⟨h₂.source.trans h₁.source, le_trans h₁.nodes h₂.nodes, le_trans h₁.levels h₂.levels⟩

variable {entry : term.Terms}

/-! ### One builder call -/

/-- Building a level into the target and memoizing it keeps the importer invariant. -/
theorem ImporterOK.levelStep (hArc : ArcGetMutLaw) {i : error.Importer} (hi : ImporterOK entry i)
    {node : level_ast.Univ} {out : U32} {u : term.Universes} {l : U32} {old : Option U32}
    {hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hu : term.Universes.level i.target.u node = Result.ok (out, u))
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher i.levels l out = Result.ok (old, hm)) :
    ImporterOK entry { i with target := { i.target with u }, levels := hm } ∧
      ImporterGrows i { i with target := { i.target with u }, levels := hm } := by
  sorry

/-- Building a node with live children into the target and memoizing it keeps the importer invariant. -/
theorem ImporterOK.nodeStep {i : error.Importer} (hi : ImporterOK entry i)
    {node : expr_ast.Node} {out : U32} {t' : term.Terms} {e : U32} {old : Option U32}
    {hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global} {nc : Nat}
    (hlive : NodeHandlesLive nc (arenaLen i.target.u.levels) (termLen i.target.scope) node)
    (hn : term.Terms.node i.target node = Result.ok (out, t'))
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher i.exprs e out = Result.ok (old, hm)) :
    ImporterOK entry { i with target := t', exprs := hm } ∧ ImporterGrows i { i with target := t', exprs := hm } := by
  sorry

/-! ### The universe importer -/

/-- Every returned run of the universe importer keeps the importer invariant. -/
theorem level_loop_ok (hArc : ArcGetMutLaw) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i i' : error.Importer),
      ImporterOK entry i → error.Importer.level_loop ret i = Result.ok i' →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

/-- Importing a universe keeps the importer invariant and returns an occupied target level. -/
theorem importer_level_ok (hArc : ArcGetMutLaw) {i i' : error.Importer} {root out : U32}
    (hi : ImporterOK entry i) (h : error.Importer.level i root = Result.ok (out, i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' ∧ out.val < arenaLen i'.target.u.levels := by
  sorry

/-! ### The expression importer -/

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = Result.ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- The universe arguments built from a slice are canonical: a present vector is nonempty. -/
theorem universe_args_canonical {us : Slice U32} {ua : expr_ast.universe_args.UniverseArgs}
    (h : term.universe_args us = Result.ok ua) : UniverseArgsCanonical ua := by
  intro v hv
  subst hv
  unfold term.universe_args expr_ast.universe_args.UniverseArgs.from_slice at h
  obtain ⟨copied, _, h⟩ := bind_eq_ok h
  unfold expr_ast.universe_args.UniverseArgs.new at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold alloc.vec.Vec.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · cases Result.ok_injective h
  · rename_i hne
    simp only [lift, bind_ok] at h
    cases Result.ok_injective h
    intro hv
    apply hne
    simp_all [alloc.sync.Arc.new]

/-- Importing the universe arguments of a constant keeps the importer invariant and returns occupied target levels. -/
theorem const_levels_loop_ok (hArc : ArcGetMutLaw) (root : U32) (todo : alloc.vec.Vec (U32 × Bool))
    (e : U32) (ready : Bool) (e1 : U32) (ready1 : Bool) (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs)
    (s : Slice U32) (t t1 : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (self : error.Importer) (imported : alloc.vec.Vec U32)
      (self' : error.Importer) (imported' : alloc.vec.Vec U32),
      ImporterOK entry self → (∀ x ∈ imported.val, x.val < arenaLen self.target.u.levels) →
      error.Importer.expr_loop0_loop0 iter self root todo e ready e1 ready1 n n1 us imported s t t1 =
        Result.ok (self', imported') →
      ImporterOK entry self' ∧ ImporterGrows self self' ∧
        ∀ x ∈ imported'.val, x.val < arenaLen self'.target.u.levels := by
  sorry

/-- Every returned run of the expression importer keeps the importer invariant. -/
theorem expr_loop_ok (hArc : ArcGetMutLaw) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i : error.Importer) (root : U32) (t : term.Terms) (i' : error.Importer),
      ImporterOK entry i → error.Importer.expr_loop0 ret i root t = Result.ok i' →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

/-- Importing an expression keeps the importer invariant. -/
theorem importer_expr_ok (hArc : ArcGetMutLaw) {i i' : error.Importer} {root out : U32}
    (hi : ImporterOK entry i) (h : error.Importer.expr i root = Result.ok (out, i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

/-! ### Diagnostics -/

theorem localDeclaration_import_ok (hArc : ArcGetMutLaw) {ld ld' : error.LocalDeclaration} {i i' : error.Importer}
    (hi : ImporterOK entry i) (h : error.LocalDeclaration.import_exprs ld i = Result.ok (ld', i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

theorem localContext_loop0_ok (hArc : ArcGetMutLaw) :
    ∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (i : error.Importer)
      (locals : alloc.vec.Vec error.LocalDeclaration) (i' : error.Importer) (locals' : alloc.vec.Vec error.LocalDeclaration),
      ImporterOK entry i → error.LocalContext.import_exprs_loop0 iter i locals = Result.ok (i', locals') →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

theorem localContext_loop1_ok (hArc : ArcGetMutLaw) :
    ∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (i : error.Importer)
      (bound : alloc.vec.Vec error.LocalDeclaration) (i' : error.Importer) (bound' : alloc.vec.Vec error.LocalDeclaration),
      ImporterOK entry i → error.LocalContext.import_exprs_loop1 iter i bound = Result.ok (i', bound') →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

theorem localContext_import_ok (hArc : ArcGetMutLaw) {lc lc' : error.LocalContext} {i i' : error.Importer}
    (hi : ImporterOK entry i) (h : error.LocalContext.import_exprs lc i = Result.ok (lc', i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

set_option hygiene false in
/-- Peel the importer calls of a sequence, keeping the invariant `hi` and the growth `gacc`. -/
local macro "import_chain" : tactic => `(tactic|
  repeat (
    obtain ⟨⟨_, _⟩, hx, h⟩ := bind_eq_ok h
    first
      | (obtain ⟨hi, g⟩ := importer_expr_ok hArc hi hx; have gacc := gacc.trans g; clear hx g)
      | (obtain ⟨hi, g⟩ := localContext_import_ok hArc hi hx; have gacc := gacc.trans g; clear hx g)))

set_option hygiene false in
local macro "import_close" : tactic => `(tactic| (
  import_chain
  first
    | (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨hi, gacc⟩)
    | (simp at h; done)))

theorem kernelException_import_ok (hArc : ArcGetMutLaw) {ke ke' : error.KernelException} {i i' : error.Importer}
    (hi : ImporterOK entry i) (h : error.KernelException.import_exprs ke i = Result.ok (ke', i')) :
    ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

theorem signatures_import_ok (hArc : ArcGetMutLaw) :
    ∀ (v : alloc.vec.Vec declaration.Signature) (i : error.Importer) (index : Usize)
      (v' : alloc.vec.Vec declaration.Signature) (i' : error.Importer),
      ImporterOK entry i → error.ErrorDiagnostic.import_loop v i index = Result.ok (v', i') →
      ImporterOK entry i' ∧ ImporterGrows i i' := by
  sorry

/-- Importing a diagnostic grows only terms, retaining each node and level already present. -/
theorem import_diag_terms_ok (hArc : ArcGetMutLaw) {e e' : error_ast.Error error.Diagnostic} {t' : term.Terms}
    (hc : ImportTermsOK entry) (h : error.ErrorDiagnostic.import e entry = Result.ok (e', t')) :
    ImportTermsOK t' ∧ TermArenasExtend entry.scope t'.scope ∧ ArenaExtends entry.u.levels t'.u.levels ∧
      TermArenaGrowth entry t' ∧ t'.u.map.base.flat = entry.u.map.base.flat := by
  sorry

theorem InputCore.importDiag (hArc : ArcGetMutLaw) {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {e e' : error_ast.Error error.Diagnostic} {t' : term.Terms}
    (hc : InputCore inp rows k) (h : error.ErrorDiagnostic.import e inp.t = Result.ok (e', t')) :
    InputCore { inp with t := t' } rows k ∧ TermArenasExtend inp.t.scope t'.scope ∧
      ArenaExtends inp.t.u.levels t'.u.levels := by
  sorry

end Layered.Session
