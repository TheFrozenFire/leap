import Proof.Spec.ExecutionLeafTables
import Proof.Spec.ExecutionTerms

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

universe v
variable {V : Type v} {source : Reading V}

/-- Nonlocal leaf evaluation interns universes and values without writing
the evaluation memo table. Lazy local annotations have a recursive contract. -/
theorem eval_leaf_nonlocal_support_tables {W names self env term out fs}
    (world : StructuralWorldMatches W names self)
    (notLocal : ∀ index, W.node term ≠ some (.Free index))
    (called : Proof.Core.eval_leaf (Proof.Core.body fs) self env term = ok out) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  dsimp only [Proof.Core.eval_leaf, Proof.Core.body] at called
  obtain ⟨view, viewed, called⟩ := bind_eq_ok called
  obtain ⟨node, indexed, called⟩ := bind_eq_ok called
  have actual := world.terms view term node viewed indexed
  cases node with
  | Free index => exact (notLocal index actual).elim
  | «Sort» level =>
    iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨found, _, called⟩ := bind_eq_ok called
    cases found with
    | some handle => cases Result.ok_injective called; rfl
    | none =>
      obtain ⟨⟨_, _⟩, imported, called⟩ := bind_eq_ok called
      obtain ⟨⟨_, _⟩, substituted, called⟩ := bind_eq_ok called
      obtain ⟨⟨_, _⟩, interned, called⟩ := bind_eq_ok called
      have same := (sort_support_tables interned).trans ((substLevel_support_tables substituted).trans
        (importLevel_support_tables _ _ _ _ imported))
      iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
      split at called
      · obtain ⟨_, _, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        exact same
      · cases Result.ok_injective called
        exact same
  | Const nm levels =>
    iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨found, _, called⟩ := bind_eq_ok called
    cases found with
    | some handle => cases Result.ok_injective called; rfl
    | none =>
      obtain ⟨⟨_, _⟩, imported, called⟩ := bind_eq_ok called
      obtain ⟨⟨_, _⟩, substituted, called⟩ := bind_eq_ok called
      obtain ⟨⟨_, _⟩, interned, called⟩ := bind_eq_ok called
      have same := (constant_support_tables interned).trans ((substList_support_tables substituted).trans
        (constLevels_support_tables imported))
      iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
      split at called
      · obtain ⟨_, _, called⟩ := bind_eq_ok called
        obtain ⟨_, _, called⟩ := bind_eq_ok called
        split at called
        · obtain ⟨_, _, called⟩ := bind_eq_ok called
          cases Result.ok_injective called
          exact same
        · cases Result.ok_injective called
          exact same
      · cases Result.ok_injective called
        exact same
  | Nat number | Str text =>
    obtain ⟨⟨_, _⟩, literal, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    exact literal_support_tables literal
  | _ => simp at called

/-- Nonlocal leaves retain the actual ordinary result and add reusable
provenance for every root, using a source reading from the arena invariant. -/
theorem eval_leaf_nonlocal_dependency {history W names ghost frame self env capture term out fs expression}
    (semantics : EvalSemantics W names (Proof.Core.eval_leaf (Proof.Core.body fs)))
    (matching : ReadingMatches W source)
    (invariant : Inv W ghost frame names self)
    (cache : EvalSupportCache history W source ghost (Rd.ofEngine names self))
    (represented : EnvRep (Rd.ofEngine names self) env capture)
    (below : capture.Below frame.depth) (usable : ghost.UsableEnv frame env)
    (termScope : TermScoped W frame.termLocals.length term)
    (reading : Spec.ExprReads source.t source.env source.locals term expression)
    (leaf : ∃ node, W.node term = some node ∧ match node with
      | .Sort _ | .Const .. | .Nat _ | .Str _ => True
      | _ => False)
    (called : Proof.Core.eval_leaf (Proof.Core.body fs) self env term = ok out) :
    DependencyEnginePost history W source names ghost frame self out
      (fun _ => DependencyEvalOut history W source capture term (ghost.termOrigin W frame env term)) := by
  obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
    semantics self env term out called ghost frame capture invariant represented below usable termScope
  have notLocal : ∀ index, W.node term ≠ some (.Free index) := by
    obtain ⟨node, stored, isLeaf⟩ := leaf
    intro index free
    cases stored.symm.trans free
    cases isLeaf
  have sameTables := eval_leaf_nonlocal_support_tables invariant.world notLocal called
  have sameIds : out.2.s.local_ids = self.s.local_ids := congrArg Prod.snd sameTables
  have flow : DependencyFrameFlow history source frame laterFrame :=
    .of_zero_footprint invariant.frame valid.frame frames
      (fun _ _ _ _ _ => by rw [sameIds])
  refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage,
    cache.mono storage.toStoreExtends ghosts (congrArg Prod.fst sameTables), flow,
    fun handle success => ?_⟩
  obtain ⟨result, resultRead, resultBelow, resultOrigin, resultOrdinary⟩ := post handle success
  have evidence := resultOrdinary.evidence trivial
  refine ⟨result, resultRead, resultBelow, resultOrigin, evidence, ?_⟩
  apply dependencyEvalEvidence_leaf matching reading ?_ evidence
  obtain ⟨node, stored, isLeaf⟩ := leaf
  exact ⟨node, stored, by cases node <;> simp_all⟩

/-- All generated leaf branches meet the companion evaluator contract.
Nonlocal interning preserves the table; lazy locals carry provenance from
their recursive annotation evaluation. -/
theorem eval_leaf_dependency_body {history W names fs}
    (semantics : EvalSemantics W names (Proof.Core.eval_leaf (Proof.Core.body fs)))
    (matching : ReadingMatches W source)
    (termsWF : Terms.TermsWF source.t source.env source.locals)
    (localLookup : DependencyLocalSemantics history W source names (Proof.Core.«local» fs)) :
    DependencyEvalSemantics history W source names (Proof.Core.eval_leaf (Proof.Core.body fs)) := by
  intro self env term out called ghost frame capture invariant cache represented below usable termScope
  have expanded := called
  dsimp only [Proof.Core.eval_leaf, Proof.Core.body] at expanded
  obtain ⟨view, viewed, expanded⟩ := bind_eq_ok expanded
  obtain ⟨node, indexed, expanded⟩ := bind_eq_ok expanded
  have stored := invariant.world.terms view term node viewed indexed
  obtain ⟨expression, reading⟩ := world_term_reading matching termsWF stored
  cases node with
  | Free index =>
    obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, laterCache, flow, post⟩ :=
      localLookup self index out expanded ghost frame invariant cache
    have localOrigin : (LocalOrigin.dependent frame.context).Refines (ghost.termOrigin W frame env term) := by
      have origin : termOrigin W frame term = .dependent frame.context := by
        unfold termOrigin
        simp [show HasFree W term from .free stored]
      rw [← origin]
      exact LocalOrigin.Refines.join_right usable (termOrigin_allows W frame term)
    refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, laterCache, flow, fun handle success => ?_⟩
    obtain ⟨result, resultRead, resultBelow, resultOrigin, resultOrdinary⟩ := post handle success
    have ordinary : EvalEvidence W laterGhost.locals (ghost.termOrigin W frame env term) capture term result := by
      apply AtOrigin.evidence (Δ := laterFrame) (f := .eval capture term result) ?_ trivial
      exact (resultOrdinary.restrict localOrigin).mono fun replay ⟨entry, found, equal⟩ =>
        equal ▸ Derives.free stored found
    exact ⟨result, resultRead, fun k _ => resultBelow k trivial, resultOrigin.trans localOrigin, ordinary,
      dependencyEvalEvidence_leaf matching reading ⟨_, stored, trivial⟩ ordinary⟩
  | «Sort» level | Const nm levels | Nat number | Str text =>
    exact eval_leaf_nonlocal_dependency semantics matching invariant cache represented below usable termScope reading
      ⟨_, stored, trivial⟩ called
  | _ => simp at expanded

end Kernel.Proof.ModelConstruction
