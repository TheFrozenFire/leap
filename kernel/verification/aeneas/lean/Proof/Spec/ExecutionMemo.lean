import Proof.Spec.ExecutionFrames
import Proof.Spec.ExecutionLeaves
import Proof.Nbe.EvalCacheBE

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {source : Reading V}

/-- Evaluation-cache provenance is a transformer for every declaration root.
Its inputs are the replay frame, full capture and source syntax; its result
is the cached value's original dependency-scoped derivation. A memo does not
inherit the dependency cone of the job that populated it. -/
def DependencyEvalEvidence (history : Spec.DeclHistory) (W : World)
    (source : Reading V) (locals : LocalTable) (origin : LocalOrigin)
    (capture : CEnv) (term : U32) (value : CVal) : Prop :=
  ∀ root frame, frame.Current locals → origin.Allows frame →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame frame) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.term term) →
    DependencyDerives history root W source frame (.eval capture term value)

/-- Scoped provenance at a call's checking scope replays at every scope.
Evaluation is unscoped; explicit full checks in its derivation retain their
recorded scope, and the replacement frame supplies its own support. -/
theorem DependencyEvalEvidence.of_atOrigin {history W ghost origin frame capture term value}
    (checked : AtOrigin ghost origin frame (fun replay => ∀ root,
      Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
        (.frame replay) →
      Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
        (.capture capture) →
      Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
        (.term term) →
      DependencyDerives history root W source replay (.eval capture term value))) :
    DependencyEvalEvidence history W source ghost.locals origin capture term value := by
  intro root replay current permitted support captures terms
  have original := checked (replay.rescope frame.params frame.scope) current
    (by cases origin <;> exact permitted) rfl rfl root
    (support.frame_rescope _ _) captures terms
  exact original.unscoped trivial (fun _ _ found => found) support

/-- Restricting a memo to fewer origin-compatible frames preserves provenance. -/
theorem DependencyEvalEvidence.restrict {history W locals origin later capture term value}
    (evidence : DependencyEvalEvidence history W source locals origin capture term value)
    (restriction : origin.Refines later) :
    DependencyEvalEvidence history W source locals later capture term value :=
  fun root frame current permitted => evidence root frame current (restriction frame permitted)

/-- Provenance replays after local-table growth on the same cached value.
New replay locals must be supported; no independent-origin exception is made. -/
theorem DependencyEvalEvidence.grow {history W locals later origin capture term value}
    (evidence : DependencyEvalEvidence history W source locals origin capture term value)
    (growth : LocalTable.Grows locals later) :
    DependencyEvalEvidence history W source later origin capture term value := by
  intro root frame current permitted support captureSupport termSupport
  have extendsFrame : FrameExtends (frame.restrictTo locals) frame := by
    refine ⟨rfl, fun i entry found => ?_⟩
    rw [current]
    exact growth _ _ _ found
  have smallerSupport := support.frame_restrict (smaller := frame.restrictTo locals) rfl extendsFrame.locals
  have checked := evidence root (frame.restrictTo locals) rfl
    (by cases origin <;> exact permitted) smallerSupport captureSupport termSupport
  exact checked.locals_mono extendsFrame support

/-- A normalized-key memo replays at its full source capture. Restriction
supplies support of every stored key cell; observed-cell agreement supplies
the evaluator equality and is not strengthened into restriction. -/
theorem DependencyEvalEvidence.normalized {history W locals origin key capture term value}
    (evidence : DependencyEvalEvidence history W source locals origin key term value)
    (agreement : Agree W term key capture) (restriction : key.Restricts capture) :
    DependencyEvalEvidence history W source locals origin capture term value := by
  intro root frame current permitted support captures terms
  exact (evidence root frame current permitted support
    (captures.capture_restricts restriction) terms).eval_agree agreement captures

/-- Leaf memo evidence needs no additional provenance invariant: every
output subject is already supported by its source, capture or replay frame. -/
theorem dependencyEvalEvidence_leaf {history W locals origin capture term value expression}
    (matching : ReadingMatches W source)
    (reading : Spec.ExprReads source.t source.env source.locals term expression)
    (leaf : ∃ node, W.node term = some node ∧ match node with
      | .Bound _ | .Free _ | .Sort _ | .Const .. | .Nat _ | .Str _ => True
      | _ => False)
    (ordinary : EvalEvidence W locals origin capture term value) :
    DependencyEvalEvidence history W source locals origin capture term value := by
  intro root frame current permitted support captures terms
  exact scoped_eval_leaf matching (ordinary frame current permitted) leaf reading support captures terms

/-- A lambda memo records the actual allocated capture's restriction as well
as observed-cell agreement. Both facts hold for every subsequent root. -/
theorem dependencyEvalEvidence_lambda {history W locals origin capture key term domain body expression}
    (matching : ReadingMatches W source)
    (reading : Spec.ExprReads source.t source.env source.locals term expression)
    (stored : W.node term = some (.Lam domain body))
    (restriction : key.Restricts capture) (agreement : Agree W term capture key) :
    DependencyEvalEvidence history W source locals origin capture term (.lam domain key body) := by
  intro root frame current permitted support captures terms
  exact scoped_lam_of_restriction matching stored reading support captures terms restriction agreement

/-- Pi memo provenance retains the same full capture condition as lambda
allocation; changing the universe assignment does not discard captured cells. -/
theorem dependencyEvalEvidence_pi {history W locals origin capture key term domain body expression}
    (matching : ReadingMatches W source)
    (reading : Spec.ExprReads source.t source.env source.locals term expression)
    (stored : W.node term = some (.Pi domain body))
    (restriction : key.Restricts capture) (agreement : Agree W term capture key) :
    DependencyEvalEvidence history W source locals origin capture term (.pi domain key body) := by
  intro root frame current permitted support captures terms
  exact scoped_pi_of_restriction matching stored reading support captures terms restriction agreement

/-- The evaluation memo's companion invariant retains a root-independent
support transformer for each actual table entry, at the same handle and
origin used by the ordinary evaluator invariant. -/
def EvalSupportCache (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (ghost : Ghost) (store : Rd) : Prop :=
  ∀ key value, TableHas store.s.eval key value →
    ∃ env term capture result,
      key.val = env.val * 2 ^ 32 + term.val ∧ EnvRep store env capture ∧
      ReadsVal store value result ∧
      DependencyEvalEvidence history W source ghost.locals (ghost.handles.env env) capture term result

/-- An empty evaluation table has no support obligations. -/
theorem evalSupportCache_empty {history W ghost store}
    (empty : ∀ key value, ¬ TableHas store.s.eval key value) :
    EvalSupportCache history W source ghost store :=
  fun key value present => (empty key value present).elim

/-- The store's zero-counter consistency establishes the companion invariant
at an empty input boundary, even when a table retains allocated slots. -/
theorem evalSupportCache_zero {history W ghost store}
    (clearable : TableClearable store.s.eval) (zero : store.s.eval.len = 0#usize) :
    EvalSupportCache history W source ghost store :=
  evalSupportCache_empty (clearable zero)

/-- A successful generated clear removes every evaluation provenance
obligation while retaining the table's allocated storage. -/
theorem evalSupportCache_clear {history W ghost} {store : Rd} {updated}
    (clearable : TableClearable store.s.eval)
    (cleared : table.Table.clear nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      store.s.eval = ok updated) :
    EvalSupportCache history W source ghost
      ⟨store.names, { store.s with eval := updated }, store.environment⟩ :=
  evalSupportCache_empty (table_clear_empty clearable cleared)

/-- A successful generated table insertion preserves old memo provenance and
registers the supplied recursive evaluation evidence for the exact new key. -/
theorem EvalSupportCache.setEval {history W ghost store env term key value updated capture result}
    (cache : EvalSupportCache history W source ghost store)
    (inserted : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      store.s.eval key value = ok updated)
    (packed : key.val = env.val * 2 ^ 32 + term.val)
    (captured : EnvRep store env capture) (represented : ReadsVal store value result)
    (evidence : DependencyEvalEvidence history W source ghost.locals
      (ghost.handles.env env) capture term result) :
    EvalSupportCache history W source ghost
      ⟨store.names, { store.s with eval := updated }, store.environment⟩ := by
  have extension := StoreExtends.evalTable store updated
  intro otherKey otherValue present
  rcases table_insert_has inserted present with ⟨rfl, rfl⟩ | previous
  · exact ⟨env, term, capture, result, packed, captured.mono extension,
      represented.mono extension, evidence⟩
  · obtain ⟨env, term, capture, result, packed, captured, represented, evidence⟩ :=
      cache otherKey otherValue previous
    exact ⟨env, term, capture, result, packed, captured.mono extension,
      represented.mono extension, evidence⟩

/-- Memo provenance persists through store and ghost growth when that
operation leaves the evaluation table unchanged. -/
theorem EvalSupportCache.mono {history W ghost later store extended}
    (cache : EvalSupportCache history W source ghost store)
    (storage : StoreExtends store extended) (ghosts : GhostExtends ghost later store)
    (tableSame : extended.s.eval = store.s.eval) :
    EvalSupportCache history W source later extended := by
  intro key value present
  rw [tableSame] at present
  obtain ⟨env, term, capture, result, packed, captured, represented, evidence⟩ := cache key value present
  refine ⟨env, term, capture, result, packed, captured.mono storage, represented.mono storage, ?_⟩
  rw [ghosts.envOrigin captured]
  exact evidence.grow ghosts.locals

/-- A successful lookup selects the cached derivation at the actual key and
value handle. Functional readings identify its capture with the query's;
there is no replacement result code or ghost state. -/
theorem EvalSupportCache.lookup {history W ghost store key value env term capture}
    (cache : EvalSupportCache history W source ghost store)
    (found : table.Table.get nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault store.s.eval key = ok (some value))
    (notEmpty : key ≠ table.EMPTY) (packed : key.val = env.val * 2 ^ 32 + term.val)
    (captured : EnvRep store env capture) :
    ∃ result, ReadsVal store value result ∧
      DependencyEvalEvidence history W source ghost.locals
        (ghost.handles.env env) capture term result := by
  obtain ⟨actualEnv, actualTerm, actualCapture, result, actualKey, actualRead, represented, evidence⟩ :=
    cache key value (table_get_has notEmpty found)
  obtain ⟨rfl, rfl⟩ := pack_inj (packed.symm.trans actualKey)
  cases Reads.functional actualRead captured
  exact ⟨result, represented, evidence⟩

end Kernel.Proof.ModelConstruction
