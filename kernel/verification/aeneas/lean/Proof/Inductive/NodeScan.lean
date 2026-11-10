import Proof.Inductive.SuppliedUniverseGuard
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-! # Worklist scans over stored syntax

The executable syntax scans pop a handle from a worklist, skip it when it is
already in the seen set, inspect its node and push its children. A completed
scan leaves a certificate: every handle it was asked to examine either passes
the scan's leaf test or is a node whose children were all examined. -/

/-- The seen set of a syntax scan. -/
abbrev ScanSeen := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- A handle recorded in a scan's seen set. -/
def scanMember (seen : ScanSeen) (handle : U32) : Prop := (handle, ()) ∈ seen.map.contents.entries

/-- The child handles a scan pushes for a stored node. -/
def nodeChildren : expr_ast.Node → List U32
  | .App a b | .Lam a b | .Pi a b => [a, b]
  | .Let a v b => [a, v, b]
  | .Proj _ _ a => [a]
  | _ => []

/-- The nodes with children, which a scan descends through. -/
def compoundNode : expr_ast.Node → Prop
  | .App .. | .Lam .. | .Pi .. | .Let .. | .Proj .. => True
  | _ => False

/-- One examined handle: it passes the leaf test, or it is a node the scan descends through whose children are all known. -/
def ScanStep (t : term.Terms) (leaf : U32 → Prop) (descends : expr_ast.Node → Prop) (known : U32 → Prop)
    (handle : U32) : Prop :=
  leaf handle ∨ ∃ node, (arenaData t.scope.nodes)[handle.val]? = some node ∧ descends node ∧
    ∀ child ∈ nodeChildren node, known child

theorem ScanStep.mono {t leaf descends known known' handle}
    (step : ScanStep t leaf descends known handle) (growth : ∀ i, known i → known' i) :
    ScanStep t leaf descends known' handle := by
  rcases step with good | ⟨node, reading, kind, deps⟩
  · exact .inl good
  · exact .inr ⟨node, reading, kind, fun i member => growth i (deps i member)⟩

/-- The certificate of a scan that has completed from the worklist `todo` and seen set `seen`. -/
def ScanCertificate (t : term.Terms) (leaf : U32 → Prop) (descends : expr_ast.Node → Prop)
    (todo : alloc.vec.Vec U32) (seen : ScanSeen) : Prop :=
  ∃ known : U32 → Prop,
    (∀ handle ∈ todo.val, known handle ∨ scanMember seen handle) ∧
    ∀ handle, known handle → ScanStep t leaf descends (fun i => known i ∨ scanMember seen i) handle

theorem scan_insert_members {seen after : ScanSeen} {handle fresh}
    (run : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen handle = ok (fresh, after)) :
    (∀ i, scanMember after i ↔ i = handle ∨ scanMember seen i) ∧ (fresh = false → scanMember seen handle) := by
  classical
  unfold std.collections.hash.set.HashSet.insert at run
  obtain ⟨⟨old, updated⟩, insertion, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have contents := Terms.map_insert_contents Terms.u32_eq_spec insertion
  constructor
  · intro i
    simp only [scanMember, contents, Model.FiniteMap.put, Model.FiniteMap.erase,
      List.mem_cons, Prod.mk.injEq, and_true, List.mem_filter, decide_eq_true_eq]
    tauto
  · intro occupied
    unfold std.collections.hash.map.HashMap.insert at insertion
    rw [Model.search_identity _ Terms.u32_eq_spec] at insertion
    obtain ⟨found, finding, insertion⟩ := bind_eq_ok insertion
    obtain ⟨_, _, insertion⟩ := bind_eq_ok insertion
    cases Result.ok_injective insertion
    cases found with
    | none => simp at occupied
    | some entry =>
      have key := Model.find_key _ _ _ (Result.ok_injective finding)
      have mem := List.mem_of_find?_eq_some (Result.ok_injective finding)
      rcases entry with ⟨i, value⟩
      cases value
      simpa only [scanMember, ← key] using mem

theorem scan_push_data {todo next : alloc.vec.Vec U32} {handle}
    (run : alloc.vec.Vec.push todo handle = ok next) : next.val = todo.val ++ [handle] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run; simp
  · simp at run

/-- The empty seen set of a fresh scan has no members. -/
theorem scan_default_empty {seen : ScanSeen}
    (initial : std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default U32
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok seen) : ∀ i, ¬ scanMember seen i := by
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default at initial
  obtain ⟨memo, creation, initial⟩ := bind_eq_ok initial
  cases Result.ok_injective initial
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at creation
  obtain ⟨builder, _, creation⟩ := bind_eq_ok creation
  cases Result.ok_injective creation
  simp [scanMember, Model.FiniteMap.empty]

/-- A completed scan started from one handle with an empty seen set certifies that handle. -/
theorem ScanCertificate.root {t leaf descends} {todo : alloc.vec.Vec U32} {seen : ScanSeen} {handle : U32}
    (certificate : ScanCertificate t leaf descends todo seen) (empty : ∀ i, ¬ scanMember seen i)
    (start : todo.val = [handle]) :
    ∃ known : U32 → Prop, known handle ∧ ∀ i, known i → ScanStep t leaf descends known i := by
  obtain ⟨known, coverage, steps⟩ := certificate
  refine ⟨known, ?_, fun i included => (steps i included).mono fun j h => h.elim id fun m => (empty j m).elim⟩
  rcases coverage handle (by simp [start]) with h | h
  · exact h
  · exact (empty handle h).elim

end Kernel.Proof.Inductive
