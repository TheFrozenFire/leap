import Proof.Nbe.StructuralNames
import Proof.Inductive.WorldClosure

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- An occupied node of the frozen world is recovered exactly from an append-only scratch world. -/
theorem WorldExtends.node_source {W W' : World} (growth : WorldExtends W W')
    {e node} (root : (W.node e).isSome) (stored : W'.node e = some node) :
    W.node e = some node := by
  obtain ⟨original, found⟩ := Option.isSome_iff_exists.mp root
  rw [growth.node _ _ found] at stored
  cases stored
  exact found

/-- Avoidance certificates for frozen syntax survive removal of appended scratch terms. -/
theorem WorldExtends.avoids_source {W W' : World} (growth : WorldExtends W W')
    (closed : W.Closed) {e i} (avoid : Avoids W' e i) (root : (W.node e).isSome) : Avoids W e i := by
  induction avoid with
  | bound stored different => exact .bound (growth.node_source root stored) different
  | free stored => exact .free (growth.node_source root stored)
  | sort stored => exact .sort (growth.node_source root stored)
  | const stored => exact .const (growth.node_source root stored)
  | nat stored => exact .nat (growth.node_source root stored)
  | str stored => exact .str (growth.node_source root stored)
  | app stored _ _ ihf iha =>
    have node := growth.node_source root stored
    exact .app node (ihf (closed _ _ node _ (by simp [nodeChildren])))
      (iha (closed _ _ node _ (by simp [nodeChildren])))
  | lam stored _ _ ihd ihb =>
    have node := growth.node_source root stored
    exact .lam node (ihd (closed _ _ node _ (by simp [nodeChildren])))
      (ihb (closed _ _ node _ (by simp [nodeChildren])))
  | pi stored _ _ ihd ihb =>
    have node := growth.node_source root stored
    exact .pi node (ihd (closed _ _ node _ (by simp [nodeChildren])))
      (ihb (closed _ _ node _ (by simp [nodeChildren])))
  | letE stored _ _ _ iht ihv ihb =>
    have node := growth.node_source root stored
    exact .letE node (iht (closed _ _ node _ (by simp [nodeChildren])))
      (ihv (closed _ _ node _ (by simp [nodeChildren])))
      (ihb (closed _ _ node _ (by simp [nodeChildren])))
  | proj stored _ ih =>
    have node := growth.node_source root stored
    exact .proj node (ih (closed _ _ node _ (by simp [nodeChildren])))

/-- A lambda prefix rooted in frozen syntax retains both its prefix and occupied residual body after scratch rewind. -/
theorem WorldExtends.lamsTo_source {W W' : World} (growth : WorldExtends W W')
    (closed : W.Closed) {e k body} (chain : LamsTo W' e k body) (root : (W.node e).isSome) :
    LamsTo W e k body ∧ (W.node body).isSome := by
  induction chain with
  | zero => exact ⟨.zero, root⟩
  | succ stored _ ih =>
    have node := growth.node_source root stored
    obtain ⟨tail, occupied⟩ := ih (closed _ _ node _ (by simp [nodeChildren]))
    exact ⟨.succ node tail, occupied⟩

/-- A Π prefix rooted in frozen syntax retains both its prefix and occupied residual type after scratch rewind. -/
theorem WorldExtends.pisTo_source {W W' : World} (growth : WorldExtends W W')
    (closed : W.Closed) {e k body} (chain : PisTo W' e k body) (root : (W.node e).isSome) :
    PisTo W e k body ∧ (W.node body).isSome := by
  induction chain with
  | zero => exact ⟨.zero, root⟩
  | succ stored _ ih =>
    have node := growth.node_source root stored
    obtain ⟨tail, occupied⟩ := ih (closed _ _ node _ (by simp [nodeChildren]))
    exact ⟨.succ node tail, occupied⟩

/-- Declaration types and definition bodies already belong to their installed world. -/
theorem StructuralWorldMatches.declarationRoots {W names en n di} (world : StructuralWorldMatches W names en)
    (declared : W.decl n = some di) :
    (W.node di.ty).isSome ∧ ∀ value hints, di.kind = .Definition value hints → (W.node value).isSome := by
  obtain ⟨raw, found, info⟩ := world.declLookup declared
  obtain ⟨image, read⟩ := world.installedDecl found
  cases read with
  | decl signature kind =>
    constructor
    · obtain ⟨node, stored, _⟩ := Terms.exprReads_node signature.type
      rw [info.ty]
      exact Inductive.stored_node_in_world world world.installer.choose_spec.lookup.nodeStorage stored
    · intro value hints definition
      rw [← info.kind, definition] at kind
      cases kind with
      | definition body =>
        obtain ⟨node, stored, _⟩ := Terms.exprReads_node body
        exact Inductive.stored_node_in_world world world.installer.choose_spec.lookup.nodeStorage stored

/-- Absent-argument signature bits depend only on installed definition syntax. They survive truncation of a scratch suffix when the frozen declaration world is retained. -/
theorem StructuralWorldMatches.absentArg_source {W W' names en}
    (world : StructuralWorldMatches W names en) (closed : W.Closed) (growth : WorldExtends W W')
    (declarations : W'.decl = W.decl) {n i} (absent : AbsentArg W' n i) : AbsentArg W n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, declared, kind, safe, lams, bound, bodyAvoid,
    pis, node, restAvoid⟩ := absent
  rw [declarations] at declared
  obtain ⟨typeRoot, bodyRoot⟩ := world.declarationRoots declared
  obtain ⟨lams, bodyPresent⟩ := growth.lamsTo_source closed lams (bodyRoot value hints kind)
  obtain ⟨pis, typePresent⟩ := growth.pisTo_source closed pis typeRoot
  have frozenNode := growth.node_source typePresent node
  exact ⟨d, value, hints, k, body, t, dom, rest, declared, kind, safe, lams, bound,
    growth.avoids_source closed bodyAvoid bodyPresent, pis, frozenNode,
    growth.avoids_source closed restAvoid (closed _ _ frozenNode _ (by simp [nodeChildren]))⟩

end Kernel.Proof.Nbe
