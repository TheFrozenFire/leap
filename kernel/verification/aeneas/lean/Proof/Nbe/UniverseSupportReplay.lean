import Proof.Nbe.UniverseSupport
import Proof.Nbe.SignatureRewind
import Proof.Nbe.TermRoots
import Proof.Nbe.TermMetadataBE
import Proof.Nbe.ImportLevelPrimitiveBE

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- Universe leaves in an occupied source term come from its source world when every source universe reference has a reading. -/
theorem WorldExtends.universeLeaf_source {W W'} (growth : WorldExtends W W') (closed : W.Closed)
    (sorts : ∀ e j, W.node e = some (.Sort j) → (W.level j).isSome)
    (constants : ∀ e n us, W.node e = some (.Const n us) → (W.args us).isSome)
    {term level} (leaf : UniverseLeaf W' term level) (root : (W.node term).isSome) :
    UniverseLeaf W term level := by
  induction leaf with
  | sort node stored =>
    have node := growth.node_source root node
    obtain ⟨u, source⟩ := Option.isSome_iff_exists.mp (sorts _ _ node)
    have same := (growth.level _ _ source).symm.trans stored
    cases same
    exact .sort node source
  | constant node args member =>
    have node := growth.node_source root node
    obtain ⟨us, source⟩ := Option.isSome_iff_exists.mp (constants _ _ _ node)
    have same := (growth.args source).symm.trans args
    cases same
    exact .constant node source member
  | appFunction node leaf ih =>
    have node := growth.node_source root node
    exact .appFunction node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | appArgument node leaf ih =>
    have node := growth.node_source root node
    exact .appArgument node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | lamDomain node leaf ih =>
    have node := growth.node_source root node
    exact .lamDomain node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | lamBody node leaf ih =>
    have node := growth.node_source root node
    exact .lamBody node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | piDomain node leaf ih =>
    have node := growth.node_source root node
    exact .piDomain node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | piBody node leaf ih =>
    have node := growth.node_source root node
    exact .piBody node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | letType node leaf ih =>
    have node := growth.node_source root node
    exact .letType node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | letValue node leaf ih =>
    have node := growth.node_source root node
    exact .letValue node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | letBody node leaf ih =>
    have node := growth.node_source root node
    exact .letBody node (ih (closed _ _ node _ (by simp [nodeChildren])))
  | projection node leaf ih =>
    have node := growth.node_source root node
    exact .projection node (ih (closed _ _ node _ (by simp [nodeChildren])))

/-- Appending readable syntax retains the universe and local support of every occupied source template. -/
theorem UniverseTemplateSupport.replay {W W' parameters term}
    (supported : UniverseTemplateSupport W parameters term) (growth : WorldExtends W W')
    (closed : W.Closed) (root : (W.node term).isSome)
    (sorts : ∀ e j, W.node e = some (.Sort j) → (W.level j).isSome)
    (constants : ∀ e n us, W.node e = some (.Const n us) → (W.args us).isSome) :
    UniverseTemplateSupport W' parameters term :=
  ⟨supported.1.replay growth closed root, fun level leaf =>
    supported.2 level (growth.universeLeaf_source closed sorts constants leaf root)⟩

/-- Every universe reference of an occupied evaluator node has a source-world reading. -/
theorem Inv.universeReferences {W G Δ names engine} (inv : Inv W G Δ names engine) :
    (∀ e j, W.node e = some (.Sort j) → (W.level j).isSome) ∧
    (∀ e n us, W.node e = some (.Const n us) → (W.args us).isSome) := by
  have read : ∀ e node, W.node e = some node → ∃ expression,
      ExprReads engine.t engine.env inv.termStore.choose e expression :=
    fun e node found => inv.termStore.choose_spec.1.reads e node
      (inv.termStore.choose_spec.2.2.2.1 e node found)
  constructor
  · intro e j found
    obtain ⟨expression, reading⟩ := read e _ found
    obtain ⟨node, stored, shape⟩ := Terms.exprReads_node reading
    cases Option.some.inj ((inv.worldNode stored).symm.trans found)
    cases shape with
    | sort level =>
      rw [← inv.world.nameKeys] at level
      rw [inv.world.level_of_read level]
      rfl
  · intro e n us found
    obtain ⟨expression, reading⟩ := read e _ found
    obtain ⟨node, stored, shape⟩ := Terms.exprReads_node reading
    cases Option.some.inj ((inv.worldNode stored).symm.trans found)
    cases shape with
    | @const _ _ _ levels nameRead arguments =>
      have all : (universeIds us).mapM W.level = some (levels.map (fun level assignment => level.eval assignment)) := by
        clear reading
        generalize universeIds us = ids at arguments ⊢
        induction arguments with
        | nil => rfl
        | cons head tail ih =>
          rw [← inv.world.nameKeys] at head
          simp [inv.world.level_of_read head, ih]
      rw [show W.args us = some _ from all]
      rfl

/-- Every installed rule's RHS is occupied source syntax. -/
theorem StructuralWorldMatches.ruleRoot {W names engine n d np ni nm minors rules k parent rule}
    (world : StructuralWorldMatches W names engine) (found : W.decl n = some d)
    (kind : d.kind = .Recursor np ni nm minors rules k parent) (member : rule ∈ rules.val) :
    (W.node rule.rhs).isSome := by
  obtain ⟨raw, lookup, info⟩ := world.declLookup found
  obtain ⟨image, reading⟩ := world.installedDecl lookup
  cases reading with
  | decl signature body =>
    rw [← info.kind, kind] at body
    cases body with
    | recursor rulesRead =>
      obtain ⟨rhs, included, read⟩ := forall₂_mem_left rulesRead member
      cases read with
      | rule nameRead expression =>
        obtain ⟨node, stored, shape⟩ := Terms.exprReads_node expression
        exact Inductive.stored_node_in_world world world.installer.choose_spec.lookup.nodeStorage stored

/-- Evaluator growth retaining declarations preserves their structural syntax support. -/
theorem Inv.declarationUniverses_replay {W W' G Δ names engine} (inv : Inv W G Δ names engine)
    (growth : WorldExtends W W') (declarations : W'.decl = W.decl) : DeclarationUniverseSupport W' := by
  have references := inv.universeReferences
  have replay := fun {parameters term} (support : UniverseTemplateSupport W parameters term) root =>
    support.replay growth (Inductive.inv_closed inv) root references.1 references.2
  constructor
  · intro n d found
    rw [declarations] at found
    exact replay (inv.world.declarationUniverses.types n d found) (inv.world.declarationRoots found).1
  · intro n d value hints found kind safe
    rw [declarations] at found
    exact replay (inv.world.declarationUniverses.definitions n d value hints found kind safe)
      ((inv.world.declarationRoots found).2 value hints kind)
  · intro n d np ni nm minors rules k parent rule found kind member
    rw [declarations] at found
    exact replay (inv.world.declarationUniverses.rules n d np ni nm minors rules k parent rule found kind member)
      (inv.world.ruleRoot found kind member)

end Kernel.Proof.Nbe
