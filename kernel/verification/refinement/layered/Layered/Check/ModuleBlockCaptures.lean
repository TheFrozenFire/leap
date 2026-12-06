import Layered.Check.ModuleReceiverRows
import ModuleTheory.BlockTransport

/-! # Physical captures for inductive block transport -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.SessionTheory Leap.ModuleTheory Leap.EndStatement

namespace Layered.Terms

/-- Physical captures supply rule-spine fuel by decoding the occupied cells
on both sides of the actual placement. -/
private theorem physical_ruleSpinesPlaced
    {L L' : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} (store : StoreOK L s) (targetStore : StoreOK L' s')
    {a b : Cells Nat} {ρ : Reloc} {rhs : Nat}
    (source : ∀ i, a.node i = (arenaCell s.nodes i).map physicalNodeV)
    (target : ∀ i, b.node i = (arenaCell s'.nodes i).map physicalNodeV)
    (sourceCount : a.nodeCount = arenaLen s.nodes)
    (targetCount : b.nodeCount = arenaLen s'.nodes)
    (root : (a.node rhs).isSome) (tree : TreePlaced a b ρ rhs) :
    RuleSpinesPlaced a b ρ (ruleRank s.nodes) (ruleRank s'.nodes) rhs := by
  obtain ⟨occupied, app, _, bounded⟩ :=
    store.terms.physicalRuleRanks a source sourceCount root
  obtain ⟨cell, atRoot⟩ := Option.isSome_iff_exists.mp root
  have targetRoot : (b.node (ρ.node rhs)).isSome :=
    Option.isSome_iff_exists.mpr ⟨_, tree.node .root atRoot⟩
  obtain ⟨_, targetApp, _, _⟩ :=
    targetStore.terms.physicalRuleRanks b target targetCount targetRoot
  refine ⟨occupied, app, fun h => (targetApp h).1, bounded, ?_⟩
  intro i below
  obtain ⟨cell, read⟩ := Option.isSome_iff_exists.mp (occupied below)
  have placed := tree.node below read
  rw [target] at placed
  obtain ⟨raw, atRaw, _⟩ := Option.map_eq_some_iff.mp placed
  rw [targetCount]
  exact targetStore.terms.ruleRank_spec.2.2 atRaw

end Layered.Terms

namespace Layered.Check.ModuleCodec

open Layered.Terms Leap.Refinement.Terms

/-- An occupied rule RHS in the captured source arena supplies the two
physical rank functions used to inspect its relocated head spine. -/
theorem artifact_ruleSpinesPlaced {before after : parse.Input}
    (source : StoreOK before.t.u.levels before.t.scope)
    (target : StoreOK after.t.u.levels after.t.scope)
    {ρ : Reloc} {rhs : U32} {raw : Leap.Refinement.Terms.RawTerm}
    (read : Leap.Refinement.Terms.RawTermDenotes (arenaCell before.t.scope.nodes) rhs raw)
    (tree : TreePlaced (artifactCells before) (artifactCells after) ρ rhs.val) :
    RuleSpinesPlaced (artifactCells before) (artifactCells after) ρ
      (ruleRank before.t.scope.nodes) (ruleRank after.t.scope.nodes) rhs.val := by
  apply physical_ruleSpinesPlaced source target (fun _ => rfl) (fun _ => rfl) rfl rfl ?_ tree
  cases read <;> simp [artifactCells, *]

/-- The rule reader's RHS lookup supplies the source root in the physical
arena. Its accepted metadata access bounds the slot in the parallel node arena. -/
theorem RuleReadAt.rhs_denotes {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {wire : ModuleWire.RuleRec} {rule : env.Rule}
    (read : RuleReadAt block input wire rule) (store : StoreOK input.t.u.levels input.t.scope) :
    ∃ raw, Leap.Refinement.Terms.RawTermDenotes (arenaCell input.t.scope.nodes) rule.rhs raw := by
  obtain ⟨_, _, _, _, _, _, rhs⟩ := read
  obtain ⟨_, _, metadata, derefAt, indexed, _, _⟩ := block_term_fields rhs
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at derefAt
  cases Result.ok_injective derefAt
  have cell := arena_index_cell store.terms.metasWF indexed
  have index : (UScalar.cast .Usize rule.rhs).val = rule.rhs.val := by scalar_tac
  rw [index] at cell
  apply store.terms.decodes
  rw [← store.terms.len]
  exact arenaCell_some_lt store.terms.metasWF cell

/-- An accepted decoded rule supplies its physical spine ranks at the two
captures used by the relocation. -/
theorem RuleReadAt.spines_placed {block : parse.artifact.decls.BlockReader} {before after : parse.Input}
    {wire : ModuleWire.RuleRec} {rule : env.Rule}
    (read : RuleReadAt block before wire rule)
    (source : StoreOK before.t.u.levels before.t.scope)
    (target : StoreOK after.t.u.levels after.t.scope) {ρ : Reloc}
    (tree : TreePlaced (artifactCells before) (artifactCells after) ρ rule.rhs.val) :
    RuleSpinesPlaced (artifactCells before) (artifactCells after) ρ
      (ruleRank before.t.scope.nodes) (ruleRank after.t.scope.nodes) rule.rhs.val := by
  obtain ⟨_, decoded⟩ := read.rhs_denotes source
  exact artifact_ruleSpinesPlaced source target decoded tree

end Layered.Check.ModuleCodec
