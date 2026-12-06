import Layered.Check.ModuleReceiverRows
import Layered.Check.GenerateInnerCalls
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

/-- The selected checker store does not change captured cells or the view
that resolved the package's operands. -/
theorem _root_.Layered.Check.PackageCapture.module_view {entry : parse.Input}
    (capture : PackageCapture entry) :
    artifactCells capture.taken = artifactCells entry ∧ capture.taken.views = entry.views := by
  obtain ⟨actual, _, _⟩ := input_context_progress capture.capture
  obtain ⟨_, _, _, taken, _, _⟩ := package_store_fields capture.selectStore
  rw [taken, actual]
  exact ⟨rfl, rfl⟩

/-- Fixed support at a flat block stage reads the owner and visibility route
of the very package consumed by the checker. -/
theorem _root_.Layered.Check.PackageCapture.module_scope {entry : parse.Input}
    (capture : PackageCapture entry) {rows : U32 → Option env.Decl} (table : EnvRows entry.env rows)
    (cache : CachedContextOK entry) (localMap : entry.views.local.flat = none)
    (nameMap : entry.env.name_map.flat = none) (owners : entry.views.owners.base = none)
    (closures : ∀ current, entry.views.current = some current →
      ∃ closure, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index entry.views.closures
        (UScalar.cast .Usize current) = Result.ok closure) :
    ScopedContextAt capture.taken rows capture.ctx := by
  have scope := context_scoped table cache
    (fun text _ => spelling_total table localMap nameMap owners closures text) capture.capture
  have envAt := capture.fields.2.1
  have viewAt := capture.module_view.2
  simpa only [ScopedContextAt, ViewSpellingAt, envAt, viewAt, show
    parse.views.Input.visible_constant capture.taken = parse.views.Input.visible_constant entry from by
      funext key
      unfold parse.views.Input.visible_constant
      rw [viewAt]] using scope

/-- The first checker of an accepted generation reads former signatures
in the spelling scope of its actual package. Parameter levels have already
been allocated in that package's cells. -/
theorem generate_inner_former_scope {input output : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recursors : Slice U32}
    {decls : alloc.vec.Vec env.Decl} {recursive reflexive : Bool}
    {result : U32} {indexLevels : alloc.vec.Vec U32}
    (run : inductive.generate_inner input inds ctors recursors =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), output))
    {rows : U32 → Option env.Decl} (table : EnvRows input.env rows)
    (cache : CachedContextOK input) (localMap : input.views.local.flat = none)
    (nameMap : input.env.name_map.flat = none) (owners : input.views.owners.base = none)
    (closures : ∀ current, input.views.current = some current →
      ∃ closure, storage.Base.Insts.CoreOpsIndexIndexUsizeT.index input.views.closures
        (UScalar.cast .Usize current) = Result.ok closure) :
    ∃ (terms : term.Terms) (former : inductive.Ind) (levels : alloc.vec.Vec U32)
      (capture : PackageCapture { input with t := terms }) (ck endCheck : check.Checker)
      (formerParams : alloc.vec.Vec U32),
      Slice.index_usize inds 0#usize = Result.ok former ∧
      term.Terms.param_levels input.t (alloc.vec.Vec.deref former.d.params) = Result.ok (levels, terms) ∧
      check.Checker.with_safety capture.taken.t capture.taken.env capture.ctx capture.selected former.d.params
        former.d.unsafe_ = Result.ok ck ∧
      inductive.check_formers_and_domains ck inds ctors former.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), endCheck, formerParams) ∧
      artifactCells capture.taken = artifactCells { input with t := terms } ∧
      ck.en.t = terms ∧
      ∀ text, SpellingText text → ∀ key,
        synthetic.resolve ck.en.env ck.en.context text = Result.ok (some key) ↔
          ViewSpellingAt input rows text key := by
  obtain ⟨terms, former, params, levels, formerParams, _, _, _, _, _, _, _, _, _, _, capture, ck, endCheck,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, paramsAt, _, _, _, _, _, levelsAt,
    started, checked, _⟩ := generate_inner_calls run
  subst params
  obtain ⟨termAt, envAt, ctxAt, _⟩ := checker_with_safety_fields started
  have scope := capture.module_scope table cache localMap nameMap owners closures
  refine ⟨terms, former, levels, capture, ck, endCheck, formerParams, first, levelsAt, started, checked,
    capture.module_view.1, termAt.trans capture.fields.1, ?_⟩
  intro text spelling key
  rw [envAt, ctxAt, scope text spelling key]
  have envSame := capture.fields.2.1
  have viewsSame := capture.module_view.2
  have route : parse.views.Input.visible_constant capture.taken key =
      parse.views.Input.visible_constant input key := by
    unfold parse.views.Input.visible_constant
    rw [viewsSame]
  simp only [ViewSpellingAt, envSame, viewsSame, route]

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
