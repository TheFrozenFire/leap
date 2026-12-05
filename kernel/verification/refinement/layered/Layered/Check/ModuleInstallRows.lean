import Layered.Check.MapJournal
import Layered.Check.EnvInsert
import Layered.Check.ModulePublicationCursor
import Layered.Check.InstallUninterpreted
import Layered.Check.EnvTransaction

/-! # Declaration map updates while publishing a decoded block -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (arenaLen lookupDeclInMap)

namespace Layered.Check.ModuleCodec

/-- Look up a newly installed row, falling back to the predecessor map for
keys outside the decoded block. -/
def installedByKey (declarations : List env.Decl) (prior : U32 → Option env.Decl) : U32 → Option env.Decl :=
  fun key => (declarations.find? (fun row => row.name == key)).orElse (fun _ => prior key)

private theorem installedByKey_append (first last : List env.Decl) (prior : U32 → Option env.Decl) :
    installedByKey (first ++ last) prior = installedByKey first (installedByKey last prior) := by
  funext key
  simp only [installedByKey, List.find?_append]
  cases first.find? (fun row => row.name == key) <;> rfl

private theorem installedByKey_singleton (row : env.Decl) (prior : U32 → Option env.Decl) :
    installedByKey [row] prior = Function.update prior row.name (some row) := by
  funext key
  by_cases same : key = row.name
  · subst key
    simp [installedByKey]
  · have different : row.name ≠ key := Ne.symm same
    simp [installedByKey, different, Function.update_of_ne same]

private theorem register_artifact_keeps_env {before after : parse.Input} {key display : U32}
    (call : parse.views.Input.register_artifact_declaration before key display = ok after) :
    after.env = before.env := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact (congrArg parse.Input.env (Result.ok_injective call)).symm

private abbrev InsertReturn :=
  (parse.Input × parse.artifact.wire.Reader) ⊕
    (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader)

private def insertRowsResult (prior : U32 → Option env.Decl) (declarations : List env.Decl) :
    InsertReturn → Prop
  | .inl (out, _) =>
      EnvRows out.env (installedByKey declarations prior) ∧
      (∀ row ∈ declarations, prior row.name = none)
  | .inr _ => True

private theorem register_decoded_rows {directory : parse.artifact.decls.Directory}
    {reader : parse.artifact.wire.Reader} {start : Usize} :
    ∀ declarations input index returned prior,
      EnvRows input.env prior →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        ok returned →
      insertRowsResult prior declarations.val returned := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index returned prior before call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨restEq, itemEq⟩ := vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    have empty := List.getLast?_eq_none_iff.mp itemEq.symm
    simp only [insertRowsResult, empty]
    exact ⟨before, by simp⟩
  | some row =>
    obtain ⟨⟨status, env⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      trivial
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨display, _, call⟩ := bind_eq_ok call
      obtain ⟨next, registered, call⟩ := bind_eq_ok call
      have ⟨keyFree, wrote, _⟩ := env_insert_rows before inserted
      have ready : EnvRows next.env (Function.update prior row.name (some row)) := by
        rw [register_artifact_keeps_env registered]
        exact wrote
      have following := ih rest next (index.wrapping_add 1#usize) returned _ ready call
      cases returned with
      | inr _ => trivial
      | inl complete =>
        rcases complete with ⟨out, tail⟩
        obtain ⟨post, fresh⟩ := following
        obtain ⟨preceding, listEq⟩ := List.getLast?_eq_some_iff.mp itemEq.symm
        have restList : rest.val = preceding := by simp [restEq, listEq]
        refine ⟨?_, ?_⟩
        · rw [restList] at post
          rw [listEq, installedByKey_append, installedByKey_singleton]
          exact post
        · intro member included
          rw [listEq, List.mem_append] at included
          rcases included with earlier | last
          · have free := fresh member (restList.symm ▸ earlier)
            by_cases same : member.name = row.name
            · simp [same] at free
            · simpa only [Function.update_of_ne same] using free
          · have : member = row := by simpa using last
            subst member
            exact keyFree

/-- The ordinary publication loop preserves all earlier declaration lookups and
installs the decoded rows at their reserved keys. -/
theorem insert_registration_rows {directory : parse.artifact.decls.Directory}
    {reader tail : parse.artifact.wire.Reader} {start index : Usize}
    {input output : parse.Input} {declarations : alloc.vec.Vec env.Decl} {prior : U32 → Option env.Decl}
    (before : EnvRows input.env prior)
    (call : parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
      ok (.inl (output, tail))) :
    EnvRows output.env (installedByKey declarations.val prior) ∧
    ∀ row ∈ declarations.val, prior row.name = none :=
  register_decoded_rows declarations input index _ prior before call

private theorem installedByKey_reverse_fold (rows : List env.Decl) (prior : U32 → Option env.Decl) :
    rows.foldl (fun (table : U32 → Option env.Decl) row => Function.update table row.name (some row)) prior =
      installedByKey rows.reverse prior := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, installedByKey_append, installedByKey_singleton]

private theorem rechecked_definitions {rows : List env.Decl} {defs : List (env.Decl × U32)}
    (operands : List.Forall₂ RecheckedDefinition rows defs) :
    defs.map Prod.fst = rows ∧ ∀ (pair : env.Decl × U32), pair ∈ defs →
      ∃ hints, pair.1.kind = .Definition pair.2 hints := by
  induction operands with
  | nil => simp
  | @cons row pair rows defs binding rest ih =>
    obtain ⟨eq, value⟩ := binding
    refine ⟨by simp only [List.map_cons, eq, ih.1], ?_⟩
    intro entry member
    rcases List.mem_cons.mp member with rfl | earlier
    · rwa [eq]
    · exact ih.2 _ earlier

/-- At the recheck branch's actual mask, the installed declaration map uses the same
decoded rows as the ordinary insertion branch. Later restoration uses the checkpoint's saved rows. -/
theorem rechecked_registration_rows {input checked output : parse.Input}
    {declarations : alloc.vec.Vec env.Decl} {defs : alloc.vec.Vec (env.Decl × U32)}
    {ctx : synthetic.Context} {prior : U32 → Option env.Decl}
    (store : Layered.Terms.StoreOK input.t.u.levels input.t.scope)
    (envOK : EnvOK input.t input.env ctx prior)
    (named : ∀ row ∈ declarations.val, row.name.val < arenaLen input.env.names)
    (operands : List.Forall₂ RecheckedDefinition declarations.val defs.val)
    (check : parse.Input.mutual_definitions input defs = ok (.Ok (), checked))
    (published : output.env = checked.env) :
    EnvRows output.env (installedByKey declarations.val.reverse prior) := by
  obtain ⟨order, defined⟩ := rechecked_definitions operands
  have admissible : ∀ pair ∈ defs.val,
      (∃ hints, pair.1.kind = .Definition pair.2 hints) ∧ pair.1.name.val < arenaLen input.env.names := by
    intro pair member
    exact ⟨defined pair member, named pair.1 (order ▸ List.mem_map_of_mem member)⟩
  obtain ⟨_, _, _, rows, _⟩ := mutual_definitions_ok store envOK admissible check
  have mapEq : defs.val.foldl (fun (table : U32 → Option env.Decl) pair => Function.update table pair.1.name (some pair.1)) prior =
      installedByKey declarations.val.reverse prior := by
    rw [← order, ← installedByKey_reverse_fold, List.foldl_map]
  rw [published, ← mapEq]
  exact rows.table

private theorem replace_saved_row (arc : ArcGetMutLaw)
    {before after : env.Environment} {rows : U32 → Option env.Decl} {row : env.Decl}
    (envRows : EnvRows before rows)
    (replaced : env.Environment.replace_view_declaration before row = ok after) :
    EnvRows after (Function.update rows row.name (some row)) := by
  unfold env.Environment.replace_view_declaration at replaced
  obtain ⟨_, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨_, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨⟨label, next⟩, _, replaced⟩ := bind_eq_ok replaced
  obtain ⟨⟨map, back⟩, opened, replaced⟩ := bind_eq_ok replaced
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at replaced
  obtain ⟨newMap, updated, replaced⟩ := bind_eq_ok replaced
  cases Result.ok_injective replaced
  obtain ⟨rfl, written⟩ := arc_exclusive_mut_ok arc opened
  refine ⟨fun key => ?_, fun key decl found => ?_, fun _ _ absent => ?_, fun _ _ absent => ?_,
    fun _ _ absent => ?_, fun _ _ absent => ?_, fun _ _ absent => ?_⟩
  · change lookupDeclInMap (back newMap) key = _
    rw [written]
    unfold lookupDeclInMap
    rw [map_get_insert _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32 (f := id) (fun _ => rfl)
      lawfulEq_u32 updated key]
    by_cases same : key = row.name
    · subst key
      simp only [id_eq, ↓reduceIte, Function.update_self]
    · simp only [id_eq, same, ↓reduceIte, Function.update_of_ne same]
      exact envRows.map key
  · by_cases same : key = row.name
    · subst key
      simp at found
      rw [← found]
    · rw [Function.update_of_ne same] at found
      exact envRows.names key decl found
  all_goals cases absent

private theorem restore_rows_loop (arc : ArcGetMutLaw) (saved : List env.Decl)
    {before after : env.Environment} {rows : U32 → Option env.Decl}
    (envRows : EnvRows before rows)
    (restored : parse.views.ModuleViews.restore_partial_definitions_loop ⟨saved⟩ before = ok after) :
    EnvRows after (saved.foldl (fun (map : U32 → Option env.Decl) row =>
      Function.update map row.name (some row)) rows) := by
  induction saved generalizing before rows with
  | nil =>
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at restored
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at restored
    cases Result.ok_injective restored
    exact envRows
  | cons row rest ih =>
    rw [parse.views.ModuleViews.restore_partial_definitions_loop.eq_def] at restored
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      StdModel.drainIterator, StdModel.drainNext, bind_ok] at restored
    obtain ⟨next, replaced, iterated⟩ := bind_eq_ok restored
    exact ih (replace_saved_row arc envRows replaced) iterated

/-- Restoring the active masks preserves the newly installed rows and restores
the exact predecessor map at every key outside their domain. -/
theorem restore_installed_rows (arc : ArcGetMutLaw)
    {views afterViews : parse.views.ModuleViews}
    {preEnv afterEnv : env.Environment} {prior effective : U32 → Option env.Decl} {declarations : List env.Decl}
    (envRows : EnvRows preEnv (installedByKey declarations effective))
    (fresh : ∀ row ∈ declarations, prior row.name = none)
    (saved : ∀ copy ∈ views.partial_definitions.val, prior copy.name = some copy)
    (unmasked : ∀ key, (∀ copy ∈ views.partial_definitions.val, copy.name ≠ key) → effective key = prior key)
    (restored : parse.views.ModuleViews.restore_partial_definitions views preEnv = ok (afterViews, afterEnv)) :
    EnvRows afterEnv (installedByKey declarations prior) := by
  unfold parse.views.ModuleViews.restore_partial_definitions at restored
  obtain ⟨⟨iter, drained⟩, drainedAt, restored⟩ := bind_eq_ok restored
  have iterAt : iter = ⟨views.partial_definitions.val⟩ := by
    unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds at drainedAt
    simp only [core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound,
      core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound, alloc.vec.Vec.len, bind_ok] at drainedAt
    split at drainedAt
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective drainedAt)
      simp
    · simp at drainedAt
  obtain ⟨final, loop, restored⟩ := bind_eq_ok restored
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective restored)
  have readback := restore_rows_loop arc _ envRows (iterAt ▸ loop)
  rw [installedByKey_reverse_fold] at readback
  have mapEq : installedByKey views.partial_definitions.val.reverse (installedByKey declarations effective) =
      installedByKey declarations prior := by
    funext key
    cases found : views.partial_definitions.val.reverse.find? (fun row => row.name == key) with
    | none =>
      have outside : ∀ copy ∈ views.partial_definitions.val, copy.name ≠ key := by
        intro copy member equal
        exact List.find?_eq_none.mp found copy (List.mem_reverse.mpr member) (beq_iff_eq.mpr equal)
      simp only [installedByKey, found, Option.orElse_none, unmasked key outside]
    | some copy =>
      have original := saved copy (List.mem_reverse.mp (List.mem_of_find?_eq_some found))
      have selected := List.find?_some (p := fun row : env.Decl => row.name == key) found
      have keyAt : copy.name = key := beq_iff_eq.mp selected
      have vacant : declarations.find? (fun row => row.name == key) = none := by
        apply List.find?_eq_none.mpr
        intro row member hit
        have absent := fresh row member
        rw [beq_iff_eq.mp hit, ← keyAt, original] at absent
        cases absent
      simp only [installedByKey, found, vacant, Option.orElse_none, Option.orElse_some]
      exact original.symm.trans (congrArg prior keyAt)
  rw [mapEq] at readback
  exact readback

end Layered.Check.ModuleCodec
