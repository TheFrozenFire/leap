import Layered.Check.MapJournal
import Layered.Check.EnvInsert

/-! # Declaration map updates while publishing a decoded block -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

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
    simp only [insertRowsResult, empty, installedByKey, List.find?_nil]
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

end Layered.Check.ModuleCodec
