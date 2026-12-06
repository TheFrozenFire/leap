module

public import LeapRefinement.Host.Generated
public import LeapRefinement.EndStatement.ModuleCalls
public meta import LeapRefinement.Host.Derive

/-! The wrapper cores consume the replies of their actual embedded checkpoint,
flush and rollback calls. -/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel
open Leap.Host Leap.Host.Generated Leap.Refinement.Fixpoint

abbrev checkpointBody (input : parse.Input) :
    Implementation (σ := signature) sourceCall (parse.transaction.Input.checkpoint input) :=
  ⟨(checkpointCore input).core, checkpointCore_factors input⟩

theorem checkpointBody_return {input after : parse.Input}
    {verdict : core.result.Result parse.transaction.Checkpoint KernelError}
    {q rest : Cursor signature}
    (run : (checkpointBody input).core q = Result.ok ((verdict, after), rest)) :
    (∃ error, verdict = .Err error ∧
        (flushCore input).core q = Result.ok ((.Err error, after), rest)) ∨
    (∃ settled mid counter owner ticket tail,
      (flushCore input).core q = Result.ok ((.Ok (), settled), mid) ∧
      parse.transaction.CHECKPOINTS = Result.ok counter ∧
      mid = ⟨.draw_parse_transaction_Input_checkpoint, counter, owner, ticket⟩ :: tail ∧
      (afterFlushBody settled owner).implementation.core tail = Result.ok ((verdict, after), rest)) := by
  change Std.bind ((flushCore input).core q) _ = _ at run
  obtain ⟨⟨⟨flushVerdict, settled⟩, mid⟩, flushed, run⟩ := bind_eq_ok run
  cases flushVerdict with
  | Err error =>
    dsimp only at run
    change (liftCore (Result.ok ((.Err error : core.result.Result parse.transaction.Checkpoint KernelError), settled)) mid) =
      Result.ok ((verdict, after), rest) at run
    simp only [liftCore, bind_ok] at run
    cases Result.ok_injective run
    exact .inl ⟨error, rfl, flushed⟩
  | Ok accepted =>
    cases accepted
    dsimp only at run
    change Std.bind (liftCore parse.transaction.CHECKPOINTS mid) _ = _ at run
    obtain ⟨⟨counter, next⟩, readCounter, run⟩ := bind_eq_ok run
    obtain ⟨_, staticCounter, readCounter⟩ := bind_eq_ok readCounter
    cases Result.ok_injective readCounter
    change Std.bind (takeReply (σ := signature) .draw_parse_transaction_Input_checkpoint counter mid) _ = _ at run
    obtain ⟨⟨owner, tail⟩, readOwner, returned⟩ := bind_eq_ok run
    obtain ⟨ticket, cursorAt⟩ := (takeReply_ok_iff ..).mp readOwner
    exact .inr ⟨settled, mid, counter, owner, ticket, tail, flushed, staticCounter, cursorAt, returned⟩

theorem afterFlushBody_owner {input after : parse.Input} {owner : Option U64}
    {cp : parse.transaction.Checkpoint} {q rest : Cursor signature}
    (call : (afterFlushBody input owner).implementation.core q = Result.ok ((core.result.Result.Ok cp, after), rest)) :
    owner = some cp.owner := by
  change Std.bind (liftCore (core.option.Option.ok_or owner (toStr "checkpoint identities exhausted")) q) _ = _ at call
  cases owner with
  | none =>
    have step : liftCore (σ := signature) (core.option.Option.ok_or (none : Option U64)
        (toStr "checkpoint identities exhausted")) q = Result.ok (.Err (toStr "checkpoint identities exhausted"), q) := by
      simp [liftCore, core.option.Option.ok_or, bind_ok]
    rw [step, bind_ok] at call
    obtain ⟨_, refusal, done_⟩ := bind_eq_ok call
    cases Result.ok_injective done_
    obtain ⟨_, _, refusal⟩ := bind_eq_ok refusal
    cases (Prod.mk.inj (Result.ok_injective refusal)).1
  | some value =>
    have step : liftCore (σ := signature) (core.option.Option.ok_or (some value)
        (toStr "checkpoint identities exhausted")) q = Result.ok (.Ok value, q) := by
      simp [liftCore, core.option.Option.ok_or, bind_ok]
    rw [step, bind_ok] at call
    obtain ⟨⟨t, mid⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨⟨r, env⟩, tail⟩, _, call⟩ := bind_eq_ok call
    cases r with
    | Err err =>
      obtain ⟨_, refused, done_⟩ := bind_eq_ok call
      cases Result.ok_injective refused
      cases Result.ok_injective done_
    | Ok ledger =>
      obtain ⟨⟨status, out⟩, allocate, done_⟩ := bind_eq_ok call
      cases Result.ok_injective done_
      iterate 7 obtain ⟨_, _, allocate⟩ := bind_eq_ok allocate
      cases (Prod.mk.inj (Result.ok_injective allocate)).1
      rfl
/-- A successful checkpoint's draw lies between its flush instructions and its allocation instructions. -/
theorem checkpointBody_owner_between {input after : parse.Input} {cp : parse.transaction.Checkpoint}
    {q rest : Cursor signature} (run : (checkpointBody input).core q = Result.ok ((.Ok cp, after), rest)) :
    ∃ (before afterDraw : Cursor signature) (arg : Generated.Arg .draw_parse_transaction_Input_checkpoint)
      (ticket : Nat), q = before ++ ⟨.draw_parse_transaction_Input_checkpoint, arg, some cp.owner, ticket⟩ ::
        (afterDraw ++ rest) := by
  rcases checkpointBody_return run with ⟨_, impossible, _⟩ |
    ⟨settled, mid, counter, owner, ticket, tail, flush, _, atDraw, allocate⟩
  · cases impossible
  · obtain ⟨before, atFlush, _⟩ := (flushCore input).factors.recover _ _ _ flush
    obtain ⟨afterDraw, atEnd, _⟩ := (afterFlushBody settled owner).implementation.factors.recover _ _ _ allocate
    exact ⟨before, afterDraw, counter, ticket, by rw [atFlush, atDraw, atEnd, afterFlushBody_owner allocate]⟩

def rollbackModuleBody :
    host_impl% signature sourceCall for parse.artifact.Input.rollback_module_artifact := by
  intros
  unfold parse.artifact.Input.rollback_module_artifact
  derive_host_body [parse.transaction.Input.rollback := rollbackCore]

def commitArtifactCheckpointBody :
    host_impl% signature sourceCall for parse.artifact.Input.commit_artifact_checkpoint := by
  intros
  unfold parse.artifact.Input.commit_artifact_checkpoint
  derive_host_body [parse.transaction.Input.commit_checkpoint := commitCore,
    parse.transaction.Input.rollback := rollbackCore]

def openArtifactBody :
    host_impl% signature sourceCall for parse.artifact.Input.open_module_artifact := by
  intros
  unfold parse.artifact.Input.open_module_artifact
  derive_host_body [parse.transaction.Input.checkpoint := checkpointBody,
    parse.transaction.Input.rollback := rollbackCore,
    parse.artifact.Input.rollback_module_artifact := rollbackModuleBody]

def beginArtifactBody :
    host_impl% signature sourceCall for parse.artifact.Input.begin_module_artifact := by
  intros
  unfold parse.artifact.Input.begin_module_artifact
  derive_host_body [parse.artifact.Input.open_module_artifact := openArtifactBody]

def commitHashedBody (H : Type) (dict : parse.artifact.SectionHasher H) :
    host_impl% signature sourceCall for (parse.artifact.Input.commit_hashed_artifact dict) := by
  intros
  unfold parse.artifact.Input.commit_hashed_artifact
  derive_host_body [parse.artifact.Input.rollback_module_artifact := rollbackModuleBody,
    parse.artifact.Input.commit_artifact_checkpoint := commitArtifactCheckpointBody,
    parse.transaction.Input.rollback := rollbackCore]

def importHashedBody (H : Type) (dict : parse.artifact.SectionHasher H) :
    host_impl% signature sourceCall for (parse.artifact.Input.import_hashed_artifact dict) := by
  intros
  unfold parse.artifact.Input.import_hashed_artifact
  derive_host_body [parse.artifact.Input.open_module_artifact := openArtifactBody,
    parse.artifact.Input.commit_artifact_checkpoint := commitArtifactCheckpointBody,
    parse.artifact.Input.rollback_module_artifact := rollbackModuleBody,
    parse.transaction.Input.rollback := rollbackCore]

def commitModuleBody {b : BuildIdentity} (I : ArtifactInterpretation b)
    (input : parse.Input) (pair : parse.artifact.ModuleCheckpoint) (arg : parse.artifact.Module)
    (tag : parse.artifact.manifest.Provenance) :
    Implementation (σ := signature) sourceCall (I.commit input pair arg tag) := by
  unfold ArtifactInterpretation.commit
  derive_host_body [parse.artifact.Input.commit_hashed_artifact := commitHashedBody I.Hasher I.dictionary]

def importModuleBody {b : BuildIdentity} (I : ArtifactInterpretation b)
    (input : parse.Input) (arg : parse.artifact.Module) (bytes : Slice U8) (hash : Array U8 32#usize) :
    Implementation (σ := signature) sourceCall (I.importSection input arg bytes hash) :=
  importHashedBody I.Hasher I.dictionary input arg bytes hash I.hasher

def publicCommitModuleBody :
    host_impl% signature sourceCall for parse.artifact.io.Input.commit_module_artifact := by
  intros
  unfold parse.artifact.io.Input.commit_module_artifact
  derive_host_body [parse.artifact.Input.commit_hashed_artifact :=
    commitHashedBody parse.artifact.io.Blake3 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher]

def publicImportModuleBody :
    host_impl% signature sourceCall for parse.artifact.io.Input.import_module_artifact := by
  intros
  unfold parse.artifact.io.Input.import_module_artifact
  derive_host_body [parse.artifact.Input.import_hashed_artifact :=
    importHashedBody parse.artifact.io.Blake3 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher]

end Leap.EndStatement
