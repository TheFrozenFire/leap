import Layered.Check.ModuleInstallRows
import Layered.Check.Transaction

/-! # Declaration and registry lookups across artifact checkpoint closes -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (lookupDeclInMap)

namespace Layered.Check.ModuleCodec

private noncomputable abbrev wordMapGet {V : Type} :=
  storage.Map.get (V := V) U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32)

private theorem map_commit_undo {K V : Type} {hash : core.hash.Hash K} {eq : core.cmp.Eq K}
    {stable : storage.StableHash K} {before after : storage.Map K V}
    (call : storage.Map.commit hash eq stable before = Result.ok after) :
    after = { before with undo := after.undo } := by
  unfold storage.Map.commit at call
  cases saved : before.undo with
  | none => simp [saved, core.option.Option.as_mut, core.option.Option.expect0Mut1T0,
      core.option.Option.unwrapMut0T0] at call
  | some undo =>
    obtain ⟨⟨_, _⟩, asMut, call⟩ := bind_eq_ok call
    rw [saved] at asMut
    simp only [core.option.Option.as_mut] at asMut
    cases Result.ok_injective asMut
    obtain ⟨⟨_, _⟩, expected, call⟩ := bind_eq_ok call
    simp only [core.option.Option.expect0Mut1T0] at expected
    cases Result.ok_injective expected
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    split at call <;> cases Result.ok_injective call <;> rfl

private theorem word_map_commit_get {V : Type} {before after : storage.Map U32 V}
    (call : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      before = Result.ok after) (key : U32) :
    wordMapGet after key = wordMapGet before key := by
  rw [map_commit_undo call]
  unfold wordMapGet storage.Map.get
  congr 1
  funext item
  cases item with
  | some _ => rfl
  | none =>
    dsimp only
    split
    · rfl
    · congr 1
      funext removed
      split
      · rfl
      · apply get_base_flat
        rfl

private theorem commit_env_frame (arc : ArcGetMutLaw)
    {before after : env.Environment}
    (call : env.Environment.commit_transaction before = Result.ok after) :
    after.names = before.names ∧
      ∀ rows : U32 → Option env.Decl, EnvRows before rows → EnvRows after rows := by
  unfold env.Environment.commit_transaction at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, writeBack⟩, exclusive, call⟩ := bind_eq_ok call
  obtain ⟨rfl, back⟩ := arc_exclusive_mut_ok arc exclusive
  obtain ⟨decls, committed, call⟩ := bind_eq_ok call
  iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨rfl, fun rows table => { table with map := fun key => ?_ }⟩
  change lookupDeclInMap (writeBack decls) key = _
  rw [back]
  exact (word_map_commit_get committed key).trans (table.map key)

private theorem clear_view_frame {before after : parse.views.ModuleViews}
    (call : parse.views.ModuleViews.clear_view before = Result.ok after) :
    after.artifacts = before.artifacts ∧ after.copy_of = before.copy_of ∧ after.current = before.current := by
  unfold parse.views.ModuleViews.clear_view at call
  unwind call
  all_goals (cases Result.ok_injective call; exact ⟨rfl, rfl, rfl⟩)

private theorem commit_views_lookups {before after : parse.views.ModuleViews}
    {mark : parse.views.ViewsMark} (call : parse.views.ModuleViews.commit before mark = Result.ok after) :
    (∀ key, wordMapGet after.artifacts key = wordMapGet before.artifacts key) ∧
    (∀ key, wordMapGet after.copy_of key = wordMapGet before.copy_of key) ∧
    (mark.current = none → after.current = none) := by
  unfold parse.views.ModuleViews.commit at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨registry, committed, call⟩ := bind_eq_ok call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨copies, copyAt, call⟩ := bind_eq_ok call
  have kept : after.artifacts = registry ∧ after.copy_of = copies ∧
      (mark.current = none → after.current = none) := by
    dsimp only at call
    split at call
    · split at call
      · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨artifacts, copies, current⟩ := clear_view_frame call
        exact ⟨artifacts, copies, fun _ => current⟩
      · rename_i inactive
        cases Result.ok_injective call
        refine ⟨rfl, rfl, fun _ => ?_⟩
        cases present : before.current
        · rfl
        · simp [present, core.option.Option.is_some] at inactive
    · rename_i outer
      cases Result.ok_injective call
      refine ⟨rfl, rfl, fun markAt => ?_⟩
      simp [markAt, core.option.Option.is_none] at outer
  exact ⟨fun key => kept.1.symm ▸ word_map_commit_get committed key,
    fun key => kept.2.1.symm ▸ word_map_commit_get copyAt key, kept.2.2⟩

private theorem artifact_commit_success {before after : parse.Input}
    {cp : parse.transaction.Checkpoint}
    (call : parse.artifact.Input.commit_artifact_checkpoint before cp = Result.ok (.Ok (), after)) :
    parse.transaction.Input.commit_checkpoint before cp = Result.ok (.Ok (), after) := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at call
  obtain ⟨⟨status, next⟩, committed, call⟩ := bind_eq_ok call
  cases status with
  | Ok _ =>
    cases Result.ok_injective call
    exact committed
  | Err _ =>
    obtain ⟨⟨rolled, _⟩, _, call⟩ := bind_eq_ok call
    cases rolled <;> cases Result.ok_injective call

private theorem restore_input_frame {before after : parse.Input}
    (call : parse.views.Input.restore_partial_definitions before = Result.ok after) :
    ((after = before ∧ before.views.partial_definitions.val = []) ∨
      parse.views.ModuleViews.restore_partial_definitions before.views before.env = Result.ok (after.views, after.env)) ∧
    after.views.current = before.views.current ∧ after.jobs = before.jobs ∧
    after.pending = before.pending ∧ after.pending_batch = before.pending_batch := by
  unfold parse.views.Input.restore_partial_definitions parse.views.Input.has_partial_axioms at call
  simp only [alloc.vec.Vec.is_empty, bind_ok] at call
  cases contents : before.views.partial_definitions.val with
  | nil =>
    simp only [contents, List.isEmpty_nil, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte] at call
    cases Result.ok_injective call
    exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  | cons row rest =>
    simp only [contents, List.isEmpty_cons, Bool.false_eq_true, not_false_eq_true,
      decide_true, ↓reduceIte] at call
    obtain ⟨⟨views, environment⟩, restored, call⟩ := bind_eq_ok call
    unfold parse.transaction.Input.clear_checking_stores_for_mask at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨.inr restored, ?_, rfl, rfl, rfl⟩
    unfold parse.views.ModuleViews.restore_partial_definitions at restored
    iterate 2 obtain ⟨_, _, restored⟩ := bind_eq_ok restored
    cases Result.ok_injective restored
    rfl

/-- At the actual inner close, restore the original predecessor rows while
retaining precisely the declarations read from the payload. -/
theorem ReaderBinds.closed_rows {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior effective : U32 → Option env.Decl}
    (openedRows : EnvRows call.opened.env effective)
    (mask : PartialMaskFrame prior effective call.opened.views.partial_definitions.val)
    (idleJobs : call.replayed.jobs.val = []) (idlePending : call.replayed.pending.val = [])
    (idleBatch : call.replayed.pending_batch = none)
    (mark : call.pair.module.views.current = none) (active : call.replayed.views.current.isSome = true) :
    ∃ declarations : List (List env.Decl),
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows call.replay.directory
        0#usize 0#usize call.replay.afterTerms call.replay.termsTail declarations call.replayed call.replay.finalTail ∧
      declarations.flatten.map (·.name) = call.rows.declarations.val ∧
      EnvRows call.closed.env (installedByKey declarations.flatten prior) ∧
      call.closed.views.current = none ∧ call.closed.jobs.val = [] ∧ call.closed.pending.val = [] ∧
      call.closed.pending_batch = none := by
  obtain ⟨declarations, trace, names, installed, saved⟩ := call.replayed_rows openedRows
  obtain ⟨flushed, restored, closes, flush, isClose, restore, _, commit, viewsCommit,
    _, pendingAt, batchAt, jobsAt, _⟩ :=
    input_commit_frame (artifact_commit_success call.closeModule)
  obtain ⟨_, envAt, jobsEmpty, pendingEmpty, batchEmpty, viewsAt, _, _⟩ :=
    flush_idle mapErr mapErrOk idleJobs idlePending idleBatch flush
  have flushedRows : EnvRows flushed.env (installedByKey declarations.flatten effective) := envAt.symm ▸ installed
  have savedAt : flushed.views.partial_definitions.val = call.opened.views.partial_definitions.val := by
    rw [viewsAt, saved]
  have closing : closes = true := isClose.mpr ⟨by rw [mark]; rfl, active⟩
  obtain ⟨path, _, jobsKept, pendingKept, batchKept⟩ := restore_input_frame (restore closing)
  have restoredRows : EnvRows restored.env (installedByKey declarations.flatten prior) := by
    rcases path with ⟨rfl, empty⟩ | restoredAt
    · have eq : effective = prior := by
        funext key
        apply mask.2 key
        rw [← savedAt, empty]
        simp
      simpa only [eq] using flushedRows
    · exact call.replay.restore_rows arc openedRows mask names savedAt flushedRows restoredAt
  exact ⟨declarations, trace, names, (commit_env_frame arc commit).2 _ restoredRows,
    (commit_views_lookups viewsCommit).2.2 mark, by rw [jobsAt, jobsKept, jobsEmpty],
    by rw [pendingAt, pendingKept, pendingEmpty], by rw [batchAt, batchKept, batchEmpty]⟩

/-- The outer checkpoint on an inactive, drained input preserves the packed
entry, all other registry lookups, and the operands used to pack it. -/
theorem RegistryBinds.committed {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance} {hash : Array U8 32#usize}
    {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : RegistryBinds before after cp arg tag hash imports rows addresses)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (idleJobs : before.jobs.val = []) (idlePending : before.pending.val = []) (idleBatch : before.pending_batch = none)
    (inactive : before.views.current = none) :
    (∀ key, wordMapGet after.views.artifacts key =
      if key = arg.index then
        Result.ok (some (alloc.sync.Arc.new ⟨call.moduleName, hash, arg.toolchain, tag, imports.direct, call.packed⟩))
      else wordMapGet before.views.artifacts key) ∧
    (∀ key, parse.views.Input.committed_display_name after key =
      parse.views.Input.committed_display_name before key) ∧
    after.env.names = before.env.names ∧ after.t = before.t ∧
    ∀ decls : U32 → Option env.Decl, EnvRows before.env decls → EnvRows after.env decls := by
  let withRegistry : parse.Input := { before with views := { before.views with artifacts := call.registry } }
  have close : parse.artifact.Input.commit_artifact_checkpoint withRegistry cp = Result.ok (.Ok (), after) :=
    call.close
  obtain ⟨flushed, kept, closes, flush, isClose, _, remains, envCommit, viewsCommit, terms, _⟩ :=
    input_commit_frame (artifact_commit_success close)
  obtain ⟨termsAt, envAt, _, _, _, viewsAt, _, _⟩ :=
    flush_idle mapErr mapErrOk (inp := withRegistry) idleJobs idlePending idleBatch flush
  have noClose : closes = false := by
    apply Bool.eq_false_iff.mpr
    intro closing
    have active := (isClose.mp closing).2
    change before.views.current.isSome = true at active
    rw [inactive] at active
    cases active
  have keptAt := remains noClose
  subst kept
  obtain ⟨registry, copyOf, _⟩ := commit_views_lookups viewsCommit
  obtain ⟨namesAt, declarations⟩ := commit_env_frame arc envCommit
  refine ⟨?_, ?_, namesAt.trans (congrArg env.Environment.names envAt),
    terms.trans termsAt, fun rows table => declarations rows (envAt.symm ▸ table)⟩
  · intro key
    rw [registry, viewsAt]
    change wordMapGet call.registry key = _
    exact map_get_insert _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
      (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32 call.insert key
  · intro key
    have copy := (copyOf key).trans (congrArg (fun views : parse.views.ModuleViews =>
      wordMapGet views.copy_of key) viewsAt)
    unfold parse.views.Input.committed_display_name
    change (wordMapGet after.views.copy_of key >>= _) = (wordMapGet before.views.copy_of key >>= _)
    rw [copy]

/-- The final registry entry carries the exact packed lookup tables for
this successful publication. -/
def InstalledTablesAt (input : parse.Input) (moduleIndex : U32) (rows : parse.artifact.arena.Rows)
    (addresses : alloc.vec.Vec (Array U8 32#usize × U32)) : Prop :=
  ∃ entry : alloc.sync.Arc parse.artifact.Installed,
    wordMapGet input.views.artifacts moduleIndex = Result.ok (some entry) ∧
    PackedRowsAt input rows addresses.deref (alloc.sync.Arc.deref entry).rows

theorem RegistryBinds.tables_at {before after : parse.Input} {cp : parse.transaction.Checkpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance} {hash : Array U8 32#usize}
    {imports : parse.artifact.ResolvedImports} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : RegistryBinds before after cp arg tag hash imports rows addresses)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (idleJobs : before.jobs.val = []) (idlePending : before.pending.val = []) (idleBatch : before.pending_batch = none)
    (inactive : before.views.current = none) :
    InstalledTablesAt after arg.index rows addresses := by
  obtain ⟨registry, display, names, terms, _⟩ :=
    call.committed arc mapErr mapErrOk idleJobs idlePending idleBatch inactive
  refine ⟨alloc.sync.Arc.new ⟨call.moduleName, hash, arg.toolchain, tag, imports.direct, call.packed⟩, ?_, ?_⟩
  · simpa only [ite_true, eq_self] using registry arg.index
  · have packed := installed_rows_fields call.pack
    change PackedRowsAt after rows addresses.deref call.packed
    simpa only [PackedRowsAt, display, names, terms] using packed

/-- After both checkpoints close, the declaration delta is still the exact
payload and the registry points to its packed tables. -/
theorem ReaderBinds.committed_rows {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior effective : U32 → Option env.Decl} (openedRows : EnvRows call.opened.env effective)
    (mask : PartialMaskFrame prior effective call.opened.views.partial_definitions.val)
    (idleJobs : call.replayed.jobs.val = []) (idlePending : call.replayed.pending.val = [])
    (idleBatch : call.replayed.pending_batch = none)
    (mark : call.pair.module.views.current = none) (active : call.replayed.views.current.isSome = true) :
    ∃ declarations : List (List env.Decl),
      PayloadBlocksRead call.replay.imported.deref call.replay.needs.deref call.rows call.replay.directory
        0#usize 0#usize call.replay.afterTerms call.replay.termsTail declarations call.replayed call.replay.finalTail ∧
      declarations.flatten.map (·.name) = call.rows.declarations.val ∧
      EnvRows after.env (installedByKey declarations.flatten prior) ∧
      InstalledTablesAt after arg.index call.rows call.addresses := by
  obtain ⟨declarations, trace, names, installed, inactive, jobs, pending, batch⟩ :=
    call.closed_rows arc mapErr mapErrOk openedRows mask idleJobs idlePending idleBatch mark active
  have final := call.publish.committed arc mapErr mapErrOk jobs pending batch inactive
  exact ⟨declarations, trace, names, final.2.2.2.2 _ installed,
    call.publish.tables_at arc mapErr mapErrOk jobs pending batch inactive⟩

end Layered.Check.ModuleCodec
