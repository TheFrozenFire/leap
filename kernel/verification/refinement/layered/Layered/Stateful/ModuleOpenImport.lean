import Layered.Stateful.ModuleBegin
import Layered.Stateful.ModuleImport

/-! # Module artifact import simulation -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.SessionTheory Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Layered.Sim Layered.Check Layered.Session
open Leap.Host (Cursor)
open Leap.Host.PureRun
open Leap.Statement (pureSignature ReplyState SimpleReplies pureSessionProgram FreshDraw)

/-- Reader helper R9a (`open_module_artifact`) over `BodyRun` and `SimpleReplies`: flushes pending
jobs, verifies `k.nativeNameOf M.index = some M.name` and `k.artifactOf M.index = none`, opens the
paired `(publication, module)` checkpoints with fresh drawn owners, and enters `M`'s module view
inside `import_module_artifact` (for both session and root importers), preserving `ArenasExtend`
and establishing `OpenImportInv k k' M` and `RepM` on `.Ok mcp` or `RepM`/`RepMFailed` on `.Err`. -/
theorem import_open_module_artifact_sim
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ mArt, k.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s rawMod imports)
      used rest (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ mcp, r = .Ok mcp →
        FreshDraw rs.draws iid mcp.publication.owner ∧
        FreshDraw rs.draws iid mcp.module.owner ∧
        mcp.publication.owner.val < mcp.module.owner.val ∧
        (iid, mcp.publication.owner) ∈ rs'.draws ∧
        (iid, mcp.module.owner) ∈ rs'.draws ∧
        ctr' = mcp.module.owner.val ∧
        OpenImportInv k k' M ∧
        (∃ smIn smOut, g'.marks = smIn :: smOut :: g.marks.map EnterViewProof.clearMarkDeps ∧
          smIn.cp = mcp.module ∧ smOut.cp = mcp.publication ∧
          ArenasExtend s smOut.inpC ∧ smOut.rowsC = g.rows) ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
        (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
        if k'.failed then RepMFailed s' k' g' ctr' else RepM s' k' g' ctr') := by
  obtain ⟨k', g', ctr', bound, growth, opened, refused⟩ :=
    open_module_artifact_checked hrep hinv hmod himps.1 hctr hq hrun
  refine ⟨k', g', ctr', bound, growth, ?_, refused⟩
  intro mcp returned
  obtain ⟨freshOut, freshIn, order, outDrawn, inDrawn, counter, inv, marks, _, rep⟩ :=
    opened mcp returned
  exact ⟨freshOut, freshIn, order, outDrawn, inDrawn, counter, inv, marks, rep⟩

private def importMark (k : Model.KM) (kind : Model.MarkKind) : Model.Mark :=
  ⟨k.entries.length, k.artifacts.length, kind, k.view, k.masked⟩

private theorem restore_open_import
    {before opened failed out : parse.Input} {k₀ k : Model.KM} {g₀ g : RepGhost}
    {ctr : Nat} {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {smIn smOut : SavedMark} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (inv : OpenImportInv k₀ k M)
    (openRep : RepM opened k g ctr)
    (shape : g.marks = smIn :: smOut :: g₀.marks.map EnterViewProof.clearMarkDeps)
    (innerToken : smIn.cp = mcp.module) (outerToken : smOut.cp = mcp.publication)
    (savedGrow : ArenasExtend before smOut.inpC) (savedRows : smOut.rowsC = g₀.rows)
    (tx : failed.transaction = opened.transaction)
    (packed : RepPacked failed rows) (marks : RepMarksM failed k { g with rows } ctr)
    (caches : RepCachesFailed failed)
    (rollback : parse.artifact.Input.rollback_module_artifact failed mcp = .ok (r, out)) :
    r = .Ok () ∧ ArenasExtend before out ∧
      RepM out k₀.flushed { g₀ with marks := g₀.marks.map EnterViewProof.clearMarkDeps } ctr := by
  obtain ⟨inv₀, healthy, inactive, _, _, _, _, model⟩ := inv
  let tail := g₀.marks.map EnterViewProof.clearMarkDeps
  have maskEmpty := inv₀.viewOK
  rw [inactive] at maskEmpty
  change k₀.masked = [] at maskEmpty
  have stack : k.marks = importMark k₀ .modInner :: importMark k₀ .modOuter :: k₀.marks := by
    rw [model]; rfl
  have knownInactive : ∀ mark ∈ k₀.marks, mark.view = none := by
    intro mark mem
    obtain ⟨i, atMark⟩ := List.getElem?_of_mem mem
    cases atView : mark.view with
    | none => rfl
    | some view =>
      have same := (inv₀.marksView i mark atMark (by simp [atView])).1
      simp [inactive, atView] at same
  have idleSaved (mark : Model.Mark) (mem : mark ∈ k₀.marks) :
      mark.view = none ∧ mark.masked = [] :=
    ⟨knownInactive mark mem, by
      simpa only [Model.ViewOK, knownInactive mark mem] using (inv₀.marksViewOK mark mem).1⟩
  have idleOuter (mark : Model.Mark) (mem : mark ∈ importMark k₀ .modOuter :: k₀.marks) :
      mark.view = none ∧ mark.masked = [] := by
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨inactive, maskEmpty⟩
    · exact idleSaved mark old
  have allInactive : ∀ mark ∈ k.marks, mark.view = none ∧ mark.masked = [] := by
    intro mark member
    rw [stack] at member
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨inactive, maskEmpty⟩
    · exact idleOuter mark old
  have marked : RepMarksM failed k ⟨rows, smIn :: smOut :: tail⟩ ctr := by
    simpa only [shape, tail] using marks
  have innerOwner : failed.transaction = some mcp.module.owner := by
    rw [tx, openRep.marks.transaction, shape]
    simp [innerToken]
  unfold parse.artifact.Input.rollback_module_artifact at rollback
  obtain ⟨⟨rInner, mid⟩, innerRollback, outerRollback⟩ := bind_eq_ok rollback
  have innerOK := rollback_returns_ok_of_tx innerOwner innerRollback
  subst rInner
  have innerCall : parse.transaction.Input.rollback failed smIn.cp = .ok (.Ok (), mid) :=
    innerToken.symm ▸ innerRollback
  obtain ⟨_, midRep⟩ := ModuleRollbackProof.rollbackPackedOwned_inactive packed marked caches
    allInactive stack innerCall
  have outerAt : parse.transaction.Input.rollback mid mcp.publication = .ok (r, out) := outerRollback
  have outerOwner : mid.transaction = some mcp.publication.owner := by
    rw [midRep.marks.transaction]
    simp [outerToken]
  have outerOK := rollback_returns_ok_of_tx outerOwner outerAt
  subst r
  have outerCall : parse.transaction.Input.rollback mid smOut.cp = .ok (.Ok (), out) :=
    outerToken.symm ▸ outerAt
  obtain ⟨outGrow, finalRep⟩ := ModuleRollbackProof.rollbackPackedOwned_inactive
    midRep.packed midRep.marks ⟨midRep.caches.baseHolder, midRep.caches.constant⟩
    idleOuter rfl outerCall
  let midModel : Model.KM := { k with
    entries := k.entries.take k₀.entries.length, artifacts := k.artifactsAt k₀.artifacts.length
    marks := importMark k₀ .modOuter :: k₀.marks, view := k₀.view, masked := k₀.masked, failed := false }
  change RepM out { midModel with
    entries := midModel.entries.take k₀.entries.length, marks := k₀.marks
    artifacts := midModel.artifactsAt k₀.artifacts.length
    view := k₀.view, masked := k₀.masked, failed := false } ⟨smOut.rowsC, tail⟩ ctr at finalRep
  dsimp only [midModel] at finalRep
  rw [model, savedRows] at finalRep
  have entriesTaken : k₀.flushed.entries.take k₀.entries.length = k₀.flushed.entries := by
    apply List.take_of_length_le
    simp [Model.KM.flushed]
  have artifactsTaken : k₀.flushed.artifactsAt k₀.artifacts.length = k₀.artifacts := by
    simp [Model.KM.flushed, Model.KM.artifactsAt]
  let trimmed : Model.KM := { k₀.flushed with artifacts := k₀.flushed.artifactsAt k₀.artifacts.length }
  have normalized : RepM out { k₀.flushed with
    entries := (k₀.flushed.entries.take k₀.entries.length).take k₀.entries.length
    artifacts := trimmed.artifactsAt k₀.artifacts.length
    failed := false } ⟨g₀.rows, tail⟩ ctr := finalRep
  dsimp only [trimmed] at normalized
  rw [entriesTaken, entriesTaken, artifactsTaken] at normalized
  refine ⟨rfl, savedGrow.trans outGrow, ?_⟩
  simpa only [Model.KM.artifactsAt, Model.KM.flushed, List.drop_zero, Nat.sub_self,
    healthy, tail] using normalized

/-- Wire-independent open → failed replay → rollback recovery (`artifact/mod.rs:344-354`, arbitrary
bytes, both session and root importers): anchored directly to a represented pre-open state
`RepM s₀ k₀ g₀ ctr` with `Model.KM.Inv k₀`, opening the paired `(publication, module)` checkpoints
via `openModuleArtifactDraw`, failing in `parse.artifact.replay` on arbitrary wire bytes, and
invoking `rollback_module_artifact` always succeeds (`r = .Ok ()`), preserves all arenas of `s₀`
(`ArenasExtend s₀ s'`), and restores unpoisoned
`RepM s' k₀.flushed { g₀ with marks := g₀.marks.map EnterViewProof.clearMarkDeps } ctr'`
(with `ctr ≤ ctr'`). -/
theorem import_open_replay_err_rollback_sim
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s₀ sOpen sErr s' : parse.Input} {k₀ : Model.KM} {g₀ : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rd : parse.artifact.wire.Reader} {prov : parse.artifact.manifest.Provenance}
    {err : error_ast.Error error.Diagnostic}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s₀ k₀ g₀ ctr) (hinv : Model.KM.Inv k₀)
    (hmod : DenotesModuleArg s₀ rawMod M)
    (himps : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
      List.Forall₂
        (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
          ∃ mArt, k₀.artifactOf imp.1 = some mArt ∧
            strToUTF8? art.«name» = some mArt.name ∧
            digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
            digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
        imports.modules.val M.imports)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hopen : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s₀ rawMod imports)
      used rest (.Ok mcp, sOpen))
    (hreplay : parse.artifact.replay sOpen rd rawMod prov = .ok (.Err err, sErr))
    (hrb : parse.artifact.Input.rollback_module_artifact sErr mcp = .ok (r, s')) :
    ∃ ctr',
      ctr ≤ ctr' ∧
      FreshDraw rs.draws iid mcp.publication.owner ∧
      FreshDraw rs.draws iid mcp.module.owner ∧
      mcp.publication.owner.val < mcp.module.owner.val ∧
      (iid, mcp.publication.owner) ∈ rs'.draws ∧
      (iid, mcp.module.owner) ∈ rs'.draws ∧
      ctr' = mcp.module.owner.val ∧
      k₀.toK.FlushOK ∧
      r = .Ok () ∧
      ArenasExtend s₀ s' ∧
      RepM s' k₀.flushed { g₀ with marks := g₀.marks.map EnterViewProof.clearMarkDeps } ctr' := by
  obtain ⟨k, g, ctr', le, _, opened, _⟩ :=
    import_open_module_artifact_sim hrep hinv hmod himps hctr hq hopen
  obtain ⟨freshOut, freshIn, order, outDrawn, inDrawn, drawn, openInv,
    ⟨smIn, smOut, structureEq, innerToken, outerToken, savedGrow, savedRows⟩, openRep⟩ :=
      opened mcp rfl
  obtain ⟨_, tx, _, _, rows, packed, marks, caches⟩ :=
    import_replay_err_frame openRep openInv hmod.indexEq hmod.nameEq hmod.toolchainEq hreplay
  obtain ⟨undone, grow, rep⟩ :=
    restore_open_import openInv openRep structureEq innerToken outerToken savedGrow savedRows
      tx packed marks caches hrb
  exact ⟨ctr', le, freshOut, freshIn, order, outDrawn, inDrawn, drawn,
    openInv.2.2.2.2.2.2.1, undone, grow, rep⟩



section
open Leap.Host.PureRun
open Layered.Check.ModuleCodec

/-- The successful host run visits the same states used by the reader and
publication simulations, with each effectful call retaining its reply slice. -/
private structure ImportSuccessRun
    (input output : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (hash : Array U8 32#usize)
    (provenance : parse.artifact.manifest.Provenance)
    (iid : InputId) (rs : ReplyState) : Type where
  imports : parse.artifact.ResolvedImports
  start : parse.artifact.wire.Reader
  payload : parse.artifact.wire.Reader
  checkpoint : parse.artifact.ModuleCheckpoint
  opened : parse.Input
  replayed : parse.Input
  closed : parse.Input
  rows : parse.artifact.arena.Rows
  addresses : alloc.vec.Vec (Array U8 32#usize × U32)
  packed : parse.artifact.InstalledRows
  ownedName : alloc.sync.Arc Str
  registry : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)
  usedResolve : Cursor pureSignature
  restResolve : Cursor pureSignature
  usedOpen : Cursor pureSignature
  restOpen : Cursor pureSignature
  usedReplay : Cursor pureSignature
  restReplay : Cursor pureSignature
  usedClose : Cursor pureSignature
  restClose : Cursor pureSignature
  usedPack : Cursor pureSignature
  restPack : Cursor pureSignature
  usedInsert : Cursor pureSignature
  restInsert : Cursor pureSignature
  usedPublish : Cursor pureSignature
  restPublish : Cursor pureSignature
  openStart : ReplyState
  openReplies : ReplyState
  hashResult : parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher.hash () bytes = .ok hash
  resolve : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Module.resolve_imports arg input)
    usedResolve restResolve (.Ok imports)
  resolveReplies : SimpleReplies pureSessionProgram.closures (some iid) rs usedResolve openStart
  initReader : parse.artifact.wire.Reader.new bytes = .ok start
  manifest : parse.artifact.manifest.read start arg imports.modules.deref = .ok (.Ok provenance, payload)
  openModule : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact input arg imports)
    usedOpen restOpen (.Ok checkpoint, opened)
  openLegal : SimpleReplies pureSessionProgram.closures (some iid) openStart usedOpen openReplies
  replay : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.replay opened payload arg provenance)
    usedReplay restReplay (.Ok (rows, addresses), replayed)
  replayLegal : Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures (some iid)) usedReplay
  closeModule : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed checkpoint.module)
    usedClose restClose (.Ok (), closed)
  closeStart : ReplyState
  closeEnd : ReplyState
  closeLegal : SimpleReplies pureSessionProgram.closures (some iid) closeStart usedClose closeEnd
  pack : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned closed rows addresses.deref)
    usedPack restPack packed
  packLegal : Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures (some iid)) usedPack
  ownName : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from arg.name = .ok ownedName
  insert : BodyRun
    (Leap.Host.Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3
      closed.views.artifacts arg.index
      (alloc.sync.Arc.new ⟨ownedName, hash, arg.toolchain, provenance, imports.direct, packed⟩))
    usedInsert restInsert registry
  insertLegal : Leap.Host.AllReplies (Leap.Host.PureRun.LegalReply Leap.Statement.pureClosures (some iid)) usedInsert
  publish : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
    { closed with views := { closed.views with artifacts := registry } } checkpoint.publication)
    usedPublish restPublish (.Ok (), output)
  publishStart : ReplyState
  publishEnd : ReplyState
  publishLegal : SimpleReplies pureSessionProgram.closures (some iid) publishStart usedPublish publishEnd

private theorem import_success_run
    {s out : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {hash : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    {iid : InputId} {rs rs' : ReplyState} {used rest : Cursor pureSignature}
    (replies : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (ran : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s arg bytes hash) used rest (.Ok tag, out)) :
    Nonempty (ImportSuccessRun s out arg bytes hash tag iid rs) := by
  rw [Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact.eq_body,
    Leap.Host.Twin.Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Twin.Bodies.L046_0.eq_body] at ran
  obtain ⟨actual, hashAt, hashing⟩ := BodyRun.lift_bind ran
  obtain ⟨marked, compared, checked⟩ := BodyRun.lift_bind hashing
  by_cases differs : marked = true
  · rw [dite_eq_left differs] at checked
    obtain ⟨e, _, result⟩ := Leap.Refinement.Fixpoint.bind_eq_ok (BodyRun.lift checked).1
    cases (Prod.mk.inj (Result.ok_injective result)).1
  · rw [dite_eq_right differs] at checked
    rw [u8_array_ne] at compared
    have hashMatches : actual = hash := of_not_not (by
      intro mismatch
      rw [decide_eq_true mismatch] at compared
      exact differs (Result.ok_injective compared).symm)
    have hashResult := hashMatches ▸ hashAt
    obtain ⟨rResolve, resolveUsed, afterResolve, rfl, resolved, ran⟩ := BodyRun.bind checked
    obtain ⟨resolvedState, resolveReplies, replies⟩ := SimpleReplies.split replies
    cases rResolve with
    | Err _ =>
      cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).1
    | Ok imports =>
      obtain ⟨start, reader, ran⟩ := BodyRun.lift_bind ran
      obtain ⟨⟨rManifest, payload⟩, manifest, ran⟩ := BodyRun.lift_bind ran
      cases rManifest with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).1
      | Ok prov =>
        obtain ⟨⟨rOpen, opened⟩, openUsed, afterOpen, rfl, opening, ran⟩ := BodyRun.bind ran
        obtain ⟨openState, openReplies, replies⟩ := SimpleReplies.split replies
        cases rOpen with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).1
        | Ok checkpoint =>
          obtain ⟨⟨rReplay, replayed⟩, replayUsed, afterReplay, rfl, replay, ran⟩ := BodyRun.bind ran
          obtain ⟨replayState, replayReplies, replies⟩ := SimpleReplies.split replies
          cases rReplay with
          | Err _ =>
            obtain ⟨⟨rRollback, _⟩, _, _, _, _, finish⟩ := BodyRun.bind ran
            cases rRollback <;> cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).1
          | Ok payloadRows =>
            obtain ⟨rows, addresses⟩ := payloadRows
            obtain ⟨⟨rClose, closed⟩, closeUsed, afterClose, rfl, close, ran⟩ := BodyRun.bind ran
            obtain ⟨closeState, closeReplies, replies⟩ := SimpleReplies.split replies
            cases rClose with
            | Err _ =>
              obtain ⟨⟨rRollback, _⟩, _, _, _, _, finish⟩ := BodyRun.bind ran
              cases rRollback <;> cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).1
            | Ok done =>
              cases done
              obtain ⟨packed, packUsed, afterPack, rfl, pack, ran⟩ := BodyRun.bind ran
              obtain ⟨packState, packReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨ownedName, madeName, ran⟩ := BodyRun.lift_bind ran
              obtain ⟨witness, arc, ran⟩ := BodyRun.lift_bind ran
              simp only [lift, Result.ok.injEq] at arc
              subst witness
              obtain ⟨registry, insertUsed, afterInsert, rfl, insert, ran⟩ := BodyRun.bind ran
              obtain ⟨insertState, insertReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨⟨rPublish, published⟩, publish, ran⟩ := BodyRun.bind_lift ran
              cases rPublish with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective ran)).1
              | Ok u =>
                cases u
                have eq := Prod.mk.inj (Result.ok_injective ran)
                have sameOutput : published = out := eq.2
                subst published
                cases core.result.Result.Ok.inj eq.1
                exact ⟨{
                  imports := imports, start := start, payload := payload, checkpoint := checkpoint
                  opened := opened, replayed := replayed, closed := closed, rows := rows, addresses := addresses
                  packed := packed, ownedName := ownedName, registry := registry
                  usedResolve := resolveUsed, restResolve := _, usedOpen := openUsed, restOpen := _
                  usedReplay := replayUsed, restReplay := _, usedClose := closeUsed, restClose := _
                  usedPack := packUsed, restPack := _, usedInsert := insertUsed, restInsert := _
                  usedPublish := afterInsert, restPublish := rest, openStart := resolvedState, openReplies := openState
                  hashResult := hashResult, resolve := resolved, resolveReplies := resolveReplies
                  initReader := reader, manifest := manifest, openModule := opening
                  openLegal := openReplies
                  replay := replay, replayLegal := SimpleReplies.allLegal replayReplies, closeModule := close
                  closeStart := replayState, closeEnd := closeState, closeLegal := closeReplies
                  pack := pack, packLegal := SimpleReplies.allLegal packReplies, ownName := madeName
                  insert := insert, insertLegal := SimpleReplies.allLegal insertReplies, publish := publish
                  publishStart := insertState, publishEnd := rs', publishLegal := replies }⟩
end


private theorem open_module_artifact_ok_guards
    {s s' : parse.Input} {rawMod : parse.artifact.Module} {imports : parse.artifact.ResolvedImports}
    {mcp : parse.artifact.ModuleCheckpoint} {q rest : Cursor pureSignature}
    (hrun : (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact
      s rawMod imports).eval
      (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact
      s rawMod imports).entry q = .ok ((.Ok mcp, s'), rest)) :
    s.transaction_failed = false ∧
    s.views.current = none ∧
    parse.views.Input.has_unowned_declarations s = .ok false := by
  rw [Leap.Host.Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body] at hrun
  obtain ⟨r0, hr0, h1⟩ := Leap.Host.PureRun.body_bind_lift_ok hrun
  cases r0 with
  | Err e =>
    obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h1
    cases (Prod.mk.inj (Result.ok_injective hv)).1
  | Ok _ =>
    have hnf : s.transaction_failed = false := by
      unfold parse.transaction.Input.transaction_ready at hr0
      cases htf : s.transaction_failed
      · rfl
      · simp [htf] at hr0
        obtain ⟨_, _, hr0⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hr0
        cases Result.ok_injective hr0
    obtain ⟨bIn, hbIn, h2⟩ := Leap.Host.PureRun.body_bind_lift_ok h1
    by_cases hbt : bIn = true
    · subst hbt
      rw [dite_eq_left rfl] at h2
      obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h2
      obtain ⟨_, _, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
      cases (Prod.mk.inj (Result.ok_injective hv)).1
    · have hbInF : bIn = false := Bool.eq_false_iff.mpr hbt
      subst hbInF
      rw [dite_eq_right hbt] at h2
      have hcur : s.views.current = none := by
        unfold parse.views.Input.in_module at hbIn
        cases hc : s.views.current
        · rfl
        · simp [hc, core.option.Option.is_some] at hbIn
      obtain ⟨oNat, _, _, h3⟩ := Leap.Host.PureRun.body_bind_ok h2
      obtain ⟨bNe, _, h4⟩ := Leap.Host.PureRun.body_bind_lift_ok h3
      by_cases hbNeT : bNe = true
      · subst hbNeT
        rw [dite_eq_left rfl] at h4
        obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h4
        obtain ⟨_, _, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
        cases (Prod.mk.inj (Result.ok_injective hv)).1
      · rw [dite_eq_right hbNeT] at h4
        obtain ⟨bUn, hbUn, h5⟩ := Leap.Host.PureRun.body_bind_lift_ok h4
        by_cases hbUnT : bUn = true
        · subst hbUnT
          rw [dite_eq_left rfl] at h5
          obtain ⟨hv, _⟩ := Leap.Host.PureRun.body_lift_ok h5
          obtain ⟨_, _, hv⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hv
          cases (Prod.mk.inj (Result.ok_injective hv)).1
        · have hbUnF : bUn = false := Bool.eq_false_iff.mpr hbUnT
          subst hbUnF
          exact ⟨hnf, hcur, hbUn⟩

/-- Reader lemma R (`import_realizes`, `stateful-layer-m6.md` §5.2): simulates the generated
`import_module_artifact` body over `BodyRun` and `SimpleReplies` (BLAKE3 hash check, manifest read,
`open_module_artifact`, `replay`, and inner/outer `commit_artifact_checkpoint`), establishing
`RefsInstalled` and `Realized` at the post-import state. Artifact replay performs no
`builtins::validate` check except on the partial-block recheck (`artifact/decls.rs:704-718, 742`),
so reserved-name safety (`Model.isReservedName`) for the realized entries is supplied by the
producer's `SectionOf` and `KM.Inv` alongside the decoded declaration identities. -/
theorem import_realizes
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {σ : Model.ASection} {prov : parse.artifact.manifest.Provenance}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hmod : DenotesModuleArg s rawMod M)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hhash : blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash)
    (henc : Model.Encodes σ (bytesOfU8List rawBytes.val))
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s rawMod rawBytes rawHash) used rest (.Ok prov, s')) :
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (g' : RepGhost),
      provenanceOfRaw prov = σ.provenance ∧
      k.toK.FlushOK ∧
      Model.RefsInstalled k.flushed M σ ∧
      Model.Realized k.flushed M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      ArenasExtend s s' ∧
      g'.marks = g.marks.map EnterViewProof.clearMarkDeps ∧
      (∀ installed : List Model.MEntry,
        Model.Realized k.flushed M σ ν installed →
        σ.IdentitiesAgree ν (Model.depRowOf k.flushed σ) installed →
        (∀ e ∈ installed, ∀ r ∈ e.rows, Model.isReservedName r.name = true →
          r.unsafeFlag = false ∧ r.partialFlag = false) →
        RepM s'
          { k.flushed with
            entries := k.flushed.entries ++ installed
            artifacts := (M.index, k.flushed.entries.length + installed.length,
              ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
                M.imports.map Prod.fst, Model.rowNamesOf installed⟩) :: k.artifacts }
          g' ctr) := by
  sorry

/-- The decoded reader rows determine the renamed writer entries and their
declaration identities and reserved-name safety. -/
private theorem certified_import_entries
    {k kW : Model.KM} {M MW : Model.ModuleArg} {σ : Model.ASection}
    {ν : Nat → Model.Name} {decoded : List Model.MEntry}
    {secOfHash : Model.Digest → Option Model.ASection} {bytes : List UInt8} {hash : Model.Digest}
    (hinv : Model.KM.Inv k) (hinvW : Model.KM.Inv kW)
    (hquot : QuotEqNameM6 k) (hquotW : QuotEqNameM6 kW) (notRootW : kW.isRoot = false)
    (cert : Model.ArtifactsCertified secOfHash k) (certW : Model.ArtifactsCertified secOfHash kW)
    (checkedW : ∀ e ∈ kW.entries, e.owner = some MW.index → e.checked = true)
    (closureW : ∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW)
    (sectionW : Model.SectionOf kW MW σ)
    (healthy : k.failed = false) (inactive : k.view = none) (owned : Model.NoUnowned k)
    (flushed : k.toK.FlushOK)
    (hashAt : blake3M6 bytes = hash) (encoding : Model.Encodes σ bytes)
    (refs : Model.RefsInstalled k.flushed M σ) (realized : Model.Realized k.flushed M σ ν decoded)
    (noncopy : ∀ e ∈ decoded, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) :
    ∃ φ : Model.Renaming,
      let installed := (kW.entries.filter (·.owner == some MW.index)).map
        (Model.MEntry.renameForImport φ M.index)
      let after : Model.KM :=
        { k.flushed with
          entries := k.flushed.entries ++ installed
          artifacts := (M.index, k.flushed.entries.length + installed.length,
            ⟨M.name, hash, M.toolchain, σ.provenance, M.imports.map Prod.fst,
              Model.rowNamesOf installed⟩) :: k.artifacts }
      Model.Realized k.flushed M σ ν installed ∧
      σ.IdentitiesAgree ν (Model.depRowOf k.flushed σ) installed ∧
      (∀ e ∈ installed, ∀ r ∈ e.rows, Model.isReservedName r.name = true →
        r.unsafeFlag = false ∧ r.partialFlag = false) ∧
      QuotEqNameM6 after ∧ Model.KM.Step blake3M6 k (.importModule M bytes hash) .ok after := by
  have invFlushed := Model.KM.inv_flushed hinv flushed
  have certFlushed := cert.of_flushed
  obtain ⟨bijection, _, readback, parents⟩ :=
    Model.deps_correspond hinvW invFlushed certW certFlushed sectionW refs realized
  obtain ⟨φ, extending, _⟩ := Model.renaming_of_partial bijection parents
  have wire := (readback φ extending).2
  have installed := Model.import_realized_transfer sectionW realized wire
  have identities := Model.import_identities_agree hinvW invFlushed certW certFlushed sectionW refs extending
  have safe := Model.import_reserved_safe (M_W := MW) (M_R := M) (φ := φ) hinvW
  have copies := Model.import_noncopy_transfer (M_R := M) wire noncopy
  have valid := Model.import_entries_valid hinvW hinv certW cert checkedW closureW sectionW refs realized extending
  refine ⟨φ, installed, identities, safe, ?_,
    .importModule healthy inactive owned flushed hashAt encoding refs installed copies valid⟩
  intro e member row rowMem kind family eqName quot
  rcases List.mem_append.mp member with old | new
  · obtain ⟨e₀, e₀Mem, rfl⟩ := List.mem_map.mp old
    exact hquot e₀ e₀Mem row rowMem kind family eqName quot
  · obtain ⟨eW, memberW, rfl⟩ := List.mem_map.mp new
    obtain ⟨rowW, rowMemW, rfl⟩ := List.mem_map.mp rowMem
    cases kindW : rowW.kind <;>
      simp only [Model.Row.rename, Model.Kind.rename, kindW, Model.Kind.quotient.injEq] at quot <;>
      try contradiction
    case quotient kind₀ fam₀ eq₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := quot
      have validW := hquotW eW (List.mem_filter.mp memberW).1 rowW rowMemW kind₀ fam₀ eq₀ kindW
      simp only [notRootW, Bool.false_eq_true, ↓reduceIte] at validW
      obtain ⟨rfl, rfl⟩ := validW
      have quotFixed := φ.fixed `Quot (by simp [Model.fixedNames])
      have eqFixed := φ.fixed `Eq (by simp [Model.fixedNames])
      cases k.isRoot <;> simp [Model.KM.flushed, quotFixed, eqFixed, IsEqName]


section
open Leap.Host Leap.Host.PureRun
open Layered.Check.ModuleCodec

/-- The selected native imports agree with the requested indices, hashes, and
toolchain in the reader's model registry. -/
private theorem import_resolved_matches {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {raw : parse.artifact.Module} {M : Model.ModuleArg}
    {imports : parse.artifact.ResolvedImports}
    (views : RepViews s k rows) (arg : DenotesModuleArg s raw M)
    (resolved : parse.artifact.Module.resolve_imports raw s = .ok (.Ok imports)) :
    imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
    List.Forall₂
      (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
        ∃ model, k.artifactOf imp.1 = some model ∧
          strToUTF8? art.«name» = some model.name ∧
          digestOfArray art.hash = model.hash ∧ model.hash = imp.2 ∧
          digestOfArray art.toolchain = model.toolchain ∧ model.toolchain = M.toolchain)
      imports.modules.val M.imports := by
  obtain ⟨direct, ordered⟩ := resolve_imports_at resolved
  constructor
  · rw [direct, ← arg.importsEq, List.map_map, List.map_map]
    rfl
  · rw [← arg.importsEq]
    -- The raw registry is keyed by the raw U32, before translating to Model.ModIdx.
    apply List.forall₂_map_right_iff.mpr
    have swapped : List.Forall₂ (fun art request => DirectImportAt s raw.toolchain request art)
        imports.modules.val raw.imports.val := List.Forall₂.flip ordered
    apply swapped.imp
    intro art imp ⟨read, hash, toolchain⟩
    change lookupArtifactMap s.views.artifacts imp.module = .ok (some art) at read
    obtain ⟨observed, got, existsModel, relation⟩ := views.artifactsMatch imp.module
    have observedAt : observed = some art := Result.ok_injective (got.symm.trans read)
    subst observed
    obtain ⟨model, atModel⟩ := Option.isSome_iff_exists.mp (existsModel.mp rfl)
    obtain ⟨dn, dh, dt, _, _, _, _⟩ := relation art model rfl atModel
    refine ⟨model, atModel, dn, dh, ?_, dt, ?_⟩
    · exact dh.symm.trans (congrArg digestOfArray hash)
    · exact dt.symm.trans ((congrArg digestOfArray toolchain).trans arg.toolchainEq)

private abbrev ImportError := error_ast.Error error.Diagnostic

private structure ImportOpenRun (s : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (iid : InputId) (rs : ReplyState) : Type where
  imports : parse.artifact.ResolvedImports
  start : parse.artifact.wire.Reader
  payload : parse.artifact.wire.Reader
  tag : parse.artifact.manifest.Provenance
  usedResolve : Cursor pureSignature
  restResolve : Cursor pureSignature
  openStart : ReplyState
  resolve : BodyRun (Twin.Body.Kernel.parse.artifact.Module.resolve_imports arg s)
    usedResolve restResolve (.Ok imports)
  resolveLegal : SimpleReplies pureSessionProgram.closures (some iid) rs usedResolve openStart
  reader : parse.artifact.wire.Reader.new bytes = .ok start
  manifest : parse.artifact.manifest.read start arg imports.modules.deref = .ok (.Ok tag, payload)

private inductive ImportLateFailureRun (s out : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (hash : Array U8 32#usize) (iid : InputId) (rs rs' : ReplyState) : Prop
  | replayRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (mcp : parse.artifact.ModuleCheckpoint) (opened failed : parse.Input)
      (err : ImportError) (status : core.result.Result Unit ImportError)
      (useOpen tailOpen useReplay tailReplay useRollback tailRollback : Cursor pureSignature)
      (openEnd replayEnd : ReplyState)
      (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        useOpen tailOpen (.Ok mcp, opened))
      (openLegal : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart useOpen openEnd)
      (replayRun : BodyRun (Twin.Body.Kernel.parse.artifact.replay opened prepared.payload arg prepared.tag)
        useReplay tailReplay (.Err err, failed))
      (replayLegal : SimpleReplies pureSessionProgram.closures (some iid) openEnd useReplay replayEnd)
      (rollback : BodyRun (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact failed mcp)
        useRollback tailRollback (status, out))
      (rollbackLegal : SimpleReplies pureSessionProgram.closures (some iid) replayEnd useRollback rs')
  | closeRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (mcp : parse.artifact.ModuleCheckpoint) (opened replayed failed : parse.Input)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec (Array U8 32#usize × U32))
      (err : ImportError) (status : core.result.Result Unit ImportError)
      (useOpen tailOpen useReplay tailReplay useClose tailClose useRollback tailRollback : Cursor pureSignature)
      (openEnd replayEnd closeEnd : ReplyState)
      (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        useOpen tailOpen (.Ok mcp, opened))
      (openLegal : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart useOpen openEnd)
      (replayRun : BodyRun (Twin.Body.Kernel.parse.artifact.replay opened prepared.payload arg prepared.tag)
        useReplay tailReplay (.Ok (rows, addresses), replayed))
      (replayLegal : SimpleReplies pureSessionProgram.closures (some iid) openEnd useReplay replayEnd)
      (closeRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed mcp.module)
        useClose tailClose (.Err err, failed))
      (closeLegal : SimpleReplies pureSessionProgram.closures (some iid) replayEnd useClose closeEnd)
      (rollback : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback failed mcp.publication)
        useRollback tailRollback (status, out))
      (rollbackLegal : SimpleReplies pureSessionProgram.closures (some iid) closeEnd useRollback rs')
  | publishRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (mcp : parse.artifact.ModuleCheckpoint) (opened replayed closed : parse.Input)
      (rows : parse.artifact.arena.Rows) (addresses : alloc.vec.Vec (Array U8 32#usize × U32))
      (encoded : parse.artifact.InstalledRows) (rawName : alloc.sync.Arc Str)
      (registry : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed))
      (err : ImportError)
      (useOpen tailOpen useReplay tailReplay useClose tailClose usePack tailPack
        useInsert tailInsert usePublish tailPublish : Cursor pureSignature)
      (openEnd replayEnd closeEnd packEnd insertEnd : ReplyState)
      (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        useOpen tailOpen (.Ok mcp, opened))
      (openLegal : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart useOpen openEnd)
      (replayRun : BodyRun (Twin.Body.Kernel.parse.artifact.replay opened prepared.payload arg prepared.tag)
        useReplay tailReplay (.Ok (rows, addresses), replayed))
      (replayLegal : SimpleReplies pureSessionProgram.closures (some iid) openEnd useReplay replayEnd)
      (closeRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint replayed mcp.module)
        useClose tailClose (.Ok (), closed))
      (closeLegal : SimpleReplies pureSessionProgram.closures (some iid) replayEnd useClose closeEnd)
      (packRun : BodyRun (Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned closed rows addresses.deref)
        usePack tailPack encoded)
      (packLegal : SimpleReplies pureSessionProgram.closures (some iid) closeEnd usePack packEnd)
      (ownsName : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from arg.name = .ok rawName)
      (insertRun : BodyRun
        (Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3
          closed.views.artifacts arg.index
          (alloc.sync.Arc.new ⟨rawName, hash, arg.toolchain, prepared.tag, prepared.imports.direct, encoded⟩))
        useInsert tailInsert registry)
      (insertLegal : SimpleReplies pureSessionProgram.closures (some iid) packEnd useInsert insertEnd)
      (published : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
        { closed with views := { closed.views with artifacts := registry } } mcp.publication)
        usePublish tailPublish (.Err err, out))
      (publishLegal : SimpleReplies pureSessionProgram.closures (some iid) insertEnd usePublish rs')

private inductive ImportFailureRun (s out : parse.Input) (arg : parse.artifact.Module)
    (bytes : Slice U8) (hash : Array U8 32#usize) (iid : InputId) (rs rs' : ReplyState) : Prop
  | beforeOpen (state : out = s)
  | openRefused (prepared : ImportOpenRun s arg bytes iid rs)
      (err : ImportError) (use tail : Cursor pureSignature)
      (opened : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg prepared.imports)
        use tail (.Err err, out))
      (replies : SimpleReplies pureSessionProgram.closures (some iid) prepared.openStart use rs')
  | afterOpen (late : ImportLateFailureRun s out arg bytes hash iid rs rs')

private theorem import_failure_run {s out : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {hash : Array U8 32#usize} {err : ImportError}
    {iid : InputId} {rs rs' : ReplyState} {used rest : Cursor pureSignature}
    (replies : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (ran : BodyRun (Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact s arg bytes hash)
      used rest (.Err err, out)) : ImportFailureRun s out arg bytes hash iid rs rs' := by
  rw [Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact.eq_body,
    Twin.Body.Kernel.parse.artifact.Input.import_hashed_artifact.i3512048904.LeapRefinement.Host.Twin.Bodies.L046_0.eq_body] at ran
  obtain ⟨actual, hashAt, hashing⟩ := BodyRun.lift_bind ran
  obtain ⟨marked, compared, checked⟩ := BodyRun.lift_bind hashing
  by_cases differs : marked = true
  · rw [dite_eq_left differs] at checked
    obtain ⟨e, _, result⟩ := bind_eq_ok (BodyRun.lift checked).1
    exact .beforeOpen (Prod.mk.inj (Result.ok_injective result)).2.symm
  · rw [dite_eq_right differs] at checked
    obtain ⟨status, resolveUsed, afterResolve, rfl, resolved, ran⟩ := BodyRun.bind checked
    obtain ⟨resolvedState, resolveReplies, replies⟩ := SimpleReplies.split replies
    cases status with
    | Err _ =>
      exact .beforeOpen (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).2.symm
    | Ok imports =>
      obtain ⟨start, reader, ran⟩ := BodyRun.lift_bind ran
      obtain ⟨⟨rManifest, payload⟩, manifest, ran⟩ := BodyRun.lift_bind ran
      cases rManifest with
      | Err _ => exact .beforeOpen (Prod.mk.inj (Result.ok_injective (BodyRun.lift ran).1)).2.symm
      | Ok prov =>
        let prep : ImportOpenRun s arg bytes iid rs :=
          ⟨imports, start, payload, prov, resolveUsed, _, resolvedState, resolved, resolveReplies, reader, manifest⟩
        obtain ⟨⟨rOpen, opened⟩, openUsed, afterOpen, rfl, opening, ran⟩ := BodyRun.bind ran
        obtain ⟨openedState, openReplies, replies⟩ := SimpleReplies.split replies
        cases rOpen with
        | Err e =>
          have ⟨eq, empty⟩ := BodyRun.lift ran
          have same : opened = out := (Prod.mk.inj (Result.ok_injective eq)).2
          subst opened
          subst afterOpen
          cases replies
          exact .openRefused prep e _ _ opening openReplies
        | Ok checkpoint =>
          obtain ⟨⟨rReplay, replayed⟩, replayUsed, afterReplay, rfl, replay, ran⟩ := BodyRun.bind ran
          obtain ⟨replayState, replayReplies, replies⟩ := SimpleReplies.split replies
          cases rReplay with
          | Err e =>
            obtain ⟨⟨status, undone⟩, rollbackUsed, afterRollback, rfl, rollback, finish⟩ := BodyRun.bind ran
            obtain ⟨rollbackState, rollbackReplies, replies⟩ := SimpleReplies.split replies
            cases status <;>
              (have ⟨eq, empty⟩ := BodyRun.lift finish
               have same : undone = out := (Prod.mk.inj (Result.ok_injective eq)).2
               subst undone
               subst afterRollback
               cases replies
               exact .afterOpen (.replayRefused prep checkpoint _ _ e _ _ _ _ _ _ _ _ _ opening openReplies
                 replay replayReplies rollback rollbackReplies))
          | Ok decoded =>
            obtain ⟨rows, addresses⟩ := decoded
            obtain ⟨⟨rClose, closed⟩, closeUsed, afterClose, rfl, close, ran⟩ := BodyRun.bind ran
            obtain ⟨closeState, closeReplies, replies⟩ := SimpleReplies.split replies
            cases rClose with
            | Err e =>
              obtain ⟨⟨status, undone⟩, rollbackUsed, afterRollback, rfl, rollback, finish⟩ := BodyRun.bind ran
              obtain ⟨rollbackState, rollbackReplies, replies⟩ := SimpleReplies.split replies
              cases status <;>
                (have ⟨eq, empty⟩ := BodyRun.lift finish
                 have same : undone = out := (Prod.mk.inj (Result.ok_injective eq)).2
                 subst undone
                 subst afterRollback
                 cases replies
                 exact .afterOpen (.closeRefused prep checkpoint _ _ _ rows addresses e _ _ _ _ _ _ _ _ _ _ _ _
                   opening openReplies replay replayReplies close closeReplies rollback rollbackReplies))
            | Ok done =>
              cases done
              obtain ⟨packed, packUsed, afterPack, rfl, pack, ran⟩ := BodyRun.bind ran
              obtain ⟨packState, packReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨ownedName, madeName, ran⟩ := BodyRun.lift_bind ran
              obtain ⟨witness, arc, ran⟩ := BodyRun.lift_bind ran
              simp only [lift, Result.ok.injEq] at arc
              subst witness
              obtain ⟨registry, insertUsed, afterInsert, rfl, insert, ran⟩ := BodyRun.bind ran
              obtain ⟨insertState, insertReplies, replies⟩ := SimpleReplies.split replies
              obtain ⟨⟨rPublish, published⟩, publish, ran⟩ := BodyRun.bind_lift ran
              cases rPublish with
              | Err e =>
                have same : published = out := (Prod.mk.inj (Result.ok_injective ran)).2
                subst published
                exact .afterOpen (.publishRefused prep checkpoint _ _ _ rows addresses packed ownedName registry e
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  opening openReplies replay replayReplies close closeReplies pack packReplies madeName
                  insert insertReplies publish replies)
              | Ok u => cases (Prod.mk.inj (Result.ok_injective ran)).1

private theorem import_open_refusal_model
    {s s' : parse.Input} {k k' : Model.KM} {g g' : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {bytes : List UInt8} {hash : Model.Digest}
    (quot : QuotEqNameM6 k)
    (healthy : k.failed = false)
    (growth : ArenasExtend s s')
    (marks : g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps)
    (outcome : k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed))
    (rep : if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) :
    ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
      (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
      Model.KM.Step blake3M6 k (.importModule M bytes hash) .err k' ∧
      (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) := by
  refine ⟨growth, ?_, marks, ?_, rep⟩
  · rcases outcome with rfl | rfl | ⟨_, rfl⟩
    · exact quot
    · exact quot
    · intro e found row contains q fam eqName kind
      obtain ⟨before, member, rfl⟩ := List.mem_map.mp found
      exact quot before member row contains q fam eqName kind
  · rcases outcome with rfl | rfl | ⟨flushed, rfl⟩
    · exact .importModuleRefusedBefore
    · exact .importModuleRefusedInFlush
    · exact .importModuleRefusedAfter healthy flushed


private theorem import_open_poisoned_same {s out : parse.Input}
    {arg : parse.artifact.Module} {imports : parse.artifact.ResolvedImports}
    {err : ImportError} {used rest : Cursor pureSignature}
    (failed : s.transaction_failed = true)
    (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg imports)
      used rest (.Err err, out)) : out = s := by
  rw [Twin.Body.Kernel.parse.artifact.Input.open_module_artifact.eq_body] at openRun
  obtain ⟨result, ready, openRun⟩ := BodyRun.lift_bind openRun
  unfold parse.transaction.Input.transaction_ready at ready
  simp only [failed, ↓reduceIte] at ready
  obtain ⟨diag, _, ready⟩ := bind_eq_ok ready
  cases Result.ok_injective ready
  exact (Prod.mk.inj (Result.ok_injective (BodyRun.lift openRun).1)).2.symm

private theorem import_open_refused_of_frame
    {s out : parse.Input} {arg : parse.artifact.Module}
    {M : Model.ModuleArg} {imports : parse.artifact.ResolvedImports} {k : Model.KM}
    {bytes : List UInt8} {hash : Model.Digest} {g : RepGhost} {ctr : Nat}
    {err : ImportError} {used rest : Cursor pureSignature}
    (rep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (quot : QuotEqNameM6 k)
    (openRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.open_module_artifact s arg imports)
      used rest (.Err err, out))
    (recover : RepM s k g ctr → ∃ k' g',
      ArenasExtend s out ∧
      (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
      (k' = k ∨ k' = { k with failed := true } ∨ (k.toK.FlushOK ∧ k' = k.flushed)) ∧
      (if k'.failed then RepMFailed out k' g' ctr else RepM out k' g' ctr)) :
    ∃ k' g', ArenasExtend s out ∧ QuotEqNameM6 k' ∧
      (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
      Model.KM.Step blake3M6 k (.importModule M bytes hash) .err k' ∧
      (if k'.failed then RepMFailed out k' g' ctr else RepM out k' g' ctr) := by
  cases healthy : k.failed
  · have ready : RepM s k g ctr := by simpa only [healthy, Bool.false_eq_true, ↓reduceIte] using rep
    obtain ⟨k', g', growth, marks, outcome, represented⟩ := recover ready
    exact ⟨k', g', import_open_refusal_model quot healthy growth marks outcome represented⟩
  · have poisoned : RepMFailed s k g ctr := by simpa only [healthy, ↓reduceIte] using rep
    have same := import_open_poisoned_same poisoned.failed.1 openRun
    subst out
    exact ⟨k, g, .refl _, quot, .inl rfl, .importModuleRefusedBefore, rep⟩


end

/-- Full `import_module_artifact` simulation over `BodyRun` and `SimpleReplies`, combining
`import_realizes` (R) with the DAG writer's certified `SectionOf kW MW σ` and
`Model.Module.ImportSound` (`deps_correspond` + `renaming_of_partial` + `import_entries_valid`) to
step `KM.Step.importModule` on `.Ok` (producing the renaming `φ` and preserving `QuotEqNameM6`),
while covering `.Err` on arbitrary inputs (including poisoned `k.failed = true`, bad bytes, hash
mismatches, or uncertified sections) with no writer-certification premise. -/
theorem import_module_artifact_sim
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawBytes : Slice Std.U8} {rawHash : Array Std.U8 32#usize}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    {secOfHash : Model.Digest → Option Model.ASection}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hcertR : Model.ArtifactsCertified secOfHash k)
    (hmod : DenotesModuleArg s rawMod M)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
      s rawMod rawBytes rawHash) used rest (r, s')) :
    (∀ prov (kW : Model.KM) (MW : Model.ModuleArg) (σ : Model.ASection),
      r = .Ok prov →
      Model.KM.Inv kW → kW.isRoot = false → QuotEqNameM6 kW → Model.ArtifactsCertified secOfHash kW →
      (∀ e ∈ kW.entries, e.owner = some MW.index → e.checked = true) →
      (∀ o, o ∈ Model.closureOfAt kW MW.index ↔ o ∈ Model.closureOf kW MW) →
      Model.SectionOf kW MW σ →
      blake3M6 (bytesOfU8List rawBytes.val) = digestOfArray rawHash →
      Model.Encodes σ (bytesOfU8List rawBytes.val) →
      secOfHash (digestOfArray rawHash) = some σ →
      ∃ (φ : Model.Renaming) (k' : Model.KM) (g' : RepGhost),
        let new := (kW.entries.filter (·.owner == some MW.index)).map
          (Model.MEntry.renameForImport φ M.index)
        k' = { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, digestOfArray rawHash, M.toolchain, σ.provenance,
              M.imports.map Prod.fst, Model.rowNamesOf new⟩) :: k.artifacts } ∧
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        g'.marks = g.marks.map EnterViewProof.clearMarkDeps ∧
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .ok k' ∧
        RepM s' k' g' ctr) ∧
    (∀ err, r = .Err err →
      ∃ (k' : Model.KM) (g' : RepGhost),
        ArenasExtend s s' ∧ QuotEqNameM6 k' ∧
        (g'.marks = g.marks ∨ g'.marks = g.marks.map EnterViewProof.clearMarkDeps) ∧
        Model.KM.Step blake3M6 k (.importModule M (bytesOfU8List rawBytes.val) (digestOfArray rawHash))
          .err k' ∧
        if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr) := by
  constructor
  · intro prov kW MW σ returned invW notRootW quotW certW checkedW closureW sectionW
      hash encoding _certified
    subst r
    obtain ⟨observed⟩ := import_success_run hq hrun
    obtain ⟨ready, current, noUnowned⟩ := open_module_artifact_ok_guards observed.openModule
    have healthy : k.failed = false := by
      cases failed : k.failed
      · rfl
      · simp only [failed, ↓reduceIte] at hrep
        rw [hrep.failed.1] at ready
        cases ready
    simp only [healthy, Bool.false_eq_true, ↓reduceIte] at hrep
    have inactive := hrep.views.viewMatch.1.mp current
    have owned := hrep.views.ownersMatch.1.mp noUnowned
    obtain ⟨ν, decoded, postGhost, _, flushed, refs, realized, noncopy, growth, marks, publish⟩ :=
      import_realizes hrep hinv hmod hctr hq hash encoding hrun
    obtain ⟨φ, installed, identities, safe, quot, step⟩ :=
      certified_import_entries hinv invW hquot quotW notRootW hcertR certW checkedW closureW sectionW
        healthy inactive owned flushed hash encoding refs realized noncopy
    exact ⟨φ, _, postGhost, rfl, growth, quot, marks, step, publish _ installed identities safe⟩
  · intro err result
    subst r
    cases import_failure_run hq hrun with
    | beforeOpen same =>
      subst s'
      exact ⟨k, g, ArenasExtend.refl _, hquot, Or.inl rfl, .importModuleRefusedBefore, hrep⟩
    | openRefused prep refusal usedOpen restOpen openRun openReplies =>
      apply import_open_refused_of_frame hrep hquot openRun
      intro ready
      have resolved := resolve_imports_twin_src (SimpleReplies.allLegal prep.resolveLegal) prep.resolve.truncate
      have direct := import_resolved_matches ready.views hmod resolved
      have safeCounter : ctr = 0 ∨ ∃ v, (iid, v) ∈ prep.openStart.draws ∧ ctr ≤ v.val :=
        hctr.imp id fun ⟨v, mem, lower⟩ => ⟨v, simpleReplies_draws_sub prep.resolveLegal _ mem, lower⟩
      obtain ⟨k', g', ctr', _, grow, _, refused⟩ :=
        import_open_module_artifact_sim ready hinv hmod direct safeCounter openReplies openRun
      obtain ⟨rfl, marks, outcome, rep⟩ := refused refusal rfl
      exact ⟨k', g', grow, marks, outcome, rep⟩
    | afterOpen late =>
      sorry



end Layered.Stateful
