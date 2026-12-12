import Layered.Stateful.ModuleImport

/-! Module flush and query simulations, using the shared returning-run frames (M6 §5.2). -/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical
open Leap.Statement Leap.Host Leap.Host.PureRun

theorem module_supplier {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : RepM s k g ctr) (inv : Model.KM.Inv k) :
    FlushInput s k.toK g ∧ SafeRowsFor s k.toK g := by
  let p := h.packed
  have levelMap : LevelMapBaseOK s.t := fun fm hit => (p.levelMapFlat.flatOK fm hit).1
  exact ⟨⟨h.notFailed,
    ⟨p.terms.phys, p.termNames, p.envRows, p.keys.keys, p.envNames, p.envHandles, p.quotValid,
      p.unleased, p.compactNone, levelMap, p.hintsOK, p.depsTail⟩,
    h.partialShape, h.live, h.marks.journaled, h.caches, h.jobs⟩,
    SafeRowsFor.of_rows h.views.effectiveForward h.views.effectiveBackward (Model.KM.inv_effectiveRows_safe_eq inv)⟩

theorem FlushFrame.modulePhysical {s out : parse.Input} {g : RepGhost}
    (h : FlushFrame s out g) (old : RepPacked s g.rows) : RepPacked out g.rows := by
  let p := h.physical
  let wf := p.terms.store.terms.store
  let keys := p.keys.tables
  have nameCells := arenaCell_agree old.keys.keys.tables.1 keys.1 h.env.2.2.2.2.2.2.1
  obtain ⟨image, identity, extending⟩ := old.baseCoherence
  refine {
    envRows := p.envRows
    keys := ⟨p.keys, fun i nm hit => old.keys.displayUtf8 i nm (by rwa [← nameCells])⟩
    bounded := ⟨wf.packed.bounded, wf.extra.bounded, wf.level_args.bounded, wf.wide_masks.bounded,
      wf.nats.bounded, wf.strs.bounded, wf.free_bounds.bounded, p.terms.levels.mem.bounded,
      keys.1.bounded, keys.2.1.bounded⟩
    terms := ⟨p.terms, h.strings old.terms.strsUtf8⟩
    termNames := p.termNames
    envNames := p.envNames
    envHandles := p.envHandles
    quotValid := p.quotValid
    unleased := p.unleased
    compactNone := p.compactNone
    packedNodesBase := wf.packed.base
    extraBase := wf.extra.base
    levelArgsBase := wf.level_args.base
    wideMasksBase := wf.wide_masks.base
    natsBase := wf.nats.base
    strsBase := wf.strs.base
    freeBoundsBase := wf.free_bounds.base
    levelsBase := p.terms.levels.mem.base
    namesBase := keys.1.base
    nameKeysBase := keys.2.1.base
    levelMapFlat := levelMapOfSameFlat old.levelMapFlat h.mapKeep
    nameMapFlat := h.nameMap.symm ▸ old.nameMapFlat
    nameInternFlat := h.nameIntern.symm ▸ old.nameInternFlat
    declsFlat := h.decls.symm ▸ old.declsFlat
    baseCoherence := ⟨image, h.image image identity, ?_⟩
    ownerMapOK := h.views.symm ▸ old.ownerMapOK
    hintsOK := p.hintIndex
    hintChains := h.hintChains old.hintChains
    hintBasesUnpacked := p.terms.store.hints.hintBasesUnpacked
    depsTail := p.depsTail }
  intro img eq
  exact h.extendsImage img (eq ▸ identity) (extending img eq)

theorem FlushFrame.moduleViews {s out : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} (h : FlushFrame s out g) (old : RepM s k g ctr) : RepViews out k g.rows := by
  exact RepViews.tables_grow old.views h.growth h.views h.root h.decls old.packed.envRows.names
    (arenaLen_le_of_extends old.packed.keys.keys.tables.1 h.physical.keys.tables.1 h.growth.2.2.2.2.1)
    (arenaLen_le_of_extends old.packed.terms.phys.levels.mem h.physical.terms.levels.mem h.growth.2.2.2.1)

theorem moduleViews_failed {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (h : RepViews s k rows) : RepViews s { k with failed := true } rows :=
  { h with rootEq := h.rootEq }

private theorem noUnowned_flushed (k : Model.KM) : Model.NoUnowned k.flushed ↔ Model.NoUnowned k := by
  simp [Model.NoUnowned, Model.KM.flushed]

private theorem effectiveRows_flushed (k : Model.KM) : k.flushed.effectiveRows = k.effectiveRows := by
  simp only [Model.KM.effectiveRows, Model.allRows_flushed]
  rfl

theorem moduleViews_flushed {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (h : RepViews s k rows) : RepViews s k.flushed rows := by
  refine { h with
    ownersMatch := ?_
    viewMatch := ?_
    effectiveForward := ?_
    effectiveBackward := ?_
    maskOwners := ?_
    fixedUnrelocated := ?_
    writerDisplay := ?_ }
  · refine ⟨h.ownersMatch.1.trans (noUnowned_flushed k).symm, ?_⟩
    simpa only [Model.KM.ownerOf_flushed] using h.ownersMatch.2
  · refine ⟨h.viewMatch.1, h.viewMatch.2.1, ?_, ?_⟩
    · intro v hv
      obtain ⟨ord, idx, current, id, index, closure, imports, reach, blocks⟩ := h.viewMatch.2.2.1 v hv
      refine ⟨ord, idx, current, id, index, closure, imports, reach, ?_⟩
      intro native
      obtain ⟨lengths, related⟩ := blocks native
      refine ⟨?_, ?_⟩
      · simpa only [Model.KM.flushed, List.filter_map, List.map_map, Function.comp_def, Model.MEntry.wireRows] using lengths
      · simpa only [Model.KM.flushed, List.filter_map, List.forall₂_map_right_iff, Function.comp_def,
          Model.MEntry.wireRows] using related
    · simpa only [Model.KM.Visible_flushed] using h.viewMatch.2.2.2
  · rw [effectiveRows_flushed]
    exact h.effectiveForward
  · simp only [effectiveRows_flushed]
    exact h.effectiveBackward
  · intro v hv m hm
    simpa only [Model.KM.ownerOf_flushed] using h.maskOwners v hv m hm
  · intro e he
    obtain ⟨e₀, mem, rfl⟩ := List.mem_map.mp he
    exact h.fixedUnrelocated e₀ mem
  · intro v hv native
    simpa only [WriterFixedCopyDisplay, Model.KM.ownerOf_flushed] using h.writerDisplay v hv native

theorem FlushFrame.moduleMarks {s out : parse.Input} {k k' : Model.KM} {g : RepGhost}
    {ctr : Nat} (h : FlushFrame s out g) (old : RepMarksM s k g ctr)
    (model : RepMarksModel k'.toK g)
    (savedViews : ∀ (i : Nat) (m : SavedMark) (mk : Model.Mark), g.marks[i]? = some m → k'.marks[i]? = some mk →
      m.cp.views.current.isSome = mk.view.isSome ∧
      RepViews m.inpC
        { k' with
          entries := k'.entries.take mk.len
          artifacts := k'.artifacts.filter (fun p => p.2.1 ≤ mk.len)
          view := mk.view
          masked := mk.masked } m.rowsC) : RepMarksM out k' g ctr := by
  refine {
    mark := old.mark
    readers := ?_
    transaction := h.transaction.trans old.transaction
    parents := old.parents
    owners := old.owners
    journaled := h.journals
    modules := h.views.symm ▸ old.modules
    ordinals := h.views.symm ▸ old.ordinals
    artifacts := h.views.symm ▸ old.artifacts
    copies := h.views.symm ▸ old.copies
    copyOf := h.views.symm ▸ old.copyOf
    ownerUndo := h.views.symm ▸ old.ownerUndo
    repeatedWF := h.views.symm ▸ old.repeatedWF
    parentsIdentitiesWF := h.views.symm ▸ old.parentsIdentitiesWF
    viewChain := h.views.symm ▸ old.viewChain
    chain := pairwise_append_last_mono old.chain (fun _ hz => hz.trans h.growth.1)
    nameChain := pairwise_append_last_mono old.nameChain (fun _ hz =>
      ⟨hz.1.trans h.growth.2.1.1, hz.2.trans h.growth.2.1.2⟩)
    depUndo := ?_
    outermost := h.dependencyUndo.symm ▸ old.outermost
    depUndoDesc := old.depUndoDesc
    outermostUndo := old.outermostUndo
    constant := ?_
    natives := ?_
    savedBaseLen := fun m hm => (baseLenKept h.termsBacking).trans (old.savedBaseLen m hm)
    savedPackedHints := fun m hm => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, eq, -⟩ := h.termsBacking
      exact eq.trans (old.savedPackedHints m hm)
    savedBaseImage := fun m hm img hi => h.image img (old.savedBaseImage m hm img hi)
    model := model
    markViews := savedViews }
  · rw [h.readers.1, h.readers.2.1, h.readers.2.2]
    exact old.readers
  · intro m hm
    simpa only [DepUndoAt, h.dependencyUndo, h.dependencies] using old.depUndo m hm
  · intro m hm
    simpa only [h.baseVerdicts, h.root, h.threads] using old.constant m hm
  · intro m hm
    simpa only [h.views] using old.natives m hm

private theorem alreadyCheckedModulePrefix {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (old : RepMarksM s k g ctr) {i : Nat} {m : SavedMark} {mk : Model.Mark}
    (hm : g.marks[i]? = some m) (hmk : k.marks[i]? = some mk) :
    k.flushed.entries.take mk.len = k.entries.take mk.len := by
  have hi := (List.getElem?_eq_some_iff.mp hm).1
  have hi' : i < k.toK.marks.length := old.model.lenEq ▸ hi
  have value : k.toK.marks[i]? = some mk.len := by simp [Model.KM.toK, hmk]
  have cut : k.toK.marks[i] = mk.len :=
    Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans value)
  have oldChecked := old.model.markChecked i hi
  change ∀ e ∈ k.toK.entries.take k.toK.marks[i], e.checked = true at oldChecked
  rw [cut] at oldChecked
  simp only [Model.KM.flushed, ← List.map_take]
  conv_rhs => rw [← List.map_id (k.entries.take mk.len)]
  refine List.map_congr_left fun e mem => ?_
  have hentry : e.toEntry ∈ k.toK.entries.take mk.len := by
    simp only [Model.KM.toK, ← List.map_take]
    exact List.mem_map.mpr ⟨e, mem, rfl⟩
  have checked : e.checked = true := oldChecked e.toEntry hentry
  cases e with
  | mk e owner =>
    cases e
    simp_all

theorem FlushFrame.moduleReady {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : FlushFrame s out g) (old : RepM s k g ctr)
    (ready : FlushInput out k.toK.flushed g) : RepM out k.flushed g ctr := by
  have mkModel : RepMarksModel k.flushed.toK g := by
    rw [Model.KM.toK_flushed]
    exact old.marks.model.of_flushed
  have mkOut := h.moduleMarks old.marks mkModel
  refine ⟨ready.notFailed, h.modulePhysical old.packed, ready.partialShape, ready.live,
    moduleViews_flushed (h.moduleViews old), mkOut ?_, ready.caches, ?_⟩
  · intro i m mk hm hmk
    have oldMk : k.marks[i]? = some mk := hmk
    obtain ⟨cur, saved⟩ := old.marks.markViews i m mk hm oldMk
    refine ⟨cur, ?_⟩
    have cut := alreadyCheckedModulePrefix old.marks hm oldMk
    change RepViews m.inpC { k with
      entries := k.flushed.entries.take mk.len
      artifacts := k.artifacts.filter (fun p => p.2.1 ≤ mk.len)
      view := mk.view
      masked := mk.masked } m.rowsC
    rwa [cut]
  · rw [Model.KM.toK_flushed]
    exact ready.jobs

theorem FlushFrame.modulePoisoned {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (h : FlushFrame s out g) (old : RepM s k g ctr)
    (poison : out.transaction_failed = true) : RepMFailed out { k with failed := true } g ctr := by
  have mkModel : RepMarksModel ({ k with failed := true } : Model.KM).toK g :=
    { old.marks.model with lenEq := old.marks.model.lenEq }
  have view := h.moduleViews old
  refine ⟨⟨poison, rfl⟩, h.modulePhysical old.packed, view.effectiveForward, ?_,
    h.moduleMarks old.marks mkModel ?_, h.failedCaches old.caches.constant, view.localFlatNone⟩
  · exact ⟨fun n a hn => (view.displayRouting.2.1 n a hn).1,
      fun d cs hit c mem => (view.displayRouting.2.2.2 d cs hit c mem).1⟩
  · intro i m mk hm hmk
    obtain ⟨cur, saved⟩ := old.marks.markViews i m mk hm hmk
    exact ⟨cur, moduleViews_failed saved⟩

open Leap.Refinement.Fixpoint in

theorem module_flush_post {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {blake3 : List UInt8 → Model.Digest}
    (entry : RepM s k g ctr) (post : FlushPost s out k.toK g r) :
    ∃ k' g',
      Model.KM.Step blake3 k (.session .flush) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s out ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend out s ∧ out.jobs.val = [] ∧ RepM out k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepMFailed out k' g' ctr) := by
  cases r with
  | Ok u =>
    cases u
    obtain ⟨checks, back, empty, ready⟩ := post.success rfl
    exact ⟨k.flushed, g, .flush entry.notFailed.2 checks, post.frame.growth,
      fun _ => ⟨rfl, back, empty, post.frame.moduleReady entry ready⟩,
      fun _ bad => by cases bad⟩
  | Err err =>
    exact ⟨{ k with failed := true }, g, .flushRefused, post.frame.growth,
      (fun bad => by cases bad),
      fun _ hit => ⟨rfl, post.frame.modulePoisoned entry (post.refusal _ hit)⟩⟩

theorem module_query_refusal {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {blake3 : List UInt8 → Model.Digest}
    (entry : RepM s k g ctr) (refusal : QueryRefusal s out k.toK g) (q : Model.Query) :
    ∃ k', Model.KM.Step blake3 k (.session (.query q)) .err k' ∧
      (k'.failed = false → RepM out k' g ctr) ∧ (k'.failed = true → RepMFailed out k' g ctr) := by
  cases refusal with
  | beforeFlush same =>
    subst out
    exact ⟨k, .sessionRefusedBefore (Or.inr (Or.inl ⟨q, rfl⟩)), fun _ => entry,
      fun bad => by rw [entry.notFailed.2] at bad; cases bad⟩
  | inFlush frame poison =>
    exact ⟨{ k with failed := true }, .sessionRefusedInFlush (Or.inl ⟨q, rfl⟩),
      (fun bad => by cases bad), fun _ => frame.modulePoisoned entry poison⟩
  | afterFlush frame checks state =>
    exact ⟨k.flushed, .sessionRefusedAfter (Or.inl ⟨q, rfl⟩) entry.notFailed.2 checks,
      fun _ => frame.moduleReady entry state,
      fun bad => by change k.failed = true at bad; rw [entry.notFailed.2] at bad; cases bad⟩

theorem module_query_answer {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {blake3 : List UInt8 → Model.Digest}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize} {a : parse.query.Answer}
    (entry : RepM s k g ctr) (post : QueryPost s out k.toK g params q n (.Ok a)) :
    ∃ ps mq ma,
      List.Forall₂ (DenotesName out) params.val ps ∧ ps.Nodup ∧
      QueryDenotes out ps n q mq ∧ AnswerDenotes out a ma ∧
      Model.KM.Step blake3 k (.session (.query mq)) (.answer ma) k.flushed ∧ RepM out k.flushed g ctr := by
  obtain ⟨frame, checks, ready, ps, mq, ma, paramsDenote, distinct, qDenotes, aDenotes, answers⟩ :=
    post.answer a rfl
  refine ⟨ps, mq, ma, paramsDenote, distinct, qDenotes, aDenotes,
    .query entry.notFailed.2 checks ?_, frame.moduleReady entry ready⟩
  rwa [Model.KM.toK_flushed]

open Leap.Refinement.Fixpoint
open Leap.Host.Occurrence (Body MBody)

private theorem module_query_post {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {blake3 : List UInt8 → Model.Digest}
    {params : alloc.vec.Vec U32} {q : parse.query.Query} {n : Usize}
    {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    (entry : RepM s k g ctr) (post : QueryPost s out k.toK g params q n r) :
    ∃ k',
      (∀ a, r = .Ok a → ∃ ps mq ma,
        List.Forall₂ (DenotesName out) params.val ps ∧ ps.Nodup ∧
        QueryDenotes out ps n q mq ∧ AnswerDenotes out a ma ∧
        Model.KM.Step blake3 k (.session (.query mq)) (.answer ma) k' ∧ RepM out k' g ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM out k' g ctr) ∧
        (k'.failed = true → RepMFailed out k' g ctr)) := by
  cases r with
  | Ok a =>
    exact ⟨k.flushed, fun ans eq => by cases eq; exact module_query_answer entry post,
      (fun _ bad => by cases bad)⟩
  | Err err =>
    let query : Model.Query := .whnf [] (.sort .zero) 0
    obtain ⟨k', step, ready, poison⟩ := module_query_refusal entry (post.refusal err rfl) query
    exact ⟨k', (fun _ bad => by cases bad), fun _ _ => ⟨⟨query, step⟩, ready, poison⟩⟩

/-- Lifted `parse.Input.flush` simulation under `RepM` over `BodyRun` and `SimpleReplies`: steps
`KM.Step.flush` / `flushRefused`, preserving `RepViews` and `RepMarksM`. -/
theorem flush_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    ∃ k' g',
      Model.KM.Step blake3 k (.session .flush) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr) := by
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have legal := (poolHandleFrame (flush_balanced s) hrun hq).2
  exact module_flush_post hrep (flush_with_order_simP entry rows hinv.base rfl legal hrun)

/-- Lifted `whnf_under` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem whnf_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under s params e n) used rest (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.whnf ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have legal := (poolHandleFrame (query_balanced s params (.Whnf e) n) hb hq).2
  have post := query_simP entry rows hinv.base rfl legal hb
  obtain ⟨k', hok, herr⟩ := module_query_post (blake3 := blake3) hrep post
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', g, post.growth, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only [QueryDenotes] at hmq
        rename_i ps' tm m
        obtain ⟨h1, htm, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only [AnswerDenotes] at hmans
        exact ⟨ps', tm, _, hps, hnd, htm, hmans, hstep, hrep'⟩
      · intro err hr
        cases hr
    | DefEq b => simp at hf
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', g, post.growth, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

/-- Lifted `infer_under` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem infer_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {e : U32} {n : Usize}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under s params e n) used rest (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ res, r = .Ok res →
        ∃ ps tm resTm,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' e tm ∧ DenotesTerm s' res resTm ∧
          Model.KM.Step blake3 k (.session (.query (.infer ps tm n.val))) (.answer (.term resTm)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have legal := (poolHandleFrame (query_balanced s params (.Infer e) n) hb hq).2
  have post := query_simP entry rows hinv.base rfl legal hb
  obtain ⟨k', hok, herr⟩ := module_query_post (blake3 := blake3) hrep post
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', g, post.growth, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only [QueryDenotes] at hmq
        rename_i ps' tm m
        obtain ⟨h1, htm, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only [AnswerDenotes] at hmans
        exact ⟨ps', tm, _, hps, hnd, htm, hmans, hstep, hrep'⟩
      · intro err hr
        cases hr
    | DefEq b => simp at hf
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', g, post.growth, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

/-- Lifted `is_def_eq_under` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem is_def_eq_under_repM_sim {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {params : alloc.vec.Vec U32} {a b : U32} {n : Usize}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under s params a b n) used rest (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (∀ eq, r = .Ok eq →
        ∃ ps ta tb,
          List.Forall₂ (DenotesName s') params.val ps ∧ ps.Nodup ∧
          DenotesTerm s' a ta ∧ DenotesTerm s' b tb ∧
          Model.KM.Step blake3 k (.session (.query (.defEq ps ta tb n.val))) (.answer (.flag eq)) k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ q, Model.KM.Step blake3 k (.session (.query q)) .err k') ∧
        (k'.failed = false → RepM s' k' g' ctr) ∧
        (k'.failed = true → RepMFailed s' k' g' ctr)) := by
  obtain ⟨⟨rq, sq⟩, hb, hf⟩ := BodyRun.bind_lift hrun
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have legal := (poolHandleFrame (query_balanced s params (.DefEq a b) n) hb hq).2
  have post := query_simP entry rows hinv.base rfl legal hb
  obtain ⟨k', hok, herr⟩ := module_query_post (blake3 := blake3) hrep post
  cases rq with
  | Ok ans =>
    cases ans with
    | Term w => simp at hf
    | DefEq b0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
      refine ⟨k', g, post.growth, ?_, ?_⟩
      · intro res hres
        cases hres
        obtain ⟨ps, mq, mans, hps, hnd, hmq, hmans, hstep, hrep'⟩ := hok _ rfl
        cases mq <;> simp only [QueryDenotes] at hmq
        rename_i ps' ta tb m
        obtain ⟨h1, hta, htb, h3⟩ := hmq
        subst h1 h3
        cases mans <;> simp only [AnswerDenotes] at hmans
        subst hmans
        exact ⟨ps', ta, tb, hps, hnd, hta, htb, hstep, hrep'⟩
      · intro err hr
        cases hr
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hf)
    refine ⟨k', g, post.growth, ?_, ?_⟩
    · intro res hres
      cases hres
    · intro err hr
      cases hr
      exact herr _ rfl

end Layered.Stateful
