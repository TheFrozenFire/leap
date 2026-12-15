module

public import LeapRefinement.Host.PageCacheCells
public import LeapRefinement.Host.PagesRelCoarse
public import LeapRefinement.Host.SessionPoolBody
public import LeapRefinement.Host.SessionPoolCells
public import LeapRefinement.Host.EntrySameHistories
public import LeapRefinement.Host.Twin.Ops
public import LeapRefinement.Host.SiteCode
public import LeapRefinement.Host.FinePages
meta import LeapRefinement.Host.ReadsCores
meta import LeapRefinement.Host.DerivePagesRel

/-!
# Polymorphic page-cache operation lemmas and `Body.RelOK` expansion bridge

Provides:
1. `Body.stepsTo_to_eval`, `StepsTo.expand_relOK`, and `SameHistories` bridges connecting
   realized `Generated` executions to expanded coarse `Body.RelOK` invariants.
2. Polymorphic `Body` templates for the 7 page-cache `Twin.fineOp` operations and 2 `OnceLock`
   initializers over `k : PageRecordKind` (zero monomorphization hashes), with definitional
   equalities `Twin.fineOp ... = ...Body` and `onceLockInitCode ... = ...Body`.
3. `ReadsWithin` exclusion lemmas for page-cache and channel sites across `Twin.fineOp`,
   `siteEntryCode`, `stagedDropEntryCode`, and `threadEntryCode` (`serveLoop_stepsTo_workRun`).
4. Per-operation prefix (`StepsTo`) and completion (`eval`) invariants proved polymorphically over
   `k : PageRecordKind`.
-/

@[expose] public section

namespace Leap.Host.PagesRel

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.Generated Leap.Host.Transfer
open Leap.Host.FinePages Leap.Statement Leap.EndStatement

/-! ### 1. `StepsTo`, `Body.RelOK` expansion bridge, and `SameHistories` helpers -/

/-- Any `StepsTo` ending at a `.done v` frame evaluates `b.eval` to `ok (v, mid)`. -/
theorem Body.stepsTo_to_eval {σ : Signature} {α : Type} (b : Body σ α) :
    ∀ {f g : b.Frame} {q mid : Cursor σ} {v : α},
      StepsTo b.step f q g mid → b.next g = .done v → b.eval f q = ok (v, mid) := by
  intro f g q mid v h
  induction h with
  | refl f q =>
    intro hd
    change repeatCore b.step f q = ok (v, q)
    rw [repeatCore]
    simp [Body.step, hd, pureCore]
  | @step f f₁ g q q₁ mid h1 _ ih =>
    intro hd
    change repeatCore b.step f q = ok (v, mid)
    rw [repeatCore]
    simpa [h1, Body.eval] using ih hd

/-- A `StepsTo` from `f` to a `.done` frame is deterministic when consuming the same prefix. -/
theorem stepsTo_done_unique {σ : Signature} {α : Type} {b : Body σ α} :
    ∀ {f f₁ f₂ : b.Frame} {pre suf₁ suf₂ : Cursor σ} {v₁ v₂ : α},
      StepsTo b.step f (pre ++ suf₁) f₁ suf₁ → b.next f₁ = .done v₁ →
      StepsTo b.step f (pre ++ suf₂) f₂ suf₂ → b.next f₂ = .done v₂ →
      v₁ = v₂ := by
  intro f f₁ f₂ pre suf₁ suf₂ v₁ v₂ h₁ hd₁ h₂ hd₂
  have hev₁ := Body.stepsTo_to_eval b h₁ hd₁
  have hev₂ := Body.stepsTo_to_eval b h₂ hd₂
  obtain ⟨p₁, hp₁, he₁⟩ := Body.eval_truncate b hev₁
  obtain ⟨p₂, hp₂, he₂⟩ := Body.eval_truncate b hev₂
  have h1 : p₁ = pre := List.append_cancel_right hp₁.symm
  have h2 : p₂ = pre := List.append_cancel_right hp₂.symm
  subst h1; subst h2
  rw [he₁] at he₂
  exact (Prod.mk.inj (Result.ok_injective he₂)).1

private theorem StepsTo.expand_relOK_aux {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {A : (k : σ.Site) → σ.Arg k → Prop}
    {R : (k : σ.Site) → σ.Arg k → σ.Reply k → Prop}
    {Q : α → Prop}
    (hrel : Body.RelOK A R Q b)
    {q_orig : Cursor τ}
    (hop : ∀ (k : σ.Site) (a : σ.Arg k) (pre_op : Cursor τ) (v : σ.Reply k),
      (∃ u w, q_orig = u ++ pre_op ++ w) → A k a →
      (op k a).eval (op k a).entry pre_op = ok (v, []) → R k a v) :
    ∀ {fr₀ fr : (b.expand op).Frame} {q mid : Cursor τ},
      StepsTo (b.expand op).step fr₀ q fr mid →
      q <:+ q_orig →
      (match fr₀ with
       | .caller f₀ => Body.ReachesWith R b f₀
       | .inOp k a res g₀ =>
           ∃ f₀ q_op, Body.ReachesWith R b f₀ ∧ b.next f₀ = .read k a res ∧
             q_op <:+ q_orig ∧ StepsTo (op k a).step (op k a).entry q_op g₀ q) →
      match fr with
      | .caller f => Body.ReachesWith R b f
      | .inOp k a res g =>
          ∃ f₀ q_op, Body.ReachesWith R b f₀ ∧ b.next f₀ = .read k a res ∧
            q_op <:+ q_orig ∧ StepsTo (op k a).step (op k a).entry q_op g mid := by
  intro fr₀ fr q mid h
  induction h with
  | refl _ _ =>
    intro _ hinv; exact hinv
  | @step fr₀ fr₁ fr q q₁ mid hs _ ih =>
    intro hq_suf hinv
    have hq₁_suf : q₁ <:+ q_orig := (Body.step_suffix (b.expand op) _ hs).trans hq_suf
    cases fr₀ with
    | caller f₀ =>
      unfold Body.step at hs
      simp only [Body.expand] at hs
      cases hn : b.next f₀ with
      | reduce f' =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        exact ih hq₁_suf (Body.ReachesWith.reduce hinv hn)
      | read k a res =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        exact ih hq₁_suf ⟨f₀, q, hinv, hn, hq_suf, .refl _ _⟩
      | done _ => simp [hn, pureCore] at hs
      | fail _ => simp [hn] at hs
      | diverge => simp [hn] at hs
      | unwind _ => simp [hn] at hs
      | abort _ => simp [hn] at hs
    | inOp k a res g₀ =>
      obtain ⟨f₀, q_op, hf₀, hread, hqop_suf, hst⟩ := hinv
      unfold Body.step at hs
      simp only [Body.expand] at hs
      cases hn : (op k a).next g₀ with
      | reduce g' =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        exact ih hq₁_suf ⟨f₀, q_op, hf₀, hread, hqop_suf,
          hst.trans (.step (by simp [Body.step, hn, pureCore]) (.refl _ _))⟩
      | read k' a' res' =>
        simp only [hn, bindCore] at hs
        obtain ⟨⟨v, r'⟩, htr, hpc⟩ := bind_eq_ok hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hpc)
        cases Sum.inr.inj hfr
        exact ih hq₁_suf ⟨f₀, q_op, hf₀, hread, hqop_suf,
          hst.trans (.step (by simp [Body.step, hn, bindCore, htr, pureCore]) (.refl _ _))⟩
      | done v =>
        simp only [hn, pureCore] at hs
        obtain ⟨hfr, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        cases Sum.inr.inj hfr
        have hev_full := Body.stepsTo_to_eval (op k a) hst hn
        obtain ⟨pre_op, hqop_eq, hev_pre⟩ := Body.eval_truncate (op k a) hev_full
        obtain ⟨u, hu⟩ := hqop_suf
        have hslice : ∃ u w, q_orig = u ++ pre_op ++ w :=
          ⟨u, q, by rw [← hu, hqop_eq, List.append_assoc]⟩
        have hA : A k a := hrel.1 f₀ k a res hf₀ hread
        have hR : R k a v := hop k a pre_op v hslice hA hev_pre
        exact ih hq₁_suf (Body.ReachesWith.read hf₀ hread hR)
      | fail _ => simp [hn] at hs
      | diverge => simp [hn] at hs
      | unwind _ => simp [hn] at hs
      | abort _ => simp [hn] at hs

/-- Connecting `Body.RelOK A R Q b` with any realized execution `StepsTo (b.expand op).step` from
entry: every `.caller` frame satisfies `Body.ReachesWith R b f`, and every `.inOp k a res g`
frame satisfies `A k a` with a realized sub-execution `StepsTo (op k a).step` on a suffix of `q`. -/
theorem StepsTo.expand_relOK {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {A : (k : σ.Site) → σ.Arg k → Prop}
    {R : (k : σ.Site) → σ.Arg k → σ.Reply k → Prop}
    {Q : α → Prop}
    (hrel : Body.RelOK A R Q b)
    {q mid : Cursor τ} {fr : (b.expand op).Frame}
    (hop : ∀ (k : σ.Site) (a : σ.Arg k) (pre_op : Cursor τ) (v : σ.Reply k),
      (∃ u w, q = u ++ pre_op ++ w) → A k a →
      (op k a).eval (op k a).entry pre_op = ok (v, []) → R k a v)
    (h : StepsTo (b.expand op).step (.caller b.entry) q fr mid) :
    match fr with
    | .caller f => Body.ReachesWith R b f
    | .inOp k a _ g =>
        A k a ∧ ∃ q_op, q_op <:+ q ∧ StepsTo (op k a).step (op k a).entry q_op g mid := by
  have haux := StepsTo.expand_relOK_aux hrel hop h (List.suffix_refl q) .entry
  cases fr with
  | caller f => exact haux
  | inOp k a res g =>
    obtain ⟨f₀, q_op, hf₀, hread, hsuf, hst⟩ := haux
    exact ⟨hrel.1 f₀ k a res hf₀ hread, q_op, hsuf, hst⟩

/-- Transport a `BodyPrefix` ending at a `.read` along `Body.SameHistories` into a `StepsTo` on
the target body. -/
theorem sameHistories_prefix_read {α : Type} {b b' : Body Generated.signature α}
    (hsame : Body.SameHistories b b')
    {evs : List BindEvent} {f : b.Frame} {k : Generated.Site} {a : Generated.Arg k} {res}
    (hpref : BodyPrefix b (.running b.entry) evs (.running f))
    (hread : b.next f = .read k a res) :
    ∃ g res', StepsTo b'.step b'.entry (evs.filterMap BindEvent.reply) g [] ∧
      b'.next g = .read k a res' := by
  have hsh : b.Shows evs (.read k a) :=
    ⟨f, hpref, .inl ⟨0, f, .refl f, by simp [hread, Next.shown]⟩⟩
  obtain ⟨f', hpf', hrest⟩ := (hsame evs (.read k a)).mp hsh
  rcases hrest with ⟨n, g, hred, hshown⟩ | ⟨hne, -⟩
  · cases hgn : b'.next g with
    | read k' a' res' =>
      simp only [hgn, Next.shown, Option.some.injEq] at hshown
      cases hshown
      have htot : BodyPrefix b' (.running b'.entry) evs (.running g) :=
        (hpf'.append hred.toPrefix).congr_events (by simp)
      have hst := BodyPrefix.to_stepsTo htot []
      simp only [CursorState.frame, List.append_nil] at hst
      exact ⟨g, res', hst, hgn⟩
    | _ => simp [hgn, Next.shown] at hshown
  · cases hne

/-- Transport a `FinishedFrom` along `Body.SameHistories` into `b'.eval = ok (v, [])`. -/
theorem sameHistories_finished_eval {α : Type} {b b' : Body Generated.signature α}
    (hsame : Body.SameHistories b b')
    {evs : List BindEvent} {s : CursorState b.Frame} {v : α}
    (hpref : BodyPrefix b (.running b.entry) evs s)
    (hfin : FinishedFrom b s [] v) :
    b'.eval b'.entry (evs.filterMap BindEvent.reply) = ok (v, []) := by
  obtain ⟨f, hpf2, hd⟩ := hfin
  have hfin_b : b.finished evs v :=
    ⟨f, (hpref.append hpf2).congr_events (by simp), hd⟩
  obtain ⟨g, hpf', hdg⟩ := hsame.finished_iff.mp hfin_b
  have hst := BodyPrefix.to_stepsTo hpf' []
  simp only [CursorState.frame, List.append_nil] at hst
  exact Body.stepsTo_to_eval b' hst hdg

/-- Any `.read` frame of `b.expand op` is an `.inOp` frame reading the same site inside `op`. -/
theorem expand_next_read {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {fr : (b.expand op).Frame} {k' : τ.Site} {a' : τ.Arg k'} {res'}
    (h : (b.expand op).next fr = .read k' a' res') :
    ∃ (k : σ.Site) (a : σ.Arg k) (res : σ.Reply k → b.Frame) (g : (op k a).Frame)
      (res_g : τ.Reply k' → (op k a).Frame),
      fr = .inOp k a res g ∧ (op k a).next g = .read k' a' res_g := by
  cases fr with
  | caller f =>
    simp only [Body.expand] at h
    cases hn : b.next f <;> simp [hn] at h
  | inOp k a res g =>
    simp only [Body.expand] at h
    cases hn : (op k a).next g with
    | read k1 a1 r1 =>
      simp only [hn] at h
      cases h
      exact ⟨k, a, res, g, r1, rfl, hn⟩
    | _ => simp [hn] at h

/-- Any `.done v` frame of `b.expand op` is a `.caller f` frame with `b.next f = .done v`. -/
theorem expand_next_done {σ τ : Signature} {α : Type} {b : Body σ α}
    {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}
    {fr : (b.expand op).Frame} {v : α}
    (h : (b.expand op).next fr = .done v) :
    ∃ f, fr = .caller f ∧ b.next f = .done v := by
  cases fr with
  | caller f =>
    simp only [Body.expand] at h
    cases hn : b.next f with
    | done v' =>
      simp only [hn] at h
      cases h
      exact ⟨f, rfl, hn⟩
    | _ => simp [hn] at h
  | inOp k a res g =>
    simp only [Body.expand] at h
    cases hn : (op k a).next g <;> simp [hn] at h

/-! ### 2. Polymorphic templates for page-cache, `catchWorker`, and `arcGetMut` fine bodies -/

/-- Generated site corresponding to each `CatchKind`. -/
def catchGenSite : CatchKind → Generated.Site
  | .workerCursor => .catchWorker_parse_worker_entry_0
  | .workerShared => .catchWorker_parse_worker_entry_1
  | .recheck => .catchWorker_parse_Input_recheck_0

/-- `OpeningArc` corresponding to each `PureArcKind`. -/
def pureArcOpening : PureArcKind → OpeningArc
  | .levelInterner => .levelInterner
  | .levelBase => .levelBase
  | .nameBase => .nameBase
  | .nameKeyBase => .nameKeyBase
  | .declMap => .declMap
  | .nameMap => .nameMap
  | .packedBase => .packedBase
  | .pairBase => .pairBase
  | .levelArgsBase => .levelArgsBase
  | .wideMasksBase => .wideMasksBase
  | .natsBase => .natsBase
  | .strsBase => .strsBase
  | .hintMap => .hintMap
  | .flatLevel => .flatLevel
  | .flatDecl => .flatDecl
  | .flatName => .flatName
  | .flatU32 => .flatU32
  | .flatNameKey => .flatNameKey
  | .flatNativeModule => .flatNativeModule
  | .flatArtifact => .flatArtifact
  | .flatCopies => .flatCopies

theorem twin_fineOp_catchWorker_workerCursor_eq (s : parse.WorkerState parse.Cursor)
    (o : parse.Progress) (f : Unit) :
    Twin.fineOp (.catchWorker .workerCursor) (s, o, f) =
      Body.read (σ := Generated.signature) .catchWorker_parse_worker_entry_0 (s, o, f) := rfl

theorem twin_fineOp_catchWorker_workerShared_eq (s : parse.WorkerState parse.Shared)
    (o : parse.Progress) (f : Unit) :
    Twin.fineOp (.catchWorker .workerShared) (s, o, f) =
      Body.read (σ := Generated.signature) .catchWorker_parse_worker_entry_1 (s, o, f) := rfl

theorem twin_fineOp_catchWorker_recheck_eq (s : parse.RecheckState)
    (o : parse.Progress) (f : Unit) :
    Twin.fineOp (.catchWorker .recheck) (s, o, f) =
      Body.read (σ := Generated.signature) .catchWorker_parse_Input_recheck_0 (s, o, f) := rfl

theorem twin_fineOp_arcGetMut_eval (k : PureArcKind) (a : PureSite.Arg (.arcGetMut k))
    {q rest : Cursor Generated.signature} {r : PureSite.Reply (.arcGetMut k)}
    (h : (Twin.fineOp (.arcGetMut k) a).eval (Twin.fineOp (.arcGetMut k) a).entry q = ok (r, rest)) :
    ∃ t, q = ⟨.exclusive (pureArcOpening k), (by cases k <;> exact a), (by cases k <;> exact r), t⟩ :: rest := by
  cases k <;> exact FinePages.gread_ok h

/-- Shared `OnceLock::new` collection loop used by `pagesNew`, `pagesRenewed`, and
`onceLockInitCode k .super`. -/
noncomputable def onceLockVecLoopM (k : PageRecordKind) (lv : OnceLockLevel) :
    ∀ _ : Unit,
      core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit ×
        alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)) →
      MBody Generated.signature Unit
        (fun _ => core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit ×
          alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)))
        (fun _ => alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)))
        (alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k))) :=
  fun _ p =>
    ((MBody.lift ((core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize).next p.1.iter)).bind
      fun a =>
      Option.casesOn a.1
        (MBody.lift (ok (none, { iter := a.2, f := p.1.f })))
        fun _ =>
        (MBody.ofBody ((Body.read (Generated.Site.onceLockNew k lv) ()).bind fun ol =>
          Body.lift (ok (ol, p.1.f)))).bind fun a_1 =>
          MBody.lift (let (y, nextF) := a_1; ok (some y, { iter := a.2, f := nextF }))).bind
      fun a =>
      Option.casesOn a.1 (MBody.lift (ok p.2)) fun val =>
        (MBody.lift (p.2.push val)).bind fun acc =>
          MBody.call () (a.2, acc)

/-- Polymorphic template for `Twin.fineOp (.pagesShare k) p`. -/
noncomputable def pagesShareBody (k : PageRecordKind) (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  Body.lift (storage.page_cache.Pages.share p)

/-- Polymorphic template for `Twin.fineOp (.pagesIsShared k) p`. -/
noncomputable def pagesIsSharedBody (k : PageRecordKind) (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature Bool :=
  (Body.read (σ := Generated.signature) (.arcStrongCount (.cache k)) p.cache).bind fun (i : Usize) =>
    Body.lift (ok (decide (i > 1#usize)))

/-- Polymorphic template for `Twin.fineOp (.pagesBytes k) p`. -/
noncomputable def pagesBytesBody (k : PageRecordKind) (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature Usize :=
  (Body.lift (lift p.cache.deref)).bind fun c =>
    (Body.read (σ := Generated.signature) (.mutexLock (.residents k)) c.residents).bind
      fun (r : core.result.Result (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
            (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
      (Body.lift (core.result.Result.unwrap
        (std.sync.poison.PoisonError.Insts.CoreFmtDebug
          (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))) r)).bind
        fun residents =>
        (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref residents)).bind
          fun r1 =>
          (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k)) residents).bind
            fun (_ : Unit) => Body.lift (ok r1.bytes)

/-- Polymorphic template for `Twin.fineOp (.pagesGet k) (p, i)`. -/
noncomputable def pagesGetBody (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (i : Usize) : Body Generated.signature k.Elem :=
  (Body.lift (lift p.cache.deref)).bind fun c =>
    (Body.lift (i / storage.page_cache.PAGE)).bind fun page =>
      (Body.lift (page / storage.page_cache.SUPER_PAGES)).bind fun super_idx =>
        (Body.lift (page % storage.page_cache.SUPER_PAGES)).bind fun sub_idx =>
          (Body.lift (c.cache.index_usize super_idx)).bind fun ol =>
            (Body.read (σ := Generated.signature) (.onceLockGetOrInit k .super) (ol, super_idx, c)).bind
              fun (sub : OnceLockLevel.super.Value k) =>
              (Body.lift (sub.index_usize sub_idx)).bind fun ol1 =>
                (Body.read (σ := Generated.signature) (.onceLockGetOrInit k .page) (ol1, c, page)).bind
                  fun (values : OnceLockLevel.page.Value k) =>
                  Body.lift do
                    let i1 ← i % storage.page_cache.PAGE
                    values.index_usize i1

/-- Polymorphic template for `Cache::new` shared by `pagesNew` and `pagesRenewed`. -/
noncomputable def cacheNewBody (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    Body Generated.signature (storage.page_cache.Cache k.Elem) :=
  (Body.lift (core.num.Usize.div_ceil len storage.page_cache.PAGE)).bind fun num_pages =>
    (Body.lift (core.num.Usize.div_ceil num_pages storage.page_cache.SUPER_PAGES)).bind fun num_super =>
      (Body.lift (alloc.collections.vec_deque.VecDequeTGlobal.new (Usize × Usize))).bind fun vd =>
        (Body.lift (alloc.collections.vec_deque.VecDequeTGlobal.new (Usize × Usize))).bind fun vd1 =>
          (Body.lift (std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
            Usize (Slice k.Elem) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault)).bind fun hm =>
            (Body.read (σ := Generated.signature) (.mutexNew (.residents k))
              { bytes := 0#usize, active := vd, probation := vd1,
                probation_bytes := 0#usize, parked := hm }).bind
              fun (m : std.sync.poison.mutex.Mutex (storage.page_cache.Residents k.Elem)) =>
              (Body.lift (ok (core.iter.adapters.map.Map.mk
                (core.ops.range.Range.mk 0#usize num_super) ()))).bind fun m1 =>
                ((Body.lift (ok m1)).bind fun it =>
                  (Body.mutual (onceLockVecLoopM k .super) ()
                    (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))).bind
                    fun v => Body.lift (ok v.slice)).bind fun s =>
                  Body.lift (ok (storage.page_cache.Cache.mk m img len num_pages s))

/-- Polymorphic template for `Twin.fineOp (.pagesNew k) (img, len)`. -/
noncomputable def pagesNewBody (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  (cacheNewBody k img len).bind fun c =>
    Body.lift do
      let a ← lift (alloc.sync.Arc.new c)
      ok { cache := a }

/-- Polymorphic template for `Twin.fineOp (.pagesRenewed k) p`. -/
noncomputable def pagesRenewedBody (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  (Body.lift (lift p.cache.deref)).bind fun c =>
    (Body.lift (lift c.image.clone)).bind fun a =>
      (Body.lift (lift p.cache.deref)).bind fun c1 =>
        (cacheNewBody k a c1.len).bind fun c2 =>
          Body.lift do
            let a1 ← lift (alloc.sync.Arc.new c2)
            ok { cache := a1 }

/-- Polymorphic template for `take_slot` inside `pagesTrim`. -/
noncomputable def takeSlotBody (k : PageRecordKind)
    (cache : Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
    (page : Usize) :
    Body Generated.signature
      (Option (Slice k.Elem) × Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :=
  (Body.lift (page / storage.page_cache.SUPER_PAGES)).bind fun i =>
    (Body.lift (cache.index_mut_usize i)).bind fun a =>
      (Body.read (σ := Generated.signature) (.onceLockGetMut k) a.1).bind
        fun (a_3 : Option (OnceLockLevel.super.Value k) ×
          (Option (OnceLockLevel.super.Value k) → std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) =>
        Option.casesOn a_3.1
          ((Body.read (σ := Generated.signature) (.onceLockGetMutBack k) (a_3.2, none)).bind
            fun (a_4 : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) =>
            Body.lift (have cache1 := a.2 a_4; ok (none, cache1)))
          fun val =>
          (Body.lift (page % storage.page_cache.SUPER_PAGES)).bind fun i1 =>
            (Body.lift (val.index_mut_usize i1)).bind fun a_4 =>
              (Body.read (σ := Generated.signature) (.onceLockTake k) a_4.1).bind
                fun (a_5 : Option (OnceLockLevel.page.Value k) ×
                  std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)) =>
                (Body.read (σ := Generated.signature) (.onceLockGetMutBack k) (a_3.2, some (a_4.2 a_5.2))).bind
                  fun (a_6 : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) =>
                  Body.lift (have cache1 := a.2 a_6; ok (a_5.1, cache1))

/-- First loop of `trim_residents` (`trim_residents_loop0`). -/
noncomputable def trimLoop0M (k : PageRecordKind) :
    ∀ _ : Unit,
      storage.page_cache.Residents k.Elem ×
        Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize →
      MBody Generated.signature Unit
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize)
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
        (storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :=
  fun _ p =>
    if _ : p.1.bytes > p.2.2 then
      (MBody.lift p.1.probation.pop_front).bind fun a =>
        Option.casesOn a.1
          ((MBody.lift p.1.active.pop_front).bind fun a_1 =>
            (MBody.lift (core.option.Option.unwrap a_1.1)).bind fun a_2 =>
              (MBody.ofBody (takeSlotBody k p.2.1 a_2.1)).bind fun a_3 =>
                (MBody.lift (lift (p.1.bytes.wrapping_sub a_2.2))).bind fun i =>
                  MBody.call ()
                    ({ bytes := i, active := a_1.2, probation := a.2,
                       probation_bytes := p.1.probation_bytes, parked := p.1.parked },
                     a_3.2, p.2.2))
          fun val =>
          (MBody.lift (lift (p.1.probation_bytes.wrapping_sub val.2))).bind fun i =>
            (MBody.lift (std.collections.hash.map.HashMap.remove core.cmp.EqUsize
              Usize.Insts.CoreHashHash
              rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
              (core.borrow.Borrow.Blanket Usize)
              Usize.Insts.CoreHashHash core.cmp.EqUsize p.1.parked val.1)).bind fun a_1 =>
              if _ : core.option.Option.is_none a_1.1 = true then
                (MBody.lift (p.1.active.push_back val)).bind fun vd1 =>
                  MBody.call ()
                    ({ bytes := p.1.bytes, active := vd1, probation := a.2,
                       probation_bytes := i, parked := a_1.2 },
                     p.2.1, p.2.2)
              else
                (MBody.lift (lift (p.1.bytes.wrapping_sub val.2))).bind fun i1 =>
                  MBody.call ()
                    ({ bytes := i1, active := p.1.active, probation := a.2,
                       probation_bytes := i, parked := a_1.2 },
                     p.2.1, p.2.2)
    else MBody.lift (ok (p.1, p.2.1))

/-- Second loop of `trim_residents` (`trim_residents_loop1`). -/
noncomputable def trimLoop1M (k : PageRecordKind) :
    ∀ _ : Unit,
      storage.page_cache.Residents k.Elem ×
        Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize →
      MBody Generated.signature Unit
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) × Usize)
        (fun _ => storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)))
        (storage.page_cache.Residents k.Elem ×
          Slice (std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))) :=
  fun _ p =>
    if _ : p.1.probation_bytes < p.2.2 then
      (MBody.lift p.1.active.pop_front).bind fun a =>
        (MBody.lift (core.option.Option.unwrap a.1)).bind fun a_1 =>
          (MBody.ofBody (takeSlotBody k p.2.1 a_1.1)).bind fun a_2 =>
            (MBody.lift (core.option.Option.unwrap a_2.1)).bind fun values =>
              (MBody.lift (std.collections.hash.map.HashMap.insert core.cmp.EqUsize
                Usize.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                p.1.parked a_1.1 values)).bind fun a_3 =>
                (MBody.lift (p.1.probation.push_back (a_1.1, a_1.2))).bind fun vd1 =>
                  (MBody.lift (lift (p.1.probation_bytes.wrapping_add a_1.2))).bind fun i =>
                    MBody.call ()
                      ({ bytes := p.1.bytes, active := a.2, probation := vd1,
                         probation_bytes := i, parked := a_3.2 },
                       a_2.2, p.2.2)
    else MBody.lift (ok (p.1, p.2.1))

/-- Polymorphic template for `Twin.fineOp (.pagesTrim k) (p, lim)`. -/
noncomputable def pagesTrimBody (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (lim : Usize) :
    Body Generated.signature (storage.page_cache.Pages k.Elem) :=
  (Body.read (σ := Generated.signature) (.exclusive (.pageCache k)) p.cache).bind
    fun (a : Option (storage.page_cache.Cache k.Elem) ×
      (Option (storage.page_cache.Cache k.Elem) → alloc.sync.Arc (storage.page_cache.Cache k.Elem))) =>
    Option.casesOn a.1
      (Body.lift (have a := a.2 none; ok { cache := a }))
      fun val =>
      ((Body.read (σ := Generated.signature) (.mutexLock (.residents k)) val.residents).bind
        fun (r : core.result.Result (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
          (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
        (Body.lift (core.result.Result.unwrap
          (std.sync.poison.PoisonError.Insts.CoreFmtDebug
            (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))) r)).bind
          fun residents =>
          (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
            residents)).bind fun a =>
            ((Body.mutual (trimLoop0M k) () (a.1, val.cache, lim)).bind fun a =>
              (Body.lift (a.1.bytes / 4#usize)).bind fun target =>
                Body.mutual (trimLoop1M k) () (a.1, a.2, target)).bind fun a_1 =>
              (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k)) (a.2 a_1.1)).bind
                fun (_ : Unit) =>
                Body.lift (ok (storage.page_cache.Cache.mk val.residents val.image
                  val.len val.num_pages a_1.2))).bind fun cache1 =>
        Body.lift (have a := a.2 (some cache1); ok { cache := a })

/-- Polymorphic template for `onceLockInitCode k .super f`. -/
noncomputable def onceLockInitSuperBody (k : PageRecordKind)
    (f : OnceLockLevel.super.Closure k) : Body Generated.signature (OnceLockLevel.super.Value k) :=
  (Body.lift (lift (f.1.wrapping_mul storage.page_cache.SUPER_PAGES))).bind fun base =>
    (Body.lift (lift (f.2.num_pages.wrapping_sub base))).bind fun i1 =>
      (Body.lift (lift (core.cmp.impls.OrdUsize.min i1 storage.page_cache.SUPER_PAGES))).bind fun count =>
        (Body.lift (ok (core.iter.adapters.map.Map.mk
          (core.ops.range.Range.mk 0#usize count) ()))).bind fun m =>
          (Body.lift (ok m)).bind fun it =>
            (Body.mutual (onceLockVecLoopM k .page) ()
              (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)))).bind
              fun v => Body.lift (ok v.slice)

/-- Decode loop inside `onceLockInitCode k .page`. -/
noncomputable def decodePageLoopM (k : PageRecordKind) :
    ∀ _ : Unit,
      core.ops.range.Range Usize × storage.page_cache.Cache k.Elem × alloc.vec.Vec k.Elem →
      MBody Generated.signature Unit
        (fun _ => core.ops.range.Range Usize × storage.page_cache.Cache k.Elem × alloc.vec.Vec k.Elem)
        (fun _ => alloc.vec.Vec k.Elem)
        (alloc.vec.Vec k.Elem) :=
  fun _ p =>
    (MBody.lift (core.iter.range.IteratorRange.next core.iter.range.StepUsize p.1)).bind fun a =>
      Option.casesOn a.1 (MBody.lift (ok p.2.2)) fun val =>
        (MBody.lift (lift p.2.1.image.deref)).bind fun i1 =>
          (MBody.lift (k.record.decode i1 val)).bind fun t =>
            (MBody.lift (p.2.2.push t)).bind fun values1 =>
              MBody.call () (a.2, p.2.1, values1)

/-- Whether `derive_host_bodies` kept `Cache.decode_page_loop` as a pure `Body.lift` for `k`. -/
def isPureDecodeLoop : PageRecordKind → Bool
  | .PairU32ArcInstalled | .PairU32ArcStr | .PairU32U32 | .PairU32VecU32
  | .VecU32 | .VecU64 | .OptionArcStr => true
  | _ => false

/-- Polymorphic template for `onceLockInitCode k .page f`. -/
noncomputable def onceLockInitPageBody (k : PageRecordKind)
    (f : OnceLockLevel.page.Closure k) : Body Generated.signature (OnceLockLevel.page.Value k) :=
  (Body.read (σ := Generated.signature) (.mutexLock (.residents k)) f.1.residents).bind
    fun (r : core.result.Result (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
      (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
    (Body.lift (core.result.Result.unwrap
      (std.sync.poison.PoisonError.Insts.CoreFmtDebug
        (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))) r)).bind
      fun residents =>
      (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
        residents)).bind fun a =>
        (Body.lift (std.collections.hash.map.HashMap.remove core.cmp.EqUsize
          Usize.Insts.CoreHashHash
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          (core.borrow.Borrow.Blanket Usize) Usize.Insts.CoreHashHash
          core.cmp.EqUsize a.1.parked f.2)).bind fun a_1 =>
          (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k))
            (a.2 (storage.page_cache.Residents.mk a.1.bytes a.1.active a.1.probation
              a.1.probation_bytes a_1.2))).bind fun (_ : Unit) =>
            Option.casesOn a_1.1
              ((Body.lift (lift (f.2.wrapping_mul storage.page_cache.PAGE))).bind fun start =>
                (Body.lift (lift (start.wrapping_add storage.page_cache.PAGE))).bind fun i =>
                  (Body.lift (lift (core.cmp.impls.OrdUsize.min i f.1.len))).bind fun endPos =>
                    (Body.lift (lift (endPos.wrapping_sub start))).bind fun i1 =>
                      ((if isPureDecodeLoop k then
                          Body.lift (storage.page_cache.Cache.decode_page_loop k.record
                            (core.ops.range.Range.mk start endPos) f.1
                            (alloc.vec.Vec.with_capacity k.Elem i1))
                        else
                          Body.mutual (decodePageLoopM k) ()
                            (core.ops.range.Range.mk start endPos, f.1,
                              alloc.vec.Vec.with_capacity k.Elem i1))).bind fun values1 =>
                        (Body.lift (alloc.vec.Vec.into_boxed_slice alloc.alloc.Global values1)).bind
                          fun values2 =>
                          (Body.read (σ := Generated.signature) (.decodedBytes k) values2).bind
                            fun (bytes : Usize) =>
                            (Body.read (σ := Generated.signature) (.mutexLock (.residents k)) f.1.residents).bind
                              fun (r2 : core.result.Result
                                (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem))
                                (std.sync.poison.PoisonError
                                  (std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents k.Elem)))) =>
                              (Body.lift (core.result.Result.unwrap
                                (std.sync.poison.PoisonError.Insts.CoreFmtDebug
                                  (std.sync.poison.mutex.MutexGuard
                                    (storage.page_cache.Residents k.Elem))) r2)).bind fun residents2 =>
                                (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
                                  residents2)).bind fun a =>
                                  (Body.lift (lift (a.1.bytes.wrapping_add bytes))).bind fun i2 =>
                                    (Body.lift (std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut
                                      (a.2 (storage.page_cache.Residents.mk i2 a.1.active
                                        a.1.probation a.1.probation_bytes a.1.parked)))).bind fun a =>
                                      (Body.lift (a.1.active.push_back (f.2, bytes))).bind fun vd =>
                                        (Body.read (σ := Generated.signature) (.mutexUnlock (.residents k))
                                          (a.2 (storage.page_cache.Residents.mk a.1.bytes vd
                                            a.1.probation a.1.probation_bytes a.1.parked))).bind fun (_ : Unit) =>
                                          Body.lift (ok values2))
              fun val => Body.lift (ok val)

theorem twin_fineOp_pagesShare_eq (k : PageRecordKind) (p : PureSite.Arg (.pagesShare k)) :
    Twin.fineOp (.pagesShare k) p = pagesShareBody k p := by
  cases k <;> rfl

theorem twin_fineOp_pagesIsShared_eq (k : PageRecordKind) (p : PureSite.Arg (.pagesIsShared k)) :
    Twin.fineOp (.pagesIsShared k) p = pagesIsSharedBody k p := by
  cases k <;> rfl

theorem twin_fineOp_pagesBytes_eq (k : PageRecordKind) (p : PureSite.Arg (.pagesBytes k)) :
    Twin.fineOp (.pagesBytes k) p = pagesBytesBody k p := by
  cases k <;> rfl

theorem twin_fineOp_pagesGet_eq (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (i : Usize) :
    Twin.fineOp (.pagesGet k) (p, i) = pagesGetBody k p i := by
  cases k <;> rfl

theorem twin_fineOp_pagesNew_eq (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    Twin.fineOp (.pagesNew k) (img, len) = pagesNewBody k img len := by
  cases k <;> (dsimp only [Twin.fineOp]; gen_body_rfl)

theorem twin_fineOp_pagesRenewed_eq (k : PageRecordKind)
    (p : PureSite.Arg (.pagesRenewed k)) :
    Twin.fineOp (.pagesRenewed k) p = pagesRenewedBody k p := by
  cases k <;> (dsimp only [Twin.fineOp]; gen_body_rfl)

theorem twin_fineOp_pagesTrim_eq (k : PageRecordKind)
    (p : storage.page_cache.Pages k.Elem) (lim : Usize) :
    Twin.fineOp (.pagesTrim k) (p, lim) = pagesTrimBody k p lim := by
  cases k <;> (dsimp only [Twin.fineOp]; gen_body_rfl)

theorem onceLockInitCode_super_eq (k : PageRecordKind) (f : OnceLockLevel.super.Closure k) :
    onceLockInitCode k .super f = onceLockInitSuperBody k f := by
  cases k <;> (dsimp only [onceLockInitCode]; gen_body_rfl)

theorem onceLockInitCode_page_eq (k : PageRecordKind) (f : OnceLockLevel.page.Closure k) :
    onceLockInitCode k .page f = onceLockInitPageBody k f := by
  cases k <;> (dsimp only [onceLockInitCode]; gen_body_rfl)

/-! ### 3. `ReadsWithin` exclusion lemmas across `Twin.fineOp`, sites, and worker threads -/

/-- Page-cache cell and channel sites whose replay steps require invariant tracking. -/
def isPageCellSite : Generated.Site → Bool
  | .mutexNew (.residents _) | .mutexUnlock (.residents _)
  | .onceLockNew _ _ | .onceLockGetOrInit _ _ | .onceLockGetMutBack _ => true
  | _ => false

/-- Tracked page-cache, channel-send, and catch-worker sites. -/
def isTrackedPageSite : Generated.Site → Bool
  | .mutexNew (.residents _) | .mutexUnlock (.residents _)
  | .onceLockNew _ _ | .onceLockGetOrInit _ _ | .onceLockGetMutBack _
  | .send _
  | .catchWorker_parse_worker_entry_0 | .catchWorker_parse_worker_entry_1
  | .catchWorker_parse_Input_recheck_0 => true
  | _ => false

private theorem onceLockVecLoopM_readsWithin (k : PageRecordKind) (lv : OnceLockLevel) (p) :
    (onceLockVecLoopM k lv () p).ReadsWithin (fun (s : Generated.Site) => s = .onceLockNew k lv) := by
  unfold onceLockVecLoopM
  refine .bind (.bind (.lift _) fun a => ?_) fun b => ?_
  · cases a.1 with
    | none => exact .lift _
    | some _ => exact .bind (.ofBody (.bind (.read (σ := Generated.signature) (P := fun s => s = .onceLockNew k lv) rfl _) fun _ => .lift _)) fun _ => .lift _
  · cases b.1 with
    | none => exact .lift _
    | some _ => exact .bind (.lift _) fun _ => .call () _

private theorem cacheNewBody_readsWithin (k : PageRecordKind)
    (img : alloc.sync.Arc flat.Image) (len : Usize) :
    (cacheNewBody k img len).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexNew (.residents k) ∨ s = .onceLockNew k .super) := by
  unfold cacheNewBody
  refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.read (Or.inl rfl) _) fun _ =>
    .bind (.lift _) fun _ => .bind (.bind (.lift _) fun _ => .bind (.block ?_ () _) fun _ => .lift _) fun _ =>
    .lift _
  intro u p; cases u
  exact (onceLockVecLoopM_readsWithin k .super p).mono (fun _ hs => Or.inr hs)

private theorem takeSlotBody_readsWithin (k : PageRecordKind) (cache) (page : Usize) :
    (takeSlotBody k cache page).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetMut k ∨ s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold takeSlotBody
  refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.read (Or.inl rfl) _) fun a => ?_
  cases a.1 with
  | none => exact .bind (.read (Or.inr (Or.inr rfl)) _) fun _ => .lift _
  | some _ =>
    exact .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.read (Or.inr (Or.inl rfl)) _) fun _ =>
      .bind (.read (Or.inr (Or.inr rfl)) _) fun _ => .lift _

private theorem trimLoop0M_readsWithin (k : PageRecordKind) (p) :
    (trimLoop0M k () p).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetMut k ∨ s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold trimLoop0M
  split
  · refine .bind (.lift _) fun a => ?_
    cases a.1 with
    | none =>
      refine .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
        .bind (.ofBody (takeSlotBody_readsWithin k _ _)) fun _ =>
        .bind (.lift _) fun _ => .call () _
    | some _ =>
      refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => ?_
      split
      · exact .bind (.lift _) fun _ => .call () _
      · exact .bind (.lift _) fun _ => .call () _
  · exact .lift _

private theorem trimLoop1M_readsWithin (k : PageRecordKind) (p) :
    (trimLoop1M k () p).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetMut k ∨ s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold trimLoop1M
  split
  · refine .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.ofBody (takeSlotBody_readsWithin k _ _)) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ => .call () _
  · exact .lift _

theorem pagesShareBody_readsWithin (k : PageRecordKind) (p) :
    (pagesShareBody k p).ReadsWithin (fun (_ : Generated.Site) => False) :=
  .lift _

theorem pagesIsSharedBody_readsWithin (k : PageRecordKind) (p) :
    (pagesIsSharedBody k p).ReadsWithin (fun (s : Generated.Site) => s = .arcStrongCount (.cache k)) := by
  unfold pagesIsSharedBody
  exact .bind (.read (σ := Generated.signature) (P := fun s => s = .arcStrongCount (.cache k)) rfl _) fun _ => .lift _

theorem pagesBytesBody_readsWithin (k : PageRecordKind) (p) :
    (pagesBytesBody k p).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexLock (.residents k) ∨ s = .mutexUnlock (.residents k)) :=
  .bind (.lift _) fun _ => .bind (.read (Or.inl rfl) _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.read (Or.inr rfl) _) fun _ => .lift _

theorem pagesGetBody_readsWithin (k : PageRecordKind) (p i) :
    (pagesGetBody k p i).ReadsWithin
      (fun (s : Generated.Site) => s = .onceLockGetOrInit k .super ∨ s = .onceLockGetOrInit k .page) :=
  .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.read (Or.inl rfl) _) fun _ =>
    .bind (.lift _) fun _ => .bind (.read (Or.inr rfl) _) fun _ => .lift _

theorem pagesNewBody_readsWithin (k : PageRecordKind) (img len) :
    (pagesNewBody k img len).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexNew (.residents k) ∨ s = .onceLockNew k .super) :=
  .bind (cacheNewBody_readsWithin k img len) fun _ => .lift _

theorem pagesRenewedBody_readsWithin (k : PageRecordKind) (p) :
    (pagesRenewedBody k p).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexNew (.residents k) ∨ s = .onceLockNew k .super) :=
  .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (cacheNewBody_readsWithin k _ _) fun _ => .lift _

theorem pagesTrimBody_readsWithin (k : PageRecordKind) (p lim) :
    (pagesTrimBody k p lim).ReadsWithin
      (fun (s : Generated.Site) => s = .exclusive (.pageCache k) ∨ s = .mutexLock (.residents k) ∨
        s = .mutexUnlock (.residents k) ∨ s = .onceLockGetMut k ∨
        s = .onceLockTake k ∨ s = .onceLockGetMutBack k) := by
  unfold pagesTrimBody
  refine .bind (.read (Or.inl rfl) _) fun a => ?_
  cases a.1 with
  | none => exact .lift _
  | some _ =>
    refine .bind (.bind (.read (Or.inr (Or.inl rfl)) _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.bind (.block ?_ () _) fun _ => .bind (.lift _) fun _ => .block ?_ () _) fun _ =>
      .bind (.read (Or.inr (Or.inr (Or.inl rfl))) _) fun _ => .lift _) fun _ => .lift _
    · intro u q; cases u
      exact (trimLoop0M_readsWithin k q).mono (fun _ hs => Or.inr (Or.inr (Or.inr hs)))
    · intro u q; cases u
      exact (trimLoop1M_readsWithin k q).mono (fun _ hs => Or.inr (Or.inr (Or.inr hs)))

theorem onceLockInitSuper_readsOnly (k : PageRecordKind) (f : OnceLockLevel.super.Closure k) :
    (onceLockInitCode k .super f).ReadsWithin (fun (s : Generated.Site) => s = .onceLockNew k .page) := by
  rw [onceLockInitCode_super_eq]
  unfold onceLockInitSuperBody
  refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.block ?_ () _) fun _ => .lift _
  intro u p; cases u
  exact onceLockVecLoopM_readsWithin k .page p

theorem onceLockInitPage_readsOnly (k : PageRecordKind) (f : OnceLockLevel.page.Closure k) :
    (onceLockInitCode k .page f).ReadsWithin
      (fun (s : Generated.Site) => s = .mutexLock (.residents k) ∨ s = .mutexUnlock (.residents k) ∨
        s = .decodedBytes k) := by
  rw [onceLockInitCode_page_eq]
  unfold onceLockInitPageBody
  refine .bind (.read (Or.inl rfl) _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun a_1 => .bind (.read (Or.inr (Or.inl rfl)) _) fun _ => ?_
  cases a_1.1 with
  | some _ => exact .lift _
  | none =>
    refine .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.lift _) fun _ => .bind ?_ fun _ => .bind (.lift _) fun _ =>
      .bind (.read (Or.inr (Or.inr rfl)) _) fun _ => .bind (.read (Or.inl rfl) _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.read (Or.inr (Or.inl rfl)) _) fun _ =>
      .lift _
    split
    · exact .lift _
    · refine .block ?_ () _
      intro u p; cases u
      unfold decodePageLoopM
      refine .bind (.lift _) fun a => ?_
      cases a.1 with
      | none => exact .lift _
      | some _ =>
        exact .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
          .bind (.lift _) fun _ => .call () _

/-- Non-page `PureSite` keys (every key except `pages*`). -/
def isPagePureSite : PureSite → Bool
  | .pagesNew _ | .pagesGet _ | .pagesTrim _ | .pagesShare _
  | .pagesRenewed _ | .pagesBytes _ | .pagesIsShared _ => true
  | _ => false

theorem fineOp_nonPage_noPageCell (key : PureSite) (arg : PureSite.Arg key)
    (hk : isPagePureSite key = false) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => isPageCellSite s = false) := by
  cases key with
  | pagesNew _ | pagesGet _ | pagesTrim _ | pagesShare _
  | pagesRenewed _ | pagesBytes _ | pagesIsShared _ => cases hk
  | vecCapacity c => cases c <;> reads_within
  | mapCapacity c => cases c <;> reads_within
  | catchWorker c => cases c <;> reads_within
  | arcGetMut c => cases c <;> reads_within
  | arcStrongCount c => cases c <;> reads_within
  | _ => reads_within

theorem fineOp_noMutexNew_residents (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesNew k) (h2 : key ≠ .pagesRenewed k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .mutexNew (.residents k)) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg
    rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h; exact h1 rfl
      · cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h; exact h2 rfl
      · cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockNew_super (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesNew k) (h2 : key ≠ .pagesRenewed k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockNew k .super) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg
    rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h
      · cases h; exact h1 rfl
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h
      · cases h; exact h2 rfl
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockNew_page (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockNew k .page) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noMutexUnlock_residents (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesBytes k) (h2 : key ≠ .pagesTrim k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .mutexUnlock (.residents k)) := by
  cases key with
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h
      · cases h
      · cases h; exact h1 rfl
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h
      · cases h
      · cases h
      · cases h; exact h2 rfl
      · cases h
      · cases h
      · cases h
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockGetOrInit (k : PageRecordKind) (lv : OnceLockLevel)
    (key : PureSite) (arg : PureSite.Arg key) (h1 : key ≠ .pagesGet k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockGetOrInit k lv) := by
  cases key with
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases h <;> exact h1 rfl
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noOnceLockGetMutBack (k : PageRecordKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .pagesTrim k) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .onceLockGetMutBack k) := by
  cases key with
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h; exact h1 rfl
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | _ =>
    exact (fineOp_nonPage_noPageCell _ arg rfl).mono fun s hs heq => by subst heq; cases hs

theorem fineOp_noSendResult (key : PureSite) (arg : PureSite.Arg key) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ .send .result) := by
  cases key with
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by subst heq; rcases hs with h | h <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by subst heq; cases hs
  | catchWorker c => cases c <;> reads_within
  | arcGetMut c => cases c <;> reads_within
  | vecCapacity c => cases c <;> reads_within
  | mapCapacity c => cases c <;> reads_within
  | arcStrongCount c => cases c <;> reads_within
  | _ => reads_within

theorem fineOp_noCatchWorker (ck : CatchKind) (key : PureSite) (arg : PureSite.Arg key)
    (h1 : key ≠ .catchWorker ck) :
    (Twin.fineOp key arg).ReadsWithin (fun (s : Generated.Site) => s ≠ catchGenSite ck) := by
  cases key with
  | catchWorker ck' =>
    have hne : ck' ≠ ck := fun he => h1 (he ▸ rfl)
    cases ck' with
    | workerCursor =>
      obtain ⟨s, o, f⟩ := arg; rw [twin_fineOp_catchWorker_workerCursor_eq]
      exact .read (by cases ck <;> first | exact absurd rfl hne | (intro h; cases h)) _
    | workerShared =>
      obtain ⟨s, o, f⟩ := arg; rw [twin_fineOp_catchWorker_workerShared_eq]
      exact .read (by cases ck <;> first | exact absurd rfl hne | (intro h; cases h)) _
    | recheck =>
      obtain ⟨s, o, f⟩ := arg; rw [twin_fineOp_catchWorker_recheck_eq]
      exact .read (by cases ck <;> first | exact absurd rfl hne | (intro h; cases h)) _
  | pagesNew k' =>
    obtain ⟨img, len⟩ := arg; rw [twin_fineOp_pagesNew_eq]
    exact (pagesNewBody_readsWithin k' img len).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesRenewed k' =>
    rw [twin_fineOp_pagesRenewed_eq]
    exact (pagesRenewedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesGet k' =>
    obtain ⟨p, i⟩ := arg; rw [twin_fineOp_pagesGet_eq]
    exact (pagesGetBody_readsWithin k' p i).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesTrim k' =>
    obtain ⟨p, l⟩ := arg; rw [twin_fineOp_pagesTrim_eq]
    exact (pagesTrimBody_readsWithin k' p l).mono fun s hs heq => by
      subst heq; rcases hs with h | h | h | h | h | h <;> cases ck <;> cases h
  | pagesShare k' =>
    rw [twin_fineOp_pagesShare_eq]
    exact (pagesShareBody_readsWithin k' arg).mono fun _ h => h.elim
  | pagesBytes k' =>
    rw [twin_fineOp_pagesBytes_eq]
    exact (pagesBytesBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; rcases hs with h | h <;> cases ck <;> cases h
  | pagesIsShared k' =>
    rw [twin_fineOp_pagesIsShared_eq]
    exact (pagesIsSharedBody_readsWithin k' arg).mono fun s hs heq => by
      subst heq; cases ck <;> cases hs
  | arcGetMut c => cases c <;> cases ck <;> reads_within
  | vecCapacity c => cases c <;> cases ck <;> reads_within
  | mapCapacity c => cases c <;> cases ck <;> reads_within
  | arcStrongCount c => cases c <;> cases ck <;> reads_within
  | _ => cases ck <;> reads_within

theorem stagedDrop_noTrackedPageSite (path : std.path.PathBuf) :
    (stagedDropEntryCode (A := sessionABI) path).body.ReadsWithin
      (fun s => isTrackedPageSite s = false) := by
  reads_within

theorem nonBodySite_readsOnly {A : ABI} (k : Generated.Site) (a : Generated.Arg k)
    (hk : bodySite k = false) :
    (siteEntryCode (A := A) k a).body.ReadsWithin (fun s => s = k) := by
  cases k with
  | localKeyGet =>
    intro f k' a' res _ hn
    cases f with
    | false =>
      simp only [siteEntryCode, leafEntryCode, Bool.false_eq_true, ↓reduceIte] at hn
      cases hn
      rfl
    | true => simp [siteEntryCode, leafEntryCode] at hn
  | atomicUpdate | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 | onceLockGetOrInit _ _ => cases hk
  | _ =>
    intro f k' a' res _ hn
    exact absurd hn (by cases f; simp [siteEntryCode, primitiveEntryCode])

theorem atomicUpdate_noTrackedPageSite {A : ABI} (a : Generated.Arg .atomicUpdate) :
    (siteEntryCode (A := A) .atomicUpdate a).body.ReadsWithin
      (fun s => isTrackedPageSite s = false) := by
  intro f k' a' res _ hn
  cases f with
  | none =>
    simp only [siteEntryCode, drawEntryCode] at hn
    cases hn
    rfl
  | some _ => simp [siteEntryCode, drawEntryCode] at hn

/-- Sites that `deliver` can read after `Work.run` completes. -/
def isDeliverTailSite : Generated.Site → Bool
  | .mutexNew .idle | .mutexLock .idle | .mutexUnlock .idle
  | .senderClone .task | .send .result => true
  | _ => false

private theorem body_next_bind_inr_read {σ : Signature} {α β : Type} {b : Body σ α} {g : α → Body σ β}
    {a : α} {gf : (g a).Frame} {k : σ.Site} {arg : σ.Arg k} {res}
    (hr : (b.bind g).next (.inr ⟨a, gf⟩) = .read k arg res) :
    ∃ res', (g a).next gf = .read k arg res' := by
  simp only [Body.bind] at hr
  cases hgn : (g a).next gf with
  | read k' a' r' =>
    rw [hgn] at hr; simp only [Next.translate] at hr
    cases hr
    exact ⟨r', rfl⟩
  | _ => rw [hgn] at hr; simp [Next.translate] at hr

private theorem deliver_stepsTo_tracked {task : parse.checkers.Task} {c : parse.checkers.Checkers}
    {th : parse.checkers.Thread} {q mid : Cursor Generated.signature}
    {fr : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).Frame}
    (h : StepsTo (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).step
      (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).entry q fr mid)
    {k : Generated.Site} {a : Generated.Arg k} {resFn}
    (hk : isDeliverTailSite k = false)
    (hr : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task c th).next fr = .read k a resFn) :
    ∃ (bf : (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).Frame) (res_w : _),
      StepsTo (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).step
        (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).entry q bf mid ∧
      (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).next bf = .read k a res_w := by
  unfold Leap.Host.Generated.Body.Kernel.parse.checkers.deliver at h hr
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨⟨res0, reusable⟩, q1, gf1, rfl, _, h2⟩
  · simp only [Body.bind] at hr
    cases hwn : (Leap.Host.Generated.Body.Kernel.parse.Work.run task.1).next bf with
    | read k' a' r' =>
      simp only [hwn, Next.translate] at hr
      cases hr
      exact ⟨bf, r', h1, hwn⟩
    | _ => simp [hwn, Next.translate] at hr
  · obtain ⟨_, hgn⟩ := body_next_bind_inr_read hr
    have htrue : isDeliverTailSite k = true :=
      h2.readsWithin (P := fun s => isDeliverTailSite s = true) (by cases reusable <;> reads_within) hgn
    rw [hk] at htrue
    cases htrue

/-- Any read in `threadEntryCode` of a site other than `.recv .task` and `isDeliverTailSite`
(in particular every tracked page site, `.send .task`, and every `.catchWorker_*`) occurs inside
`Work.run work` for a received `.Ok (.Check work tx)` task in `q`. -/
theorem serveLoop_stepsTo_workRun {A : ABI} {start : ThreadStart}
    {q mid : Cursor Generated.signature}
    {fr : (threadEntryCode (A := A) start).body.Frame}
    (h : StepsTo (threadEntryCode (A := A) start).body.step
      (threadEntryCode (A := A) start).body.entry q fr mid)
    {k : Generated.Site} {a : Generated.Arg k} {resFn}
    (hnot_recv : k ≠ .recv .task)
    (hnot_tail : isDeliverTailSite k = false)
    (hr : (threadEntryCode (A := A) start).body.next fr = .read k a resFn) :
    ∃ (queue : std.sync.mpsc.Receiver parse.checkers.Task) (work : parse.Work)
      (tx : std.sync.mpsc.Sender WorkerValue) (t_rv : Nat)
      (u q_work : Cursor Generated.signature)
      (bf : (Leap.Host.Generated.Body.Kernel.parse.Work.run work).Frame) (res_w : _),
      ⟨.recv .task, queue, .Ok (.Check work tx), t_rv⟩ ∈ q ∧
      q = u ++ q_work ∧
      StepsTo (Leap.Host.Generated.Body.Kernel.parse.Work.run work).step
        (Leap.Host.Generated.Body.Kernel.parse.Work.run work).entry q_work bf mid ∧
      (Leap.Host.Generated.Body.Kernel.parse.Work.run work).next bf = .read k a res_w := by
  let M : ∀ _ : Unit,
      std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread →
      MBody Generated.signature Unit
        (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
        (fun _ => Unit) Unit :=
    fun _ p =>
      (MBody.ofBody (Body.read (σ := Generated.signature) (.recv .task) p.1)).bind fun a =>
      ((core.result.Result.casesOn a
        (fun a =>
          (MBody.ofBody (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver a p.2.1 p.2.2)).bind fun a =>
          MBody.lift (if a = true then ok (Sum.inr (p.1, p.2.1, p.2.2)) else ok (Sum.inl ())))
        (fun _ => MBody.lift (ok (Sum.inl ()))) :
        MBody Generated.signature Unit
          (fun _ => std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)
          (fun _ => Unit)
          (Unit ⊕ (std.sync.mpsc.Receiver parse.checkers.Task × parse.checkers.Checkers × parse.checkers.Thread)))).bind fun a =>
      Sum.casesOn a (fun _ => MBody.lift (ok ())) (fun val => MBody.call () (val.1, val.2.1, val.2.2))
  have htr : ∀ p, (M () p).TailRec := fun p => by
    refine .bind (MBody.noCall_ofBody _) fun ra => .bind ?_ fun s => ?_
    · cases ra with
      | Err _ => exact MBody.noCall_ofBody _
      | Ok _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
    · cases s with
      | inl _ => exact .lift _
      | inr _ => exact .call _
  have hmut := StepsTo.of_mutual_tail (M := M) htr
    (fun _ _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) trivial h
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, hqc_suf, _, hms⟩ | ⟨v, hdv, _⟩
  · change (Body.mutual M () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    cases hn : (M () arg).next frame with
    | read k0 a0 r0 =>
      rw [hn] at hr
      cases hr
      dsimp only at hms
      rcases MSteps.of_bind hms with ⟨f1, rfl, _⟩ | ⟨ra, f1', q1, f2, rfl, hs_rv, hd_rv, h2⟩
      · cases f1 <;> simp [M, MBody.bind, MBody.ofBody, Body.read, Next.toMNext, MNext.translate] at hn
        cases hn
        exact absurd rfl hnot_recv
      rcases StepsTo.of_read (MSteps.of_ofBody hs_rv) with ⟨rfl, _⟩ | ⟨v_rv, t_rv, rfl, hqc_eq⟩
      · simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      simp [MBody.ofBody, Body.read, Next.toMNext] at hd_rv
      subst hd_rv
      rcases MSteps.of_bind h2 with ⟨f2', rfl, h2'⟩ | ⟨s, _, q2, f3, rfl, _, _, h3⟩
      · cases v_rv with
        | Err _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h2'
          simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | Ok task =>
          rcases MSteps.of_bind h2' with ⟨bf, rfl, hdel⟩ | ⟨b_del, _, _, _, rfl, _, _, h_del⟩
          · simp only [M, MBody.bind, MBody.ofBody] at hn
            cases hdn : (Leap.Host.Generated.Body.Kernel.parse.checkers.deliver task arg.2.1 arg.2.2).next bf with
            | read kd ad rd =>
              rw [hdn] at hn
              simp only [Next.toMNext, MNext.translate] at hn
              cases hn
              obtain ⟨bfw, rwFn, hstw, hnw⟩ :=
                deliver_stepsTo_tracked (MSteps.of_ofBody hdel) hnot_tail hdn
              obtain ⟨work, tx⟩ := task
              obtain ⟨u0, hu0⟩ := hqc_suf
              refine ⟨arg.1, work, tx, t_rv, u0 ++ [⟨.recv .task, arg.1, .Ok (.Check work tx), t_rv⟩],
                q1, bfw, rwFn, ?_, ?_, hstw, hnw⟩
              · rw [← hu0, hqc_eq]
                exact List.mem_append_right u0 List.mem_cons_self
              · rw [← hu0, hqc_eq]
                simp [List.append_assoc]
            | _ =>
              rw [hdn] at hn
              simp [Next.toMNext, MNext.translate] at hn
          · obtain ⟨rfl, _⟩ := MSteps.of_lift h_del
            cases b_del <;> simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
      · cases s with
        | inl _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_lift h3
          simp [M, MBody.bind, MBody.lift, MBody.ofBody, Body.lift, Next.toMNext, MNext.translate] at hn
        | inr _ =>
          obtain ⟨rfl, _⟩ := MSteps.of_call h3
          simp [M, MBody.bind, MBody.call, MNext.translate] at hn
    | done _ =>
      rw [hn] at hr
      cases cont <;> simp at hr
    | _ => rw [hn] at hr; cases hr
  · change (Body.mutual M () (start.1.1, start.2, start.1.2)).next ⟨(), arg, frame, cont⟩ = _ at hr
    dsimp only [Body.mutual] at hr
    rw [hdv] at hr
    cases cont <;> simp at hr

/-! ### 4. Polymorphic prefix (`StepsTo`) and completion (`eval`) invariants for page-cache ops -/

/-- Boolean test for `.onceLockNew k lv`. -/
def isOnceLockNewSite (k : PageRecordKind) (lv : OnceLockLevel) : Generated.Site → Bool
  | .onceLockNew k' lv' =>
      (match k', k with
       | .ArrayU322, .ArrayU322 | .PairArcStrU32, .PairArcStrU32
       | .PairNameKeyU32, .PairNameKeyU32 | .PairU32ArcDecl, .PairU32ArcDecl
       | .PairU32ArcInstalled, .PairU32ArcInstalled | .PairU32ArcStr, .PairU32ArcStr
       | .PairU32U32, .PairU32U32 | .PairU32VecU32, .PairU32VecU32
       | .PairUnivU32, .PairUnivU32 | .U32, .U32 | .U64, .U64
       | .ArcBigUint, .ArcBigUint | .ArcStr, .ArcStr | .ArcString, .ArcString
       | .VecU32, .VecU32 | .VecU64, .VecU64 | .OptionArcStr, .OptionArcStr
       | .NameKey, .NameKey | .Univ, .Univ | .PackedNode, .PackedNode => true
       | _, _ => false) &&
      (match lv', lv with
       | .super, .super | .page, .page => true
       | _, _ => false)
  | _ => false

theorem isOnceLockNewSite_self (k : PageRecordKind) (lv : OnceLockLevel) :
    isOnceLockNewSite k lv (.onceLockNew k lv) = true := by
  cases k <;> cases lv <;> rfl

/-- Count `.onceLockNew k lv` replies in a cursor prefix. -/
def countOnceLockNew (k : PageRecordKind) (lv : OnceLockLevel) :
    Cursor Generated.signature → Nat
  | [] => 0
  | r :: rs =>
      (if isOnceLockNewSite k lv r.site then 1 else 0) + countOnceLockNew k lv rs

theorem countOnceLockNew_append (k : PageRecordKind) (lv : OnceLockLevel)
    (xs ys : Cursor Generated.signature) :
    countOnceLockNew k lv (xs ++ ys) =
      countOnceLockNew k lv xs + countOnceLockNew k lv ys := by
  induction xs with
  | nil => simp [countOnceLockNew]
  | cons x xs ih => simp [countOnceLockNew, ih, Nat.add_assoc]

theorem stepsTo_read_of_eq {σ : Signature} {α : Type} {b₁ b₂ : Body σ α} (hb : b₁ = b₂)
    {q mid : Cursor σ} {fr : b₁.Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (h : StepsTo b₁.step b₁.entry q fr mid) (hr : b₁.next fr = .read k a res) :
    ∃ (fr₂ : b₂.Frame) (res₂ : _),
      StepsTo b₂.step b₂.entry q fr₂ mid ∧ b₂.next fr₂ = .read k a res₂ := by
  subst hb
  exact ⟨fr, res, h, hr⟩

theorem eval_of_eq {σ : Signature} {α : Type} {b₁ b₂ : Body σ α} (hb : b₁ = b₂)
    {q mid : Cursor σ} {v : α}
    (hev : b₁.eval b₁.entry q = ok (v, mid)) :
    b₂.eval b₂.entry q = ok (v, mid) := by
  subst hb
  exact hev

private lemma page_val_eq_64 : storage.page_cache.PAGE.val = 64 := by
  simp [storage.page_cache.PAGE]

private lemma super_pages_val_eq_64 : storage.page_cache.SUPER_PAGES.val = 64 := by
  simp [storage.page_cache.SUPER_PAGES]

theorem body_lift_next_read_false {σ : Signature} {α : Type} {r : Result α} {f : (Body.lift (σ := σ) r).Frame}
    {k : σ.Site} {a : σ.Arg k} {res}
    (hr : (Body.lift (σ := σ) r).next f = .read k a res) : False := by
  cases f
  cases r using Result.cases with
  | ret _ => simp [Body.lift] at hr
  | vis _ _ => simp [Body.lift] at hr
  | div => simp [Body.lift] at hr

theorem result_fail_ne_ok {α : Type} {e : Error} {v : α} (h : Result.fail e = ok v) : False := by
  have hsp : WP.spec (ok v) (fun _ => True) := by rw [WP.spec_ok]; trivial
  rw [← h] at hsp
  simp at hsp

theorem mbody_bind_inl_done_false {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {f : m₁.Frame} {v : β}
    (h : (m₁.bind m₂).next (.inl f) = .done v) : False := by
  simp only [MBody.bind] at h
  cases hn : m₁.next f <;> rw [hn] at h <;> simp [MNext.translate] at h

theorem mbody_noCall_bind_inl_call_false {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {f : m₁.Frame} {j : I} {a : In j} {res}
    (hnc : ∀ f' j' a' res', m₁.next f' ≠ .call j' a' res')
    (h : (m₁.bind m₂).next (.inl f) = .call j a res) : False := by
  simp only [MBody.bind] at h
  cases hn : m₁.next f with
  | call j' a' r' => exact hnc f j' a' r' hn
  | _ => rw [hn] at h; simp [MNext.translate] at h

theorem mbody_bind_inr_done {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {a : α} {f : (m₂ a).Frame} {v : β}
    (h : (m₁.bind m₂).next (.inr ⟨a, f⟩) = .done v) : (m₂ a).next f = .done v := by
  simp only [MBody.bind] at h
  cases hn : (m₂ a).next f with
  | done v' => rw [hn] at h; simp only [MNext.translate] at h; cases h; rfl
  | _ => rw [hn] at h; simp [MNext.translate] at h

theorem mbody_bind_inr_call {σ : Signature} {I : Type} {In Out : I → Type} {α β : Type}
    {m₁ : MBody σ I In Out α} {m₂ : α → MBody σ I In Out β} {a : α} {f : (m₂ a).Frame}
    {j : I} {arg : In j} {res}
    (h : (m₁.bind m₂).next (.inr ⟨a, f⟩) = .call j arg res) :
    ∃ res', (m₂ a).next f = .call j arg res' := by
  simp only [MBody.bind] at h
  cases hn : (m₂ a).next f with
  | call j' a' r' => rw [hn] at h; simp only [MNext.translate] at h; cases h; exact ⟨r', rfl⟩
  | _ => rw [hn] at h; simp [MNext.translate] at h

theorem mbody_lift_call_false {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {r : Result α} {f : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).Frame}
    {j : I} {a : In j} {res}
    (h : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).next f = .call j a res) :
    False := by
  cases f
  cases r using Result.cases <;> simp [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h

theorem mbody_lift_done_ok {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {r : Result α} {v : α}
    (h : (MBody.lift (σ := σ) (I := I) (In := In) (Out := Out) r).next () = .done v) :
    r = ok v := by
  cases r using Result.cases with
  | ret x =>
    simp only [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h
    cases h; rfl
  | vis _ _ => simp [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h
  | div => simp [MBody.lift, MBody.ofBody, Body.lift, Next.toMNext] at h

theorem StepsTo.of_bind_lift_read {σ : Signature} {α β : Type} {r : Result α} {g : α → Body σ β}
    {q mid : Cursor σ} {fr : ((Body.lift r).bind g).Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (h : StepsTo ((Body.lift r).bind g).step ((Body.lift r).bind g).entry q fr mid)
    (hr : ((Body.lift r).bind g).next fr = .read k a res) :
    ∃ (v : α) (gf : (g v).Frame) (res_g : _),
      r = ok v ∧ fr = .inr ⟨v, gf⟩ ∧
      StepsTo (g v).step (g v).entry q gf mid ∧ (g v).next gf = .read k a res_g := by
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨v, q₁, gf, rfl, hev, h2⟩
  · cases bf
    simp only [Body.bind, Body.lift] at hr
    cases r using Result.cases <;> simp [Next.translate] at hr
  · obtain ⟨hrv, hq1⟩ := glift_ok hev
    subst hq1
    obtain ⟨r', hgn⟩ := body_next_bind_inr_read hr
    exact ⟨v, gf, r', hrv, rfl, h2, hgn⟩

theorem StepsTo.of_bind_read_step {σ : Signature} {β : Type} {k₀ : σ.Site} {a₀ : σ.Arg k₀}
    {g : σ.Reply k₀ → Body σ β} {q mid : Cursor σ}
    {fr : ((Body.read k₀ a₀).bind g).Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (h : StepsTo ((Body.read k₀ a₀).bind g).step ((Body.read k₀ a₀).bind g).entry q fr mid)
    (hr : ((Body.read k₀ a₀).bind g).next fr = .read k a res) :
    (fr = .inl none ∧ q = mid ∧ k = k₀ ∧ HEq a a₀) ∨
    ∃ (v : σ.Reply k₀) (t : Nat) (q₁ : Cursor σ) (gf : (g v).Frame) (res_g : _),
      q = ⟨k₀, a₀, v, t⟩ :: q₁ ∧ fr = .inr ⟨v, gf⟩ ∧
      StepsTo (g v).step (g v).entry q₁ gf mid ∧ (g v).next gf = .read k a res_g := by
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨v, q₁, gf, rfl, hev, h2⟩
  · rcases StepsTo.of_read h1 with ⟨rfl, hqm⟩ | ⟨v, t, rfl, _⟩
    · simp only [Body.bind, Body.read, Next.translate] at hr
      cases hr
      exact .inl ⟨rfl, hqm.symm, rfl, HEq.rfl⟩
    · simp [Body.bind, Body.read, Next.translate] at hr
  · obtain ⟨t, hq⟩ := FinePages.gread_ok hev
    obtain ⟨r', hgn⟩ := body_next_bind_inr_read hr
    exact .inr ⟨v, t, q₁, gf, r', hq, rfl, h2, hgn⟩

theorem StepsTo.of_bind_read_ne {σ : Signature} {β : Type} {k₀ : σ.Site} {a₀ : σ.Arg k₀}
    {g : σ.Reply k₀ → Body σ β} {q mid : Cursor σ}
    {fr : ((Body.read k₀ a₀).bind g).Frame} {k : σ.Site} {a : σ.Arg k} {res}
    (hne : k ≠ k₀)
    (h : StepsTo ((Body.read k₀ a₀).bind g).step ((Body.read k₀ a₀).bind g).entry q fr mid)
    (hr : ((Body.read k₀ a₀).bind g).next fr = .read k a res) :
    ∃ (v : σ.Reply k₀) (t : Nat) (q₁ : Cursor σ) (gf : (g v).Frame) (res_g : _),
      q = ⟨k₀, a₀, v, t⟩ :: q₁ ∧ fr = .inr ⟨v, gf⟩ ∧
      StepsTo (g v).step (g v).entry q₁ gf mid ∧ (g v).next gf = .read k a res_g := by
  rcases StepsTo.of_bind_read_step h hr with ⟨-, -, hk, -⟩ | h2
  · exact absurd hk hne
  · exact h2

/-! #### Shared `onceLockVecLoopM` invariant -/

private theorem mbody_ofBody_done {σ : Signature} {I : Type} {In Out : I → Type} {α : Type}
    {b : Body σ α} {f : b.Frame} {v : α}
    (h : (MBody.ofBody (I := I) (In := In) (Out := Out) b).next f = .done v) :
    b.next f = .done v := by
  dsimp only [MBody.ofBody] at h
  cases hgn : b.next f <;> rw [hgn] at h <;> cases h
  rfl

private theorem vec_push_val_of_ok {α : Type} {v acc : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok acc) :
    acc.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    change v.val.concat x = v.val ++ [x]
    exact List.concat_eq_append
  · exact (result_fail_ne_ok h).elim

private theorem onceLockVecLoopM_tailRec (k : PageRecordKind) (lv : OnceLockLevel) (p) :
    (onceLockVecLoopM k lv () p).TailRec := by
  unfold onceLockVecLoopM
  refine .bind (MBody.noCall_bind (MBody.noCall_ofBody _) fun a => ?_) fun b => ?_
  · cases a.1 with
    | none => exact MBody.noCall_ofBody _
    | some _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
  · cases b.1 with
    | none => exact .lift _
    | some _ => exact .bind (MBody.noCall_ofBody _) fun _ => .call _

private theorem list_getElem_push_all {α : Type} {xs : List α} {x : α} {P : α → Nat → Prop}
    (hxs : ∀ j (hj : j < xs.length), P xs[j] j) (hx : P x xs.length) :
    ∀ j (hj : j < (xs ++ [x]).length), P (xs ++ [x])[j] j := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < xs.length
  · rw [List.getElem_append_left hlt]
    exact hxs j hlt
  · have heq : j = xs.length := by omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp [hx]

/-- Any returning run of `onceLockVecLoopM k lv` produces a `Vec` whose `j`-th element satisfies
`Tag _ j`, provided each `.onceLockNew k lv` reply at `countOnceLockNew` offset `n` satisfies
`Tag _ n`. -/
theorem onceLockVecLoop_eval (k : PageRecordKind) (lv : OnceLockLevel)
    (Tag : std.sync.once_lock.OnceLock (lv.Value k) → Nat → Prop)
    {it : core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit}
    {q : Cursor Generated.signature}
    {v : alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k))}
    (hev : (Body.mutual (onceLockVecLoopM k lv) ()
      (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (lv.Value k)))).eval
      (Body.mutual (onceLockVecLoopM k lv) ()
        (it, alloc.vec.Vec.new (std.sync.once_lock.OnceLock (lv.Value k)))).entry q = ok (v, []))
    (htag : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k lv, (), ol, t⟩ :: suf →
      Tag ol (countOnceLockNew k lv pre₁)) :
    ∀ j (hj : j < v.val.length), Tag v.val[j] j := by
  obtain ⟨fr, hst, hdone⟩ := Body.eval_to_stepsTo _ _ _ _ _ hev
  let Inv : (core.iter.adapters.map.Map (core.ops.range.Range Usize) Unit ×
      alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k))) →
      Cursor Generated.signature → Prop :=
    fun p qc =>
      (∃ pre, q = pre ++ qc ∧ countOnceLockNew k lv pre = p.2.val.length) ∧
      (∀ j (hj : j < p.2.val.length), Tag p.2.val[j] j)
  let Qv : alloc.vec.Vec (std.sync.once_lock.OnceLock (lv.Value k)) → Prop :=
    fun out => ∀ j (hj : j < out.val.length), Tag out.val[j] j
  have hmut := StepsTo.of_mutual_tail (M := onceLockVecLoopM k lv)
    (onceLockVecLoopM_tailRec k lv) Inv Qv
    (by
      intro p qc f₁ q' arg' _ hInv hms hcall
      obtain ⟨⟨pre, hq_eq, hcnt⟩, hall⟩ := hInv
      unfold onceLockVecLoopM at hms hcall
      rcases MSteps.of_bind hms with ⟨fA, rfl, _⟩ | ⟨b, fA', qA, fB, rfl, hA, hdA, hB⟩
      · refine (mbody_noCall_bind_inl_call_false ?_ hcall).elim
        exact MBody.noCall_bind (MBody.noCall_ofBody _) fun a => by
          cases a.1 with
          | none => exact MBody.noCall_ofBody _
          | some _ => exact MBody.noCall_bind (MBody.noCall_ofBody _) fun _ => MBody.noCall_ofBody _
      obtain ⟨_, hcallB⟩ := mbody_bind_inr_call hcall
      rcases MSteps.of_bind hA with ⟨f1, rfl, _⟩ | ⟨a, f1', q1, f2, rfl, h1, hd1, h2⟩
      · exact (mbody_bind_inl_done_false hdA).elim
      have hdA' := mbody_bind_inr_done hdA
      obtain ⟨rfl, rfl⟩ := MSteps.of_lift h1
      have _ := mbody_lift_done_ok hd1
      obtain ⟨a1, a2⟩ := a
      cases a1 with
      | none =>
        dsimp only at h2 hdA'
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h2
        have hb_eq := Result.ok_injective (mbody_lift_done_ok hdA')
        subst hb_eq
        obtain ⟨rfl, _⟩ := MSteps.of_lift hB
        exact (mbody_lift_call_false hcallB).elim
      | some idx =>
        dsimp only at h2 hdA'
        rcases MSteps.of_bind h2 with ⟨f3, rfl, _⟩ | ⟨a1, f3', q3, f4, rfl, h3, hd3, h4⟩
        · exact (mbody_bind_inl_done_false hdA').elim
        have hdA'' := mbody_bind_inr_done hdA'
        have h3b := MSteps.of_ofBody h3
        let b3 : Body Generated.signature (std.sync.once_lock.OnceLock (lv.Value k) × Unit) :=
          (Body.read (σ := Generated.signature) (.onceLockNew k lv) ()).bind fun ol =>
            Body.lift (ok (ol, p.1.f))
        have hev3 : b3.eval b3.entry q1 = ok (a1, q3) :=
          Body.stepsTo_to_eval b3 h3b (mbody_ofBody_done hd3)
        obtain ⟨ol, mid1, hread_ol, hlift_ol⟩ := gbind_ok hev3
        obtain ⟨t, hq1_eq⟩ := FinePages.gread_ok hread_ol
        obtain ⟨ha1_eq, hmid1⟩ := glift_ok hlift_ol
        subst hmid1
        cases Result.ok_injective ha1_eq
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h4
        have hb_eq := Result.ok_injective (mbody_lift_done_ok hdA'')
        subst hb_eq
        rcases MSteps.of_bind hB with ⟨f5, rfl, _⟩ | ⟨acc, f5', q5, f6, rfl, h5, hd5, h6⟩
        · exact (mbody_noCall_bind_inl_call_false (fun _ _ _ _ => mbody_lift_call_false) hcallB).elim
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift h5
        have hpush := mbody_lift_done_ok hd5
        obtain ⟨rfl, rfl⟩ := MSteps.of_call h6
        obtain ⟨_, hcallC⟩ := mbody_bind_inr_call hcallB
        simp only [MBody.call] at hcallC
        cases hcallC
        let ol' : std.sync.once_lock.OnceLock (lv.Value k) := ol
        have hval_push : acc.val = p.2.val ++ [ol'] := vec_push_val_of_ok hpush
        have hol_tag : Tag ol' p.2.val.length := by
          rw [← hcnt]
          exact htag pre ol' t q' (hq_eq.trans (congrArg (pre ++ ·) hq1_eq))
        refine ⟨⟨pre ++ [⟨.onceLockNew k lv, (), ol', t⟩], ?_, ?_⟩, ?_⟩
        · rw [hq_eq, hq1_eq, List.append_assoc]; rfl
        · rw [countOnceLockNew_append, hcnt, hval_push, List.length_append, List.length_singleton]
          simp [countOnceLockNew, isOnceLockNewSite_self]
        · rw [hval_push]
          exact list_getElem_push_all hall hol_tag)
    (by
      intro p qc f₁ q' out hInv hms hd
      obtain ⟨-, hall⟩ := hInv
      unfold onceLockVecLoopM at hms hd
      rcases MSteps.of_bind hms with ⟨fA, rfl, _⟩ | ⟨b, fA', qA, fB, rfl, _, _, hB⟩
      · exact (mbody_bind_inl_done_false hd).elim
      have hdB := mbody_bind_inr_done hd
      obtain ⟨b1, b2⟩ := b
      cases b1 with
      | none =>
        dsimp only at hB hdB
        obtain ⟨rfl, rfl⟩ := MSteps.of_lift hB
        cases Result.ok_injective (mbody_lift_done_ok hdB)
        exact hall
      | some val =>
        dsimp only at hB hdB
        rcases MSteps.of_bind hB with ⟨f5, rfl, _⟩ | ⟨acc, f5', q5, f6, rfl, _, _, h6⟩
        · exact (mbody_bind_inl_done_false hdB).elim
        · obtain ⟨rfl, rfl⟩ := MSteps.of_call h6
          have hdC := mbody_bind_inr_done hdB
          simp [MBody.call] at hdC)
    ⟨⟨[], rfl, rfl⟩, fun _ hj => by simp [alloc.vec.Vec.new] at hj⟩
    hst
  obtain ⟨_, hcases⟩ := hmut
  obtain ⟨cur, arg, frame, cont⟩ := fr
  cases cur
  rcases hcases with ⟨qc, _, hInv, hms⟩ | ⟨out, hdv, hQv⟩
  · change (Body.mutual (onceLockVecLoopM k lv) () _).next ⟨(), arg, frame, cont⟩ = _ at hdone
    dsimp only [Body.mutual] at hdone
    cases hmn : (onceLockVecLoopM k lv () arg).next frame with
    | done out =>
      rw [hmn] at hdone
      cases cont with
      | nil =>
        simp only at hdone; cases hdone
        obtain ⟨-, hall⟩ := hInv
        dsimp only at hms
        unfold onceLockVecLoopM at hms hmn
        rcases MSteps.of_bind hms with ⟨fA, rfl, _⟩ | ⟨b, _, _, fB, rfl, _, _, hB⟩
        · exact (mbody_bind_inl_done_false hmn).elim
        have hmnB := mbody_bind_inr_done hmn
        obtain ⟨b1, b2⟩ := b
        cases b1 with
        | none =>
          dsimp only at hB hmnB
          obtain ⟨rfl, rfl⟩ := MSteps.of_lift hB
          cases Result.ok_injective (mbody_lift_done_ok hmnB)
          exact hall
        | some _ =>
          dsimp only at hB hmnB
          rcases MSteps.of_bind hB with ⟨f5, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _, h6⟩
          · exact (mbody_bind_inl_done_false hmnB).elim
          · obtain ⟨rfl, rfl⟩ := MSteps.of_call h6
            have hmnC := mbody_bind_inr_done hmnB
            simp [MBody.call] at hmnC
      | cons _ _ => simp at hdone
    | _ => rw [hmn] at hdone; cases hdone
  · change (Body.mutual (onceLockVecLoopM k lv) () _).next ⟨(), arg, frame, cont⟩ = _ at hdone
    dsimp only [Body.mutual] at hdone
    rw [hdv] at hdone
    cases cont with
    | nil => simp only at hdone; cases hdone; exact hQv
    | cons _ _ => simp at hdone

/-! #### `cacheNewBody`, `pagesNew`, `pagesRenewed`, and `onceLockInitSuper` -/

theorem cacheNewBody_stepsTo_mutexNew (k : PageRecordKind)
    {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q mid : Cursor Generated.signature} {fr : (cacheNewBody k img len).Frame}
    {arg : Generated.Arg (.mutexNew (.residents k))} {res}
    (h : StepsTo (cacheNewBody k img len).step (cacheNewBody k img len).entry q fr mid)
    (hr : (cacheNewBody k img len).next fr = .read (.mutexNew (.residents k)) arg res) :
    ResidentsParkedOK k img arg := by
  unfold cacheNewBody at h hr
  obtain ⟨_, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨_, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨vd, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨vd1, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨hm, _, _, hhm, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨m, t, q1, gf, res_g, -, rfl, h2, hr2⟩
  · cases eq_of_heq harg_eq
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    simp only [rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok] at hhm
    cases Result.ok_injective hhm
    exact residentsParkedOK_of_empty k img rfl
  · have hs : Generated.Site.mutexNew (.residents k) = .onceLockNew k .super :=
      h2.readsWithin (P := fun (s : Generated.Site) => s = .onceLockNew k .super)
        (.bind (.lift _) fun _ => .bind (.bind (.lift _) fun _ =>
          .bind (.block (fun u p => by cases u; exact onceLockVecLoopM_readsWithin k .super p) () _)
            fun _ => .lift _) fun _ => .lift _) hr2
    cases hs

theorem cacheNewBody_eval (k : PageRecordKind)
    {tags : PageTags} {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q : Cursor Generated.signature} {c : storage.page_cache.Cache k.Elem}
    (hev : (cacheNewBody k img len).eval (cacheNewBody k img len).entry q = ok (c, []))
    (hres : ∀ arg m t suf, q = ⟨.mutexNew (.residents k), arg, m, t⟩ :: suf →
      tags.resTag m.cell = some (k, img))
    (hsup : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
      tags.superTag ol.cell = some (k, img, countOnceLockNew k .super pre₁)) :
    c.image = img ∧ CacheTagged tags c := by
  unfold cacheNewBody at hev
  obtain ⟨num_pages, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨num_super, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨vd, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨vd1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨hm, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨m, q1, hrm, hev⟩ := gbind_ok hev
  obtain ⟨tm, hq_eq⟩ := FinePages.gread_ok hrm
  have hm_tag : tags.resTag m.cell = some (k, img) := hres _ m tm q1 hq_eq
  obtain ⟨m1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨s, q2, hs_ev, hc_ev⟩ := gbind_ok hev
  obtain ⟨hc_ok, hq2⟩ := glift_ok hc_ev
  subst hq2
  cases Result.ok_injective hc_ok
  obtain ⟨it, _, hs_ev⟩ := gbind_lift_ok hs_ev
  obtain ⟨v, q3, hv_ev, hslice_ev⟩ := gbind_ok hs_ev
  obtain ⟨hslice_ok, hq3⟩ := glift_ok hslice_ev
  subst hq3
  cases Result.ok_injective hslice_ok
  have hvec := onceLockVecLoop_eval k .super
    (fun ol j => tags.superTag ol.cell = some (k, img, j)) hv_ev
    (fun pre₁ ol t suf hq1 => by
      have hfull : q = (⟨.mutexNew (.residents k),
          { bytes := 0#usize, active := vd, probation := vd1, probation_bytes := 0#usize, parked := hm },
          m, tm⟩ :: pre₁) ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf := by
        rw [hq_eq, hq1]; rfl
      have hst := hsup _ ol t suf hfull
      simpa [countOnceLockNew, isOnceLockNewSite] using hst)
  exact ⟨rfl, ⟨k, hm_tag⟩, fun j hj => ⟨k, hvec j hj⟩⟩

theorem pagesNew_stepsTo_mutexNew (k : PageRecordKind)
    {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesNew k) (img, len)).Frame}
    {arg : Generated.Arg (.mutexNew (.residents k))} {res}
    (h : StepsTo (Twin.fineOp (.pagesNew k) (img, len)).step
      (Twin.fineOp (.pagesNew k) (img, len)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesNew k) (img, len)).next fr = .read (.mutexNew (.residents k)) arg res) :
    ResidentsParkedOK k img arg := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesNew_eq k img len) h hr
  unfold pagesNewBody at h hr
  rcases StepsTo.of_bind h with ⟨bf, rfl, h1⟩ | ⟨c, q1, gf, rfl, _, h2⟩
  · simp only [Body.bind] at hr
    cases hcn : (cacheNewBody k img len).next bf with
    | read k' a' r' =>
      rw [hcn] at hr; simp only [Next.translate] at hr; cases hr
      exact cacheNewBody_stepsTo_mutexNew k h1 hcn
    | _ => rw [hcn] at hr; simp [Next.translate] at hr
  · obtain ⟨_, hr2⟩ := body_next_bind_inr_read hr
    exact (body_lift_next_read_false hr2).elim

theorem pagesNew_eval (k : PageRecordKind)
    {tags : PageTags} {img : alloc.sync.Arc flat.Image} {len : Usize}
    {q : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (hev : (Twin.fineOp (.pagesNew k) (img, len)).eval
      (Twin.fineOp (.pagesNew k) (img, len)).entry q = ok (r, []))
    (hres : ∀ arg m t suf, q = ⟨.mutexNew (.residents k), arg, m, t⟩ :: suf →
      tags.resTag m.cell = some (k, img))
    (hsup : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
      tags.superTag ol.cell = some (k, img, countOnceLockNew k .super pre₁)) :
    CacheTagged tags r.cache := by
  have hev := eval_of_eq (twin_fineOp_pagesNew_eq k img len) hev
  unfold pagesNewBody at hev
  obtain ⟨c, q1, hc_ev, hr_ev⟩ := gbind_ok hev
  obtain ⟨hr_ok, hq1⟩ := glift_ok hr_ev
  subst hq1
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hr_ok
  cases Result.ok_injective hr_ok
  exact (cacheNewBody_eval k hc_ev hres hsup).2

theorem pagesRenewed_stepsTo_mutexNew (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesRenewed k) p).Frame}
    {arg : Generated.Arg (.mutexNew (.residents k))} {res}
    (h : StepsTo (Twin.fineOp (.pagesRenewed k) p).step
      (Twin.fineOp (.pagesRenewed k) p).entry q fr mid)
    (hr : (Twin.fineOp (.pagesRenewed k) p).next fr = .read (.mutexNew (.residents k)) arg res) :
    ResidentsParkedOK k p.cache.image arg := by
  obtain ⟨fr', res', h0, hr0⟩ := stepsTo_read_of_eq (twin_fineOp_pagesRenewed_eq k p) h hr
  unfold pagesRenewedBody at h0 hr0
  obtain ⟨c, _, _, hc, rfl, h1, hr1⟩ := StepsTo.of_bind_lift_read h0 hr0
  obtain ⟨a, _, _, ha, rfl, h2, hr2⟩ := StepsTo.of_bind_lift_read h1 hr1
  obtain ⟨c1, _, _, hc1, rfl, h3, hr3⟩ := StepsTo.of_bind_lift_read h2 hr2
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hc ha hc1
  have hc_eq : p.cache = c := Result.ok_injective hc
  have ha_eq : c.image = a := Result.ok_injective ha
  have hc1_eq : p.cache = c1 := Result.ok_injective hc1
  subst hc_eq; subst ha_eq; subst hc1_eq
  rcases StepsTo.of_bind h3 with ⟨bf, rfl, h4⟩ | ⟨c2, q1, gf, rfl, _, h4⟩
  · simp only [Body.bind] at hr3
    cases hcn : (cacheNewBody k p.cache.image p.cache.len).next bf with
    | read k' a' r' =>
      rw [hcn] at hr3; simp only [Next.translate] at hr3; cases hr3
      exact cacheNewBody_stepsTo_mutexNew k h4 hcn
    | _ => rw [hcn] at hr3; simp [Next.translate] at hr3
  · obtain ⟨_, hr4⟩ := body_next_bind_inr_read hr3
    exact (body_lift_next_read_false hr4).elim

theorem pagesRenewed_eval (k : PageRecordKind)
    {tags : PageTags} {p : storage.page_cache.Pages k.Elem}
    {q : Cursor Generated.signature} {r : storage.page_cache.Pages k.Elem}
    (hev : (Twin.fineOp (.pagesRenewed k) p).eval
      (Twin.fineOp (.pagesRenewed k) p).entry q = ok (r, []))
    (hres : ∀ arg m t suf, q = ⟨.mutexNew (.residents k), arg, m, t⟩ :: suf →
      tags.resTag m.cell = some (k, p.cache.image))
    (hsup : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .super, (), ol, t⟩ :: suf →
      tags.superTag ol.cell = some (k, p.cache.image, countOnceLockNew k .super pre₁)) :
    CacheTagged tags r.cache := by
  have hev := eval_of_eq (twin_fineOp_pagesRenewed_eq k p) hev
  unfold pagesRenewedBody at hev
  obtain ⟨c, hc, hev⟩ := gbind_lift_ok hev
  obtain ⟨a, ha, hev⟩ := gbind_lift_ok hev
  obtain ⟨c1, hc1, hev⟩ := gbind_lift_ok hev
  simp only [lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone] at hc ha hc1
  cases Result.ok_injective hc; cases Result.ok_injective ha; cases Result.ok_injective hc1
  obtain ⟨c2, q1, hc_ev, hr_ev⟩ := gbind_ok hev
  obtain ⟨hr_ok, hq1⟩ := glift_ok hr_ev
  subst hq1
  simp only [lift, alloc.sync.Arc.new, bind_ok] at hr_ok
  cases Result.ok_injective hr_ok
  exact (cacheNewBody_eval k hc_ev hres hsup).2

theorem onceLockInitSuper_eval (k : PageRecordKind)
    {tags : PageTags} {si : Usize} {c : storage.page_cache.Cache k.Elem}
    {q : Cursor Generated.signature} {sub : OnceLockLevel.super.Value k}
    (hev : (onceLockInitCode k .super (si, c)).eval
      (onceLockInitCode k .super (si, c)).entry q = ok (sub, []))
    (hpg : ∀ pre₁ ol t suf, q = pre₁ ++ ⟨.onceLockNew k .page, (), ol, t⟩ :: suf →
      tags.pageTag ol.cell = some (k, c.image, si.val * 64 + countOnceLockNew k .page pre₁)) :
    ∀ j (hj : j < sub.val.length), tags.pageTag sub.val[j].cell = some (k, c.image, si.val * 64 + j) := by
  have hev := eval_of_eq (onceLockInitCode_super_eq k (si, c)) hev
  unfold onceLockInitSuperBody at hev
  obtain ⟨base, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨i1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨count, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨m, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨it, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨v, q1, hv_ev, hs_ev⟩ := gbind_ok hev
  obtain ⟨hs_ok, hq1⟩ := glift_ok hs_ev
  subst hq1
  cases Result.ok_injective hs_ok
  exact onceLockVecLoop_eval k .page
    (fun ol j => tags.pageTag ol.cell = some (k, c.image, si.val * 64 + j)) hv_ev hpg

/-! #### `pagesShare`, `pagesBytes`, and `pagesGet` -/

theorem pagesShare_eval (k : PageRecordKind)
    {p r : storage.page_cache.Pages k.Elem} {q : Cursor Generated.signature}
    (hev : (Twin.fineOp (.pagesShare k) p).eval
      (Twin.fineOp (.pagesShare k) p).entry q = ok (r, [])) :
    r = p := by
  have hev := eval_of_eq (twin_fineOp_pagesShare_eq k p) hev
  unfold pagesShareBody at hev
  obtain ⟨hs, -⟩ := glift_ok hev
  unfold storage.page_cache.Pages.share at hs
  simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
  cases Result.ok_injective hs
  rfl

theorem pagesBytes_stepsTo_unlock (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesBytes k) p).Frame}
    {g : Generated.Arg (.mutexUnlock (.residents k))} {res}
    (h : StepsTo (Twin.fineOp (.pagesBytes k) p).step
      (Twin.fineOp (.pagesBytes k) p).entry q fr mid)
    (hr : (Twin.fineOp (.pagesBytes k) p).next fr = .read (.mutexUnlock (.residents k)) g res) :
    ∃ t, ⟨.mutexLock (.residents k), p.cache.residents, .Ok g, t⟩ ∈ q := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesBytes_eq k p) h hr
  unfold pagesBytesBody at h hr
  obtain ⟨c, _, _, hc, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  simp only [lift, alloc.sync.Arc.deref] at hc
  cases Result.ok_injective hc
  obtain ⟨r, t, q1, _, _, hq, rfl, h, hr⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
  obtain ⟨residents, _, _, hunw, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨r1, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨_, _, _, gf, _, -, rfl, h2, hr2⟩
  · cases eq_of_heq harg_eq
    cases r with
    | Ok g0 =>
      simp only [core.result.Result.unwrap] at hunw
      cases Result.ok_injective hunw
      exact ⟨t, hq ▸ List.mem_cons_self⟩
    | Err _ =>
      simp only [core.result.Result.unwrap] at hunw
      exact (result_fail_ne_ok hunw).elim
  · exact (body_lift_next_read_false hr2).elim

theorem pagesGet_stepsTo_super (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesGet k) (p, i)).Frame}
    {ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)}
    {si : Usize} {c : storage.page_cache.Cache k.Elem} {res}
    (h : StepsTo (Twin.fineOp (.pagesGet k) (p, i)).step
      (Twin.fineOp (.pagesGet k) (p, i)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesGet k) (p, i)).next fr =
      .read (.onceLockGetOrInit k .super) (ol, (si, c)) res) :
    c = p.cache ∧ ∃ (hlt : si.val < p.cache.cache.val.length), p.cache.cache.val[si.val] = ol := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesGet_eq k p i) h hr
  unfold pagesGetBody at h hr
  obtain ⟨c0, _, _, hc0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  simp only [lift, alloc.sync.Arc.deref] at hc0
  cases Result.ok_injective hc0
  obtain ⟨page, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨super_idx, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨sub_idx, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨ol0, _, _, hol0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, -, -, harg_eq⟩ | ⟨sub, _, _, _, _, -, rfl, h, hr⟩
  · cases eq_of_heq harg_eq
    obtain ⟨hlt, hget⟩ := Leap.Refinement.Models.slice_index_val hol0
    exact ⟨rfl, hlt, hget.symm⟩
  · obtain ⟨ol1, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
    obtain ⟨_, _, _, gf, _, -, rfl, h2, hr2⟩ :=
      StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
    exact (body_lift_next_read_false hr2).elim

theorem pagesGet_stepsTo_page (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q mid : Cursor Generated.signature} {fr : (Twin.fineOp (.pagesGet k) (p, i)).Frame}
    {ol1 : std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k)}
    {c : storage.page_cache.Cache k.Elem} {page : Usize} {res}
    (h : StepsTo (Twin.fineOp (.pagesGet k) (p, i)).step
      (Twin.fineOp (.pagesGet k) (p, i)).entry q fr mid)
    (hr : (Twin.fineOp (.pagesGet k) (p, i)).next fr =
      .read (.onceLockGetOrInit k .page) (ol1, (c, page)) res) :
    c = p.cache ∧
    ∃ (ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))
      (si sub_idx : Usize) (sub : OnceLockLevel.super.Value k) (t₁ : Nat),
      q = ⟨.onceLockGetOrInit k .super, (ol, (si, p.cache)), sub, t₁⟩ :: mid ∧
      si.val = page.val / 64 ∧ sub_idx.val = page.val % 64 ∧
      (∃ (h1 : si.val < p.cache.cache.val.length), p.cache.cache.val[si.val] = ol) ∧
      (∃ (h2 : sub_idx.val < sub.val.length), sub.val[sub_idx.val] = ol1) := by
  obtain ⟨fr', res', h, hr⟩ := stepsTo_read_of_eq (twin_fineOp_pagesGet_eq k p i) h hr
  unfold pagesGetBody at h hr
  obtain ⟨c0, _, _, hc0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  simp only [lift, alloc.sync.Arc.deref] at hc0
  cases Result.ok_injective hc0
  obtain ⟨pg0, _, _, _, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨super_idx, _, _, hdiv, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨sub_idx, _, _, hmod, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨ol0, _, _, hol0, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  obtain ⟨sub, t₁, q1, _, _, hq, rfl, h, hr⟩ :=
    StepsTo.of_bind_read_ne (by intro hc; cases hc) h hr
  obtain ⟨ol1', _, _, hol1, rfl, h, hr⟩ := StepsTo.of_bind_lift_read h hr
  rcases StepsTo.of_bind_read_step h hr with ⟨rfl, hq1_mid, -, harg_eq⟩ | ⟨_, _, _, gf, _, -, rfl, h2, hr2⟩
  · cases eq_of_heq harg_eq
    have hsp : storage.page_cache.SUPER_PAGES.val ≠ 0 := by rw [super_pages_val_eq_64]; decide
    obtain ⟨qdiv, hqdiv, hqdiv_v⟩ := usize_div_val page storage.page_cache.SUPER_PAGES hsp
    rw [hqdiv] at hdiv; cases Result.ok_injective hdiv
    obtain ⟨rmod, hrmod, hrmod_v⟩ := usize_mod_val page storage.page_cache.SUPER_PAGES hsp
    rw [hrmod] at hmod; cases Result.ok_injective hmod
    rw [super_pages_val_eq_64] at hqdiv_v hrmod_v
    obtain ⟨h1, hg1⟩ := Leap.Refinement.Models.slice_index_val hol0
    obtain ⟨h2, hg2⟩ := Leap.Refinement.Models.slice_index_val hol1
    exact ⟨rfl, ol0, super_idx, sub_idx, sub, t₁, hq1_mid ▸ hq, hqdiv_v, hrmod_v,
      ⟨h1, hg1.symm⟩, ⟨h2, hg2.symm⟩⟩
  · exact (body_lift_next_read_false hr2).elim

theorem pagesGet_eval (k : PageRecordKind)
    {p : storage.page_cache.Pages k.Elem} {i : Usize}
    {q : Cursor Generated.signature} {reply : k.Elem}
    (hev : (Twin.fineOp (.pagesGet k) (p, i)).eval
      (Twin.fineOp (.pagesGet k) (p, i)).entry q = ok (reply, [])) :
    ∃ (ol : std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k))
      (si : Usize) (sub : OnceLockLevel.super.Value k)
      (ol1 : std.sync.once_lock.OnceLock (OnceLockLevel.page.Value k))
      (page : Usize) (values : OnceLockLevel.page.Value k)
      (rem : Usize) (t₁ t₂ : Nat),
      q = [⟨.onceLockGetOrInit k .super, (ol, (si, p.cache)), sub, t₁⟩,
           ⟨.onceLockGetOrInit k .page, (ol1, (p.cache, page)), values, t₂⟩] ∧
      page.val = i.val / 64 ∧ rem.val = i.val % 64 ∧
      Slice.index_usize values rem = ok reply := by
  have hev := eval_of_eq (twin_fineOp_pagesGet_eq k p i) hev
  unfold pagesGetBody at hev
  obtain ⟨c0, hc0, hev⟩ := gbind_lift_ok hev
  simp only [lift, alloc.sync.Arc.deref] at hc0
  cases Result.ok_injective hc0
  obtain ⟨page, hpg, hev⟩ := gbind_lift_ok hev
  obtain ⟨si, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨sub_idx, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨ol, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨sub, q1, hsup, hev⟩ := gbind_ok hev
  obtain ⟨t₁, hq_eq⟩ := FinePages.gread_ok hsup
  obtain ⟨ol1, _, hev⟩ := gbind_lift_ok hev
  obtain ⟨values, q2, hpage, hev⟩ := gbind_ok hev
  obtain ⟨t₂, hq1_eq⟩ := FinePages.gread_ok hpage
  obtain ⟨hfin, hq2⟩ := glift_ok hev
  subst hq2
  obtain ⟨rem, hrem, hidx⟩ := bind_eq_ok hfin
  have hpg_nz : storage.page_cache.PAGE.val ≠ 0 := by rw [page_val_eq_64]; decide
  obtain ⟨qdiv, hqdiv, hqdiv_v⟩ := usize_div_val i storage.page_cache.PAGE hpg_nz
  rw [hqdiv] at hpg; cases Result.ok_injective hpg
  obtain ⟨rmod, hrmod, hrmod_v⟩ := usize_mod_val i storage.page_cache.PAGE hpg_nz
  rw [hrmod] at hrem; cases Result.ok_injective hrem
  rw [page_val_eq_64] at hqdiv_v hrmod_v
  exact ⟨ol, si, sub, ol1, page, values, rem, t₁, t₂, by rw [hq_eq, hq1_eq], hqdiv_v, hrmod_v, hidx⟩

end Leap.Host.PagesRel
