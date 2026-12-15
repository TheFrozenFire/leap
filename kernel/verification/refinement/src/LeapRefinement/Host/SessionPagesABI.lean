module

public import LeapRefinement.Host.PageCacheReplies
public import LeapRefinement.Host.Concurrent

/-!
# Session ABI instantiation of `PagesABI` and `session_pagesGet_replyOK`

Instantiates `Leap.Host.PageCacheReplies.PagesABI` for `sessionABI` / `sessionPublicOps` /
`sessionEntryCode` using `TwinPagesRel` and `EntrySameHistories.sessionEntry_sameHistories`,
discharging the session-surface `.pagesGet` reply rule with zero new premises and exporting the
per-call `sessionArgsOK`, `sessionRetOK`, and `sessionEntry_relOK` lemmas for direct reuse in
`m6PagesABI`.
-/

@[expose] public section

namespace Leap.Host.SessionPagesABI

open Aeneas Aeneas.Std Result Kernel
open Leap.Statement Leap.EndStatement Leap.Host Leap.Host.Generated Leap.Host.Occurrence
open Leap.Host.PagesRel Leap.Host.PageCacheReplies

/-- Every live `parse.Input` handle stored in `HostState` satisfies `InputOK P`. -/
def sessionHostStateOK (P : PagesPred) (st : HostState) : Prop :=
  ∀ iid inp, st.inputs iid = some inp → InputOK P inp

theorem sessionHostStateOK_empty (P : PagesPred) : sessionHostStateOK P HostState.empty := by
  intro iid inp h
  cases h

theorem sessionHostStateOK_mono {P Q : PagesPred} (h : PagesPred.Le P Q) {st : HostState}
    (hs : sessionHostStateOK P st) : sessionHostStateOK Q st :=
  fun iid inp hi => InputOK.mono h (hs iid inp hi)

/-- Per-call argument validity for `sessionABI`: every input operand carries `InputOK P`. -/
def sessionArgsOK (P : PagesPred) : (c : Call) → SessionArgs c → Prop
  | .newInput _, _ => True
  | .strName .., args => InputOK P args.val
  | .whnfUnder .., args => InputOK P args.val
  | .inferUnder .., args => InputOK P args.val
  | .defEqUnder .., args => InputOK P args.val
  | .commitCp .., args => InputOK P args.1
  | .rollbackCp .., args => InputOK P args.1
  | .numName .., args => InputOK P args
  | .level .., args => InputOK P args
  | .node .., args => InputOK P args
  | .declare .., args => InputOK P args
  | .flush .., args => InputOK P args
  | .checkpoint .., args => InputOK P args
  | .releaseMem .., args => InputOK P args
  | .inspect .., args => InputOK P args
  | .viewOp .., args => InputOK P args
  | .takeRelease .., args => InputOK P args

theorem sessionArgsOK_mono {P Q : PagesPred} (h : PagesPred.Le P Q)
    {c : Call} {args : SessionArgs c} (ha : sessionArgsOK P c args) :
    sessionArgsOK Q c args := by
  cases c with
  | newInput _ => trivial
  | _ => exact InputOK.mono h ha

/-- Per-call return validity for `sessionABI`: every returned `parse.Input` carries `InputOK P`. -/
def sessionRetOK (P : PagesPred) :
    (c : Call) → (args : SessionArgs c) → (sessionEntryCode c args).Output → Prop
  | .newInput _, _, inp => InputOK P inp
  | .inspect _ _, _, _ => True
  | .checkpoint _, _, p => InputOK P p.2
  | .strName .., _, p => InputOK P p.2
  | .numName .., _, p => InputOK P p.2
  | .level .., _, p => InputOK P p.2
  | .node .., _, p => InputOK P p.2
  | .declare .., _, p => InputOK P p.2
  | .flush .., _, p => InputOK P p.2
  | .commitCp .., _, p => InputOK P p.2
  | .rollbackCp .., _, p => InputOK P p.2
  | .whnfUnder .., _, p => InputOK P p.2
  | .inferUnder .., _, p => InputOK P p.2
  | .defEqUnder .., _, p => InputOK P p.2
  | .releaseMem .., _, p => InputOK P p.2
  | .viewOp _ (.declarationName _), _, p => InputOK P p.2
  | .viewOp _ (.displayName _), _, p => InputOK P p.2
  | .takeRelease .., _, p => InputOK P p.2

private theorem takeLargeCheckingRelease_inputOK {P : PagesPred} {inp : parse.Input}
    (hi : InputOK P inp) {v : Bool × parse.Input}
    (hv : parse.Input.take_large_checking_release inp = ok v) :
    InputOK P v.2 := by
  unfold parse.Input.take_large_checking_release core.mem.take at hv
  simp only [bind_ok, core.default.DefaultBool.default] at hv
  cases Result.ok_injective hv
  exact hi

/-- Every session call's coarse body satisfies `Body.RelOK (A_coarse P) (R_coarse P) (sessionRetOK P c args)`. -/
theorem sessionEntry_relOK (P : PagesPred) (c : Call) (args : SessionArgs c)
    (ha : sessionArgsOK P c args) :
    Body.RelOK (A_coarse P) (R_coarse P) (sessionRetOK P c args) (coarseEntry c args).body := by
  cases c with
  | newInput threads =>
    exact Leap.Host.PagesRel.Body.Kernel.parse.Input.new P threads
  | strName _ pfx s =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.str_name P args.val ha pfx (stringToStr s args.property))
  | numName _ pfx k =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.num_name P args ha pfx k)
  | level _ u =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.level P args ha u)
  | node _ e =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.node P args ha e)
  | declare _ d =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.declaration.Input.declare P args ha d)
  | flush _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.flush P args ha)
  | checkpoint _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.transaction.Input.checkpoint P args ha)
  | commitCp _ _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.transaction.Input.commit_checkpoint P args.1 ha args.2)
  | rollbackCp _ _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.transaction.Input.rollback P args.1 ha args.2)
  | whnfUnder _ params e n =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.query.Input.whnf_under P args.val ha
        (listToVec params args.property) e n)
  | inferUnder _ params e n =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.query.Input.infer_under P args.val ha
        (listToVec params args.property) e n)
  | defEqUnder _ params a b n =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.query.Input.is_def_eq_under P args.val ha
        (listToVec params args.property) a b n)
  | releaseMem _ =>
    exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h.2)
      (Leap.Host.PagesRel.Body.Kernel.parse.Input.release_checking_memory P args ha)
  | inspect _ op =>
    cases op with
    | getDecl n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.get_decl P args ha n)
    | nameKey n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.name_key P args ha n)
    | nameText n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.name_text P args ha n)
    | nameCount =>
      exact Body.RelOK.lift (fun _ _ => trivial)
    | getLevel l =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.get_level P args ha l)
    | getNode e =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.Input.get_node P args ha e)
    | termCounts =>
      exact Body.RelOK.lift (fun _ _ => trivial)
    | visibleConstant n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.visible_constant P args ha n)
    | declared n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.declared P args ha n)
    | repeated n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ _ => trivial)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.repeated P args ha n)
    | viewGeneration =>
      dsimp only [coarseEntry, sessionRetOK]
      exact Body.RelOK.lift (fun _ _ => trivial)
  | viewOp _ op =>
    cases op with
    | declarationName n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.declaration_name P args ha n)
    | displayName n =>
      exact Body.RelOK.weaken (fun _ _ h => h) (fun _ h => h)
        (Leap.Host.PagesRel.Body.Kernel.parse.views.Input.display_name P args ha n)
  | takeRelease _ =>
    exact Body.RelOK.lift (fun _ hv => takeLargeCheckingRelease_inputOK ha hv)

private theorem setKey_inputs_ok {P : PagesPred} {st : HostState}
    (hs : sessionHostStateOK P st) {iid : InputId} {inp : parse.Input} (hi : InputOK P inp) :
    ∀ j x, setKey st.inputs iid (some inp) j = some x → InputOK P x := by
  intro j x hj
  unfold setKey at hj
  by_cases hje : j = iid
  · simp only [hje, ↓reduceIte] at hj; cases Option.some.inj hj; exact hi
  · simp only [hje, ↓reduceIte] at hj; exact hs j x hj

private theorem setKey_inputs_none_ok {P : PagesPred} {st : HostState}
    (hs : sessionHostStateOK P st) {iid : InputId} :
    ∀ j x, setKey st.inputs iid none j = some x → InputOK P x := by
  intro j x hj
  unfold setKey at hj
  by_cases hje : j = iid
  · simp only [hje, ↓reduceIte] at hj; cases hj
  · simp only [hje, ↓reduceIte] at hj; exact hs j x hj

theorem sessionEnter_ok (P : PagesPred) {st : HostState} {c : Call} {args : SessionArgs c}
    (hs : sessionHostStateOK P st) (hat : sessionArgsAt st c = some args) :
    sessionArgsOK P c args := by
  cases c with
  | newInput _ => trivial
  | strName iid _ s =>
    simp only [sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, hsub⟩ := hat
    split at hsub
    · cases Option.some.inj hsub; exact hs iid x hx
    · cases hsub
  | whnfUnder iid ps _ _ | inferUnder iid ps _ _ | defEqUnder iid ps _ _ _ =>
    simp only [sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, hsub⟩ := hat
    split at hsub
    · cases Option.some.inj hsub; exact hs iid x hx
    · cases hsub
  | commitCp iid _ | rollbackCp iid _ =>
    simp only [sessionArgsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hat
    obtain ⟨x, hx, _, _, hpair⟩ := hat
    cases Option.some.inj hpair
    exact hs iid x hx
  | numName iid _ _ | level iid _ | node iid _ | declare iid _ | flush iid
  | checkpoint iid | releaseMem iid | inspect iid _ | viewOp iid _ | takeRelease iid =>
    exact hs iid args hat

theorem sessionLeave_ok (P : PagesPred) {st st' : HostState} {c : Call} {args : SessionArgs c}
    {ret : CallReturn c} {out : SessionWriteback c args ret}
    (hs : sessionHostStateOK P st)
    (hret : sessionRetOK P c args ((sessionEntryCode c args).pack ⟨ret, out⟩))
    (hlv : sessionLeaveState st c args ret out = some st') :
    sessionHostStateOK P st' := by
  cases c with
  | newInput _ =>
    dsimp only [sessionLeaveState] at hlv
    split at hlv
    · cases Option.some.inj hlv
      exact setKey_inputs_ok hs hret
    · cases hlv
  | inspect _ _ =>
    cases Option.some.inj hlv; exact hs
  | checkpoint iid =>
    cases ret with
    | Ok tid =>
      rcases out with ⟨inp', raw⟩
      cases raw with
      | Ok cp =>
        dsimp only [sessionLeaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv
          exact setKey_inputs_ok hs hret
        · cases hlv
      | Err _ => cases hlv
    | Err e₁ =>
      rcases out with ⟨inp', raw⟩
      cases raw with
      | Ok _ => cases hlv
      | Err e₂ =>
        dsimp only [sessionLeaveState] at hlv
        split at hlv
        · cases Option.some.inj hlv
          exact setKey_inputs_ok hs hret
        · cases hlv
  | commitCp iid tid =>
    cases ret with
    | Ok u =>
      cases u
      dsimp only [sessionLeaveState] at hlv
      split at hlv
      · split at hlv
        · cases Option.some.inj hlv
          exact setKey_inputs_ok hs hret
        · cases hlv
      · cases hlv
    | Err _ =>
      cases Option.some.inj hlv
      exact setKey_inputs_ok hs hret
  | rollbackCp iid tid =>
    cases ret with
    | Ok u =>
      cases u
      dsimp only [sessionLeaveState] at hlv
      split at hlv
      · split at hlv
        · cases Option.some.inj hlv
          exact setKey_inputs_ok hs hret
        · cases hlv
      · cases hlv
    | Err _ =>
      cases Option.some.inj hlv
      exact setKey_inputs_ok hs hret
  | viewOp iid op =>
    cases op with
    | declarationName _ | displayName _ =>
      cases Option.some.inj hlv
      exact setKey_inputs_ok hs hret
  | strName _ _ _ | numName _ _ _ | level _ _ | node _ _ | declare _ _ | flush _
  | whnfUnder _ _ _ _ | inferUnder _ _ _ _ | defEqUnder _ _ _ _ _ | releaseMem _ | takeRelease _ =>
    cases Option.some.inj hlv
    exact setKey_inputs_ok hs hret

theorem sessionDrop_ok (P : PagesPred) {st st' : HostState} {d : SessionDrop}
    (hs : sessionHostStateOK P st) (hd : sessionDropState st d = some st') :
    sessionHostStateOK P st' := by
  cases d with
  | input iid =>
    cases Option.some.inj hd
    exact setKey_inputs_none_ok hs
  | token _ =>
    cases Option.some.inj hd
    exact hs

/-- Concrete `PagesABI` instance for `sessionABI` / `sessionPublicOps` / `sessionEntryCode`. -/
noncomputable def sessionPagesABI (p : Nat) :
    PagesABI sessionABI p (sessionPublicOps p) sessionEntryCode where
  StateOK := sessionHostStateOK
  stateOK_mono := fun h hs => sessionHostStateOK_mono h hs
  ArgsOK := sessionArgsOK
  argsOK_mono := fun h ha => sessionArgsOK_mono h ha
  RetOK := sessionRetOK
  coarseBody c args := (coarseEntry c args).body
  sameHistories c args := sessionEntry_sameHistories c args
  relOK P c args ha := sessionEntry_relOK P c args ha
  enter_ok P _ _ _ c args s t hs hent := by
    dsimp only [sessionPublicOps] at hent
    split at hent
    · rename_i hat
      cases Option.some.inj hent
      exact ⟨hs, sessionEnter_ok P hs hat⟩
    · cases hent
  leave_ok P _ _ c args ret out s t hs _ hret hlv :=
    sessionLeave_ok P hs hret hlv
  drop_ok P _ _ d s t hs hd :=
    sessionDrop_ok P hs hd

/-- Session-surface `.pagesGet` reply rule: any realized `.pagesGet k` fine run along any
activation of a `ConcurrentRuntime` obeys `ReplyOK pureClosures`. -/
theorem session_pagesGet_replyOK (r : ConcurrentRuntime) {p_start p_end : Nat}
    {owner : Activation r.p} {k : PageRecordKind}
    {arg : PureSite.Arg (.pagesGet k)} {reply : PureSite.Reply (.pagesGet k)} {tk : Nat}
    {pre_op : Cursor Generated.signature}
    (hcur : cursorFor owner (r.log.take p_end) = cursorFor owner (r.log.take p_start) ++ pre_op)
    (hrun : (Twin.fineOp (.pagesGet k) arg).eval (Twin.fineOp (.pagesGet k) arg).entry pre_op =
      .ok (reply, List.nil))
    (own : Option InputId) (rs : ReplyState) :
    ReplyOK pureClosures own rs ⟨.pagesGet k, arg, reply, tk⟩ rs :=
  pagesGet_replyOK_of_replay (sessionPagesABI r.p) r.start
    (sessionHostStateOK_empty (PagesValid PageTags.empty)) r.pinned r.replay hcur hrun own rs

end Leap.Host.SessionPagesABI
