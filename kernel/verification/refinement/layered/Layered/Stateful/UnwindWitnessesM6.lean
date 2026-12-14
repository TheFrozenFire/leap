import Layered.Stateful.DagHost
import LeapRefinement.Host.UnwindWitnesses

/-!
# Production `m6EntryCode (.writeBootstrap ...)` Unwinding & Error Witnesses

Direct end-to-end replay witnesses executing the **actual production**
`m6EntryCode (.writeBootstrap ...)` (`Body.Kernel.snapshot.write_bootstrap`, pinned via
`CodePinned m6Code m6EntryCode`), `m6PublicOps`, and the pinned `stagedDropEntryCode`
(`Body.Kernel.snapshot.Staged.Insts.CoreOpsDropDrop.drop ⟨path, false⟩`), exercising:

1. `witness_prod_writeBootstrap_fileOpen_err`: normal error path through `STAGING_LOCK`
   (`.mutexNew .staging` → `.mutexLock .staging` → `Staged.create` `.processId` → `.fileOpen` Err
   → `page_cache.unlock` `.mutexUnlock .staging` → `leaveABI (.Err err)`).
2. `witness_prod_writeBootstrap_unwind_then_resumed_call`: unwinding path inside
   `Body.Kernel.snapshot.write_bootstrap` after `Staged.create` (`Ok h`) and
   `BufWriter.with_capacity` (`bufNew` → `bw`), unwinding in exact source drop order
   (`dropBuffer` → `beginStagedDrop` → pinned `Staged::drop` `.removeFile` → `endStagedDrop` →
   `unwindMutex .staging` poisoning cell 0 → `leaveUnwoundABI`), followed on the **same lane** by
   a resumed production `m6EntryCode (.writeBootstrap ...)` on a fresh `Input` that acquires the
   **poisoned** `.staging` lock (`Err ⟨⟨0, ()⟩⟩`), recovers the guard via the generated
   `Result.unwrap_or_else PoisonError.into_inner`, unlocks cell 0 cleanly, and returns normally —
   with `DisjointLivePublicM6`, `PublicWellBracketedM6`, `NoReuseAfterUnwindM6`, `OpenPublicM6 = []`,
   and confirmation that reusing the unwound `Input` violates `NoReuseAfterUnwindM6`.
-/

namespace Layered.Stateful.UnwindWitnessesM6

open Aeneas Aeneas.Std Kernel
open Leap.Statement Leap.Host Leap.Host.Occurrence Leap.Host.Generated
open Leap.Host.UnwindWitnesses
open Layered.Stateful

/-! ### Generic `BodyPrefix` / `FinishedFrom` combinators for nested `Body.bind` trees -/

private def csMap {F G : Type} (φ : F → G) : CursorState F → CursorState G
  | .running f => .running (φ f)
  | .waiting f t => .waiting (φ f) t

private theorem bp_mapInl {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β}
    {s₁ s₂ : CursorState b.Frame} {evs : List BindEvent}
    (h : BodyPrefix b s₁ evs s₂) :
    BodyPrefix (b.bind cont) (csMap Sum.inl s₁) evs (csMap Sum.inl s₂) := by
  induction h with
  | stop => exact .stop _
  | reduce hstep _ ih =>
    exact .reduce (by dsimp [Body.bind]; rw [hstep]; rfl) ih
  | enter hread _ ih =>
    exact .enter (by dsimp [Body.bind]; rw [hread]; rfl) ih
  | leave hread _ ih =>
    exact .leave (by dsimp [Body.bind]; rw [hread]; rfl) (by simpa [csMap] using ih)

private theorem bp_mapInr {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α}
    {s₁ s₂ : CursorState (cont v).Frame} {evs : List BindEvent}
    (h : BodyPrefix (cont v) s₁ evs s₂) :
    BodyPrefix (b.bind cont) (csMap (fun f => Sum.inr ⟨v, f⟩) s₁) evs (csMap (fun f => Sum.inr ⟨v, f⟩) s₂) := by
  induction h with
  | stop => exact .stop _
  | reduce hstep _ ih =>
    exact .reduce (by dsimp [Body.bind]; rw [hstep]; rfl) ih
  | enter hread _ ih =>
    exact .enter (by dsimp [Body.bind]; rw [hread]; rfl) ih
  | leave hread _ ih =>
    exact .leave (by dsimp [Body.bind]; rw [hread]; rfl) (by simpa [csMap] using ih)

private theorem ff_mapInr {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α}
    {s : CursorState (cont v).Frame} {evs : List BindEvent} {out : β}
    (h : FinishedFrom (cont v) s evs out) :
    FinishedFrom (b.bind cont) (csMap (fun f => Sum.inr ⟨v, f⟩) s) evs out := by
  obtain ⟨f, hp, hd⟩ := h
  exact ⟨.inr ⟨v, f⟩, bp_mapInr hp, by dsimp [Body.bind]; rw [hd]; rfl⟩

private theorem bp_trans {α : Type} {b : Body Generated.signature α}
    {s₁ s₂ s₃ : CursorState b.Frame} {evs₁ evs₂ : List BindEvent}
    (h₁ : BodyPrefix b s₁ evs₁ s₂) (h₂ : BodyPrefix b s₂ evs₂ s₃) :
    BodyPrefix b s₁ (evs₁ ++ evs₂) s₃ := by
  induction h₁ with
  | stop => simpa using h₂
  | reduce hstep _ ih => exact .reduce hstep (ih h₂)
  | enter hread _ ih => exact .enter hread (ih h₂)
  | leave hread _ ih => exact .leave hread (ih h₂)

private theorem bp_bind_left_done {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {s : CursorState b.Frame} {v : α}
    (hb : FinishedFrom b s ([] : List BindEvent) v) :
    BodyPrefix (b.bind cont) (csMap Sum.inl s) ([] : List BindEvent) (.running (.inr ⟨v, (cont v).entry⟩)) := by
  obtain ⟨f, hp, hd⟩ := hb
  exact bp_trans (bp_mapInl hp) (.reduce (by dsimp [Body.bind]; rw [hd]; rfl) (.stop _))

private theorem bp_bind_lift_ok {α β : Type} {r : Result α} {v : α}
    {cont : α → Body Generated.signature β} (hr : r = .ok v) :
    BodyPrefix ((Body.lift (σ := Generated.signature) r).bind cont)
      (.running (Sum.inl ())) ([] : List BindEvent) (.running (Sum.inr ⟨v, (cont v).entry⟩)) :=
  by subst hr; exact .reduce rfl (.stop _)

private theorem bp_inr_rr {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {f₁ f₂ : (cont v).Frame} {evs : List BindEvent}
    (h : BodyPrefix (cont v) (.running f₁) evs (.running f₂)) :
    BodyPrefix (b.bind cont) (.running (Sum.inr ⟨v, f₁⟩)) evs (.running (Sum.inr ⟨v, f₂⟩)) :=
  bp_mapInr h

private theorem bp_inr_rw {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {f₁ f₂ : (cont v).Frame} {t : Nat} {evs : List BindEvent}
    (h : BodyPrefix (cont v) (.running f₁) evs (.waiting f₂ t)) :
    BodyPrefix (b.bind cont) (.running (Sum.inr ⟨v, f₁⟩)) evs (.waiting (Sum.inr ⟨v, f₂⟩) t) :=
  bp_mapInr h

private theorem bp_inr_wr {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {f₁ f₂ : (cont v).Frame} {t : Nat} {evs : List BindEvent}
    (h : BodyPrefix (cont v) (.waiting f₁ t) evs (.running f₂)) :
    BodyPrefix (b.bind cont) (.waiting (Sum.inr ⟨v, f₁⟩) t) evs (.running (Sum.inr ⟨v, f₂⟩)) :=
  bp_mapInr h

private theorem bp_inr_ww {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {f₁ f₂ : (cont v).Frame} {t₁ t₂ : Nat} {evs : List BindEvent}
    (h : BodyPrefix (cont v) (.waiting f₁ t₁) evs (.waiting f₂ t₂)) :
    BodyPrefix (b.bind cont) (.waiting (Sum.inr ⟨v, f₁⟩) t₁) evs (.waiting (Sum.inr ⟨v, f₂⟩) t₂) :=
  bp_mapInr h

private theorem ff_inr_w {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {f : (cont v).Frame} {t : Nat} {evs : List BindEvent} {out : β}
    (h : FinishedFrom (cont v) (.waiting f t) evs out) :
    FinishedFrom (b.bind cont) (.waiting (Sum.inr ⟨v, f⟩) t) evs out :=
  ff_mapInr h

private theorem ff_inr_r {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {f : (cont v).Frame} {evs : List BindEvent} {out : β}
    (h : FinishedFrom (cont v) (.running f) evs out) :
    FinishedFrom (b.bind cont) (.running (Sum.inr ⟨v, f⟩)) evs out :=
  ff_mapInr h

private theorem bp_bind_lift_rw {α β : Type} {r : Result α} {v : α}
    {cont : α → Body Generated.signature β} {evs : List BindEvent} {f' : (cont v).Frame} {t : Nat}
    (hr : r = .ok v)
    (hrest : BodyPrefix (cont v) (.running (cont v).entry) evs (.waiting f' t)) :
    BodyPrefix ((Body.lift (σ := Generated.signature) r).bind cont)
      (.running (Sum.inl ())) evs (.waiting (Sum.inr ⟨v, f'⟩) t) :=
  bp_trans (bp_bind_lift_ok hr) (bp_inr_rw hrest)

private theorem bp_bind_left_rw {α β : Type} {b : Body Generated.signature α}
    {cont : α → Body Generated.signature β} {v : α} {evs : List BindEvent} {f' : (cont v).Frame} {t : Nat}
    (hb : FinishedFrom b (.running b.entry) ([] : List BindEvent) v)
    (hrest : BodyPrefix (cont v) (.running (cont v).entry) evs (.waiting f' t)) :
    BodyPrefix (b.bind cont)
      (.running (Sum.inl b.entry)) evs (.waiting (Sum.inr ⟨v, f'⟩) t) :=
  bp_trans (bp_bind_left_done hb) (bp_inr_rw hrest)

private theorem read_bind_enter' {k : Generated.Site} {a : Generated.Arg k} {β : Type}
    (cont : Generated.Reply k → Body Generated.signature β) (t : Nat) :
    BodyPrefix ((Body.read (σ := Generated.signature) k a).bind cont)
      (.running (.inl none)) ([.enter t k a] : List BindEvent) (.waiting (.inl none) t) :=
  .enter rfl (.stop _)

private theorem read_bind_leave' {k : Generated.Site} {a : Generated.Arg k} {β : Type}
    (cont : Generated.Reply k → Body Generated.signature β) (v : Generated.Reply k) (t : Nat) :
    BodyPrefix ((Body.read (σ := Generated.signature) k a).bind cont)
      (.waiting (.inl none) t) ([.leave ⟨k, a, v, t⟩] : List BindEvent) (.running (.inr ⟨v, (cont v).entry⟩)) :=
  .leave rfl (.reduce rfl (.stop _))

/-! ### Stepping the real generated `Body.Kernel.snapshot.Staged.create` -/

/-- Exact stepping of the real generated `Body.Kernel.snapshot.Staged.create` through `processId`
and `fileOpen` (for both `Ok` and `Err` outcomes), given `alloc.fmt.format () = .ok suffix` and
`alloc.string.String.as_bytes suffix = .ok suffixBytes`. -/
theorem stagedCreate_steps (dest : std.path.Path) (pid : Std.U32)
    (suffix : String) (suffixBytes : Slice Std.U8)
    (hfmt : alloc.fmt.format () = .ok suffix)
    (hbytes : alloc.string.String.as_bytes suffix = .ok suffixBytes)
    (fileRep : core.result.Result std.fs.File core.io.error.Error)
    (tPid tOpen : Nat) :
    let stagedPath : std.path.PathBuf := { bytes := dest.bytes ++ suffixBytes.val }
    let b := Body.Kernel.snapshot.Staged.create dest
    ∃ (gPid gOpen : b.Frame) (fMid : CursorState b.Frame),
      BodyPrefix b (.running b.entry) ([.enter tPid .processId ()] : List BindEvent) (.waiting gPid tPid) ∧
      BodyPrefix b (.waiting gPid tPid) ([.leave ⟨.processId, (), pid, tPid⟩] : List BindEvent) fMid ∧
      BodyPrefix b fMid ([.enter tOpen .fileOpen (stagedPath, createNewOpts)] : List BindEvent) (.waiting gOpen tOpen) ∧
      FinishedFrom b (.waiting gOpen tOpen) ([.leave ⟨.fileOpen, (stagedPath, createNewOpts), fileRep, tOpen⟩] : List BindEvent)
        (match fileRep with
         | .Ok val => .Ok ({ path := stagedPath, settled := false }, val)
         | .Err e => .Err e) := by
  intro stagedPath b
  let os0 : std.ffi.os_str.OsStr := { bytes := dest.bytes }
  let os1 : std.ffi.os_str.OsString := { bytes := dest.bytes }
  let os2 : std.ffi.os_str.OsString := { bytes := dest.bytes ++ suffixBytes.val }
  have hasOs : dest.as_os_str = .ok os0 := rfl
  have htoOs : os0.to_os_string = .ok os1 := rfl
  have hpush : std.ffi.os_str.OsString.push Kernel.alloc.string.String.Insts.CoreConvertAsRefOsStr
      os1 suffix = .ok os2 := by
    simp [os1, os2, std.ffi.os_str.OsString.push, alloc.string.String.Insts.CoreConvertAsRefOsStr.as_ref, hbytes, bind_ok]
  have hfrom : std.path.PathBuf.Insts.CoreConvertFromOsString.from os2 = .ok stagedPath := rfl
  let oo0 : std.fs.OpenOptions :=
    { readFlag := false, writeFlag := false, appendFlag := false, truncateFlag := false, createFlag := false, createNewFlag := false }
  let oo1 : std.fs.OpenOptions := { oo0 with writeFlag := true }
  have hopts : std.fs.OpenOptions.new = .ok oo0 := rfl
  have hwrite : oo0.write true = .ok (oo1, fun o => o) := rfl
  have hcn : oo1.create_new true = .ok (createNewOpts, fun o => o) := rfl
  have s1 : BodyPrefix b (.running b.entry) ([.enter tPid .processId ()] : List BindEvent)
      (.waiting (Sum.inr ⟨os0, Sum.inr ⟨os1, Sum.inl none⟩⟩) tPid) := by
    dsimp only [b, Body.Kernel.snapshot.Staged.create]
    refine bp_bind_lift_rw hasOs ?_
    refine bp_bind_lift_rw htoOs ?_
    exact read_bind_enter' _ tPid
  have s2 : BodyPrefix b
      (.waiting (Sum.inr ⟨os0, Sum.inr ⟨os1, Sum.inl none⟩⟩) tPid)
      ([.leave ⟨.processId, (), pid, tPid⟩] : List BindEvent)
      (.running (Sum.inr ⟨os0, Sum.inr ⟨os1, Sum.inr ⟨pid, Sum.inl ()⟩⟩⟩)) := by
    dsimp only [b, Body.Kernel.snapshot.Staged.create]
    apply bp_inr_wr; apply bp_inr_wr
    exact read_bind_leave' (k := .processId) _ pid tPid
  let gOpen : b.Frame :=
    Sum.inr ⟨os0, Sum.inr ⟨os1, Sum.inr ⟨pid,
      Sum.inr ⟨(), Sum.inr ⟨(), Sum.inr ⟨suffix, Sum.inr ⟨suffix,
        Sum.inr ⟨os2, Sum.inr ⟨stagedPath,
          Sum.inr ⟨oo0, Sum.inr ⟨(oo1, fun o => o), Sum.inr ⟨(createNewOpts, fun o => o), Sum.inl none⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have s3 : BodyPrefix b
      (.running (Sum.inr ⟨os0, Sum.inr ⟨os1, Sum.inr ⟨pid, Sum.inl ()⟩⟩⟩))
      ([.enter tOpen .fileOpen (stagedPath, createNewOpts)] : List BindEvent) (.waiting gOpen tOpen) := by
    dsimp only [b, Body.Kernel.snapshot.Staged.create, gOpen]
    apply bp_inr_rw; apply bp_inr_rw; apply bp_inr_rw
    refine bp_bind_lift_rw rfl ?_
    refine bp_bind_lift_rw rfl ?_
    refine bp_bind_lift_rw hfmt ?_
    refine bp_bind_lift_rw rfl ?_
    refine bp_bind_lift_rw hpush ?_
    refine bp_bind_lift_rw hfrom ?_
    refine bp_bind_lift_rw hopts ?_
    refine bp_bind_lift_rw hwrite ?_
    refine bp_bind_lift_rw hcn ?_
    exact read_bind_enter' _ tOpen
  have s4 : FinishedFrom b (.waiting gOpen tOpen)
      ([.leave ⟨.fileOpen, (stagedPath, createNewOpts), fileRep, tOpen⟩] : List BindEvent)
      (match fileRep with
       | .Ok val => .Ok (({ path := stagedPath, settled := false } : snapshot.Staged), val)
       | .Err e => .Err e) := by
    dsimp only [b, Body.Kernel.snapshot.Staged.create, gOpen]
    apply ff_inr_w; apply ff_inr_w; apply ff_inr_w; apply ff_inr_w
    apply ff_inr_w; apply ff_inr_w; apply ff_inr_w; apply ff_inr_w
    apply ff_inr_w; apply ff_inr_w; apply ff_inr_w; apply ff_inr_w
    refine ⟨Sum.inr ⟨fileRep, ()⟩, read_bind_leave' (k := .fileOpen) _ fileRep tOpen, ?_⟩
    cases fileRep <;> rfl
  exact ⟨_, gOpen, _, s1, s2, s3, s4⟩

/-! ### Stepping the real generated `Body.Kernel.snapshot.write_bootstrap` -/

private abbrev m0 : std.sync.poison.mutex.Mutex Unit := ⟨0, ()⟩
private abbrev g0 : std.sync.poison.mutex.MutexGuard Unit := ⟨0, ()⟩

/-- Generic skeleton lemma for `write_bootstrap` parameterized by abstract `bReg` and `bWS` so
Lean never unfolds `encode_bootstrap_registry` or `write_staged` during `isDefEq`. -/
private theorem writeBootstrap_prefix_to_ws
    {b : Body Generated.signature (core.result.Result Unit core.io.error.Error)}
    {rQ : Result (core.result.Result Unit core.io.error.Error)}
    {bReg : Body Generated.signature (core.result.Result (alloc.vec.Vec Std.U8) (error_ast.Error error.Diagnostic))}
    {bWS : alloc.vec.Vec Std.U8 → Body Generated.signature (core.result.Result snapshot.Staged core.io.error.Error)}
    {dest : std.path.Path}
    {reg : alloc.vec.Vec Std.U8}
    {lockRep : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
                 (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit))}
    (hb : b =
      (Body.lift rQ).bind fun a =>
        core.result.Result.casesOn a
          (fun _ => bReg.bind fun a =>
            core.result.Result.casesOn a
              (fun a =>
                Body.Kernel.snapshot.STAGING_LOCK.bind fun a_1 =>
                  (Body.read (σ := Generated.signature) (.mutexLock .staging) a_1).bind fun a_2 =>
                    (Body.lift (core.result.Result.unwrap_or_else
                      (Kernel.std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT
                        (std.sync.poison.mutex.MutexGuard Unit)) a_2 ())).bind fun a_3 =>
                      (bWS a).bind fun a =>
                        core.result.Result.casesOn a
                          (fun a => (Body.Kernel.snapshot.Staged.rename a dest).bind fun a =>
                            (Body.read (σ := Generated.signature) (.mutexUnlock .staging) a_3).bind fun _ => Body.lift (.ok a))
                          (fun a => (Body.read (σ := Generated.signature) (.mutexUnlock .staging) a_3).bind fun _ =>
                            Body.lift (.ok (.Err a))))
              (fun a => Body.lift do
                let s ← alloc.string.ToString.Blanket.to_string Kernel.error_ast.ErrorDiagnostic.Insts.CoreFmtDisplay a
                let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
                let e ← snapshot.thaw.refused s1
                Result.ok (.Err e)))
          (fun a => Body.lift (.ok (.Err a))))
    (hrep_g : lockRep = .Ok g0 ∨ lockRep = .Err ⟨g0⟩)
    (hq : rQ = .ok (.Ok ()))
    (hreg : FinishedFrom bReg (.running bReg.entry) ([] : List BindEvent) (.Ok reg))
    (tNew tLock : Nat) :
    let wsCont : core.result.Result snapshot.Staged core.io.error.Error →
        Body Generated.signature (core.result.Result Unit core.io.error.Error) := fun a =>
      core.result.Result.casesOn a
        (fun a => (Body.Kernel.snapshot.Staged.rename a dest).bind fun a =>
          (Body.read (σ := Generated.signature) (.mutexUnlock .staging) g0).bind fun _ => Body.lift (.ok a))
        (fun a => (Body.read (σ := Generated.signature) (.mutexUnlock .staging) g0).bind fun _ => Body.lift (.ok (.Err a)))
    ∃ (gNew gLock : b.Frame) (fAfterNew : CursorState b.Frame)
      (liftF : ((bWS reg).bind wsCont).Frame → b.Frame),
      BodyPrefix b (.running b.entry) ([.enter tNew (.mutexNew .staging) ()] : List BindEvent) (.waiting gNew tNew) ∧
      BodyPrefix b (.waiting gNew tNew) ([.leave ⟨.mutexNew .staging, (), m0, tNew⟩] : List BindEvent) fAfterNew ∧
      BodyPrefix b fAfterNew ([.enter tLock (.mutexLock .staging) m0] : List BindEvent) (.waiting gLock tLock) ∧
      BodyPrefix b (.waiting gLock tLock) ([.leave ⟨.mutexLock .staging, m0, lockRep, tLock⟩] : List BindEvent)
        (.running (liftF ((bWS reg).bind wsCont).entry)) ∧
      (∀ s₁ s₂ evs, BodyPrefix ((bWS reg).bind wsCont) s₁ evs s₂ → BodyPrefix b (csMap liftF s₁) evs (csMap liftF s₂)) ∧
      (∀ s evs out, FinishedFrom ((bWS reg).bind wsCont) s evs out → FinishedFrom b (csMap liftF s) evs out) := by
  subst hb
  intro wsCont
  let b : Body Generated.signature (core.result.Result Unit core.io.error.Error) :=
    (Body.lift rQ).bind fun a =>
      core.result.Result.casesOn a
        (fun _ => bReg.bind fun a =>
          core.result.Result.casesOn a
            (fun a =>
              Body.Kernel.snapshot.STAGING_LOCK.bind fun a_1 =>
                (Body.read (σ := Generated.signature) (.mutexLock .staging) a_1).bind fun a_2 =>
                  (Body.lift (core.result.Result.unwrap_or_else
                    (Kernel.std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT
                      (std.sync.poison.mutex.MutexGuard Unit)) a_2 ())).bind fun a_3 =>
                    (bWS a).bind fun a =>
                      core.result.Result.casesOn a
                        (fun a => (Body.Kernel.snapshot.Staged.rename a dest).bind fun a =>
                          (Body.read (σ := Generated.signature) (.mutexUnlock .staging) a_3).bind fun _ => Body.lift (.ok a))
                        (fun a => (Body.read (σ := Generated.signature) (.mutexUnlock .staging) a_3).bind fun _ =>
                          Body.lift (.ok (.Err a))))
            (fun a => Body.lift do
              let s ← alloc.string.ToString.Blanket.to_string Kernel.error_ast.ErrorDiagnostic.Insts.CoreFmtDisplay a
              let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
              let e ← snapshot.thaw.refused s1
              Result.ok (.Err e)))
        (fun a => Body.lift (.ok (.Err a)))
  let liftF : ((bWS reg).bind wsCont).Frame → b.Frame :=
    fun f => Sum.inr ⟨core.result.Result.Ok (), Sum.inr ⟨core.result.Result.Ok reg, Sum.inr ⟨m0, Sum.inr ⟨lockRep, Sum.inr ⟨g0, f⟩⟩⟩⟩⟩
  have hunwrap : core.result.Result.unwrap_or_else
      (Kernel.std.sync.poison.PoisonError.into_inner.Insts.CoreOpsFunctionFnOnceTuplePoisonErrorT
        (std.sync.poison.mutex.MutexGuard Unit)) lockRep () = .ok g0 := by
    rcases hrep_g with rfl | rfl <;> rfl
  have sNewE : BodyPrefix b (.running b.entry) ([.enter tNew (.mutexNew .staging) ()] : List BindEvent)
      (.waiting (Sum.inr ⟨core.result.Result.Ok (), Sum.inr ⟨core.result.Result.Ok reg, Sum.inl none⟩⟩) tNew) := by
    dsimp only [b, Body.Kernel.snapshot.STAGING_LOCK]
    refine bp_bind_lift_rw hq ?_
    refine bp_bind_left_rw hreg ?_
    exact read_bind_enter' _ tNew
  have sNewL : BodyPrefix b
      (.waiting (Sum.inr ⟨core.result.Result.Ok (), Sum.inr ⟨core.result.Result.Ok reg, Sum.inl none⟩⟩) tNew)
      ([.leave ⟨.mutexNew .staging, (), m0, tNew⟩] : List BindEvent)
      (.running (Sum.inr ⟨core.result.Result.Ok (), Sum.inr ⟨core.result.Result.Ok reg, Sum.inr ⟨m0, Sum.inl none⟩⟩⟩)) := by
    dsimp only [b, Body.Kernel.snapshot.STAGING_LOCK]
    apply bp_inr_wr; apply bp_inr_wr
    exact read_bind_leave' (k := .mutexNew .staging) _ m0 tNew
  have sLockE : BodyPrefix b
      (.running (Sum.inr ⟨core.result.Result.Ok (), Sum.inr ⟨core.result.Result.Ok reg, Sum.inr ⟨m0, Sum.inl none⟩⟩⟩))
      ([.enter tLock (.mutexLock .staging) m0] : List BindEvent)
      (.waiting (Sum.inr ⟨core.result.Result.Ok (), Sum.inr ⟨core.result.Result.Ok reg, Sum.inr ⟨m0, Sum.inl none⟩⟩⟩) tLock) := by
    dsimp only [b]
    apply bp_inr_rw; apply bp_inr_rw; apply bp_inr_rw
    exact read_bind_enter' _ tLock
  have sLockL : BodyPrefix b
      (.waiting (Sum.inr ⟨core.result.Result.Ok (), Sum.inr ⟨core.result.Result.Ok reg, Sum.inr ⟨m0, Sum.inl none⟩⟩⟩) tLock)
      ([.leave ⟨.mutexLock .staging, m0, lockRep, tLock⟩] : List BindEvent)
      (.running (liftF ((bWS reg).bind wsCont).entry)) := by
    dsimp only [b, liftF, csMap]
    apply bp_inr_wr; apply bp_inr_wr; apply bp_inr_wr
    refine bp_trans (read_bind_leave' (k := .mutexLock .staging) _ lockRep tLock) ?_
    apply bp_inr_rr
    exact bp_bind_lift_ok hunwrap
  have hLift : ∀ s₁ s₂ evs, BodyPrefix ((bWS reg).bind wsCont) s₁ evs s₂ → BodyPrefix b (csMap liftF s₁) evs (csMap liftF s₂) := by
    intro s₁ s₂ evs h
    cases s₁ <;> cases s₂ <;> dsimp only [b, liftF, csMap]
    · apply bp_inr_rr; apply bp_inr_rr; apply bp_inr_rr; apply bp_inr_rr; apply bp_inr_rr; exact h
    · apply bp_inr_rw; apply bp_inr_rw; apply bp_inr_rw; apply bp_inr_rw; apply bp_inr_rw; exact h
    · apply bp_inr_wr; apply bp_inr_wr; apply bp_inr_wr; apply bp_inr_wr; apply bp_inr_wr; exact h
    · apply bp_inr_ww; apply bp_inr_ww; apply bp_inr_ww; apply bp_inr_ww; apply bp_inr_ww; exact h
  have hFin : ∀ s evs out, FinishedFrom ((bWS reg).bind wsCont) s evs out → FinishedFrom b (csMap liftF s) evs out := by
    intro s evs out h
    cases s <;> dsimp only [b, liftF, csMap]
    · apply ff_inr_r; apply ff_inr_r; apply ff_inr_r; apply ff_inr_r; apply ff_inr_r; exact h
    · apply ff_inr_w; apply ff_inr_w; apply ff_inr_w; apply ff_inr_w; apply ff_inr_w; exact h
  exact ⟨_, _, _, liftF, sNewE, sNewL, sLockE, sLockL, hLift, hFin⟩

/-- Exact stepping of the real production `m6EntryCode (.writeBootstrap ...)`
(`Body.Kernel.snapshot.write_bootstrap`) on the lock-acquired `fileOpen` error path, working for
**either** an unpoisoned lock reply (`Ok g0`) **or** a poisoned lock reply (`Err ⟨g0⟩`, recovered
by the generated `Result.unwrap_or_else PoisonError.into_inner`). -/
theorem writeBootstrap_body_fileOpen_err
    (inp : parse.Input) (dest : std.path.Path)
    (secs : Slice (Std.U32 × Array Std.U8 32#usize)) (tc : Array Std.U8 32#usize)
    (reg : alloc.vec.Vec Std.U8) (pid : Std.U32)
    (suffix : String) (suffixBytes : Slice Std.U8) (err : core.io.error.Error)
    (lockRep : core.result.Result (std.sync.poison.mutex.MutexGuard Unit)
                 (std.sync.poison.PoisonError (std.sync.poison.mutex.MutexGuard Unit)))
    (hrep_g : lockRep = .Ok g0 ∨ lockRep = .Err ⟨g0⟩)
    (hq : inp.ensure_quiescent = .ok (.Ok ()))
    (hreg : FinishedFrom (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp secs tc)
              (.running (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp secs tc).entry)
              ([] : List BindEvent) (.Ok reg))
    (hfmt : alloc.fmt.format () = .ok suffix)
    (hbytes : alloc.string.String.as_bytes suffix = .ok suffixBytes)
    (tNew tLock tPid tOpen tUnl : Nat) :
    let stagedPath : std.path.PathBuf := { bytes := dest.bytes ++ suffixBytes.val }
    let b := Body.Kernel.snapshot.write_bootstrap inp dest secs tc
    ∃ (gNew gLock gPid gOpen gUnl : b.Frame)
      (fAfterNew fAfterLock fAfterPid fAfterOpen : CursorState b.Frame),
      BodyPrefix b (.running b.entry) ([.enter tNew (.mutexNew .staging) ()] : List BindEvent) (.waiting gNew tNew) ∧
      BodyPrefix b (.waiting gNew tNew) ([.leave ⟨.mutexNew .staging, (), m0, tNew⟩] : List BindEvent) fAfterNew ∧
      BodyPrefix b fAfterNew ([.enter tLock (.mutexLock .staging) m0] : List BindEvent) (.waiting gLock tLock) ∧
      BodyPrefix b (.waiting gLock tLock) ([.leave ⟨.mutexLock .staging, m0, lockRep, tLock⟩] : List BindEvent) fAfterLock ∧
      BodyPrefix b fAfterLock ([.enter tPid .processId ()] : List BindEvent) (.waiting gPid tPid) ∧
      BodyPrefix b (.waiting gPid tPid) ([.leave ⟨.processId, (), pid, tPid⟩] : List BindEvent) fAfterPid ∧
      BodyPrefix b fAfterPid ([.enter tOpen .fileOpen (stagedPath, createNewOpts)] : List BindEvent) (.waiting gOpen tOpen) ∧
      BodyPrefix b (.waiting gOpen tOpen) ([.leave ⟨.fileOpen, (stagedPath, createNewOpts), .Err err, tOpen⟩] : List BindEvent) fAfterOpen ∧
      BodyPrefix b fAfterOpen ([.enter tUnl (.mutexUnlock .staging) g0] : List BindEvent) (.waiting gUnl tUnl) ∧
      FinishedFrom b (.waiting gUnl tUnl) ([.leave ⟨.mutexUnlock .staging, g0, (), tUnl⟩] : List BindEvent) (.Err err) := by
  intro stagedPath b
  obtain ⟨gNew, gLock, fAfterNew, liftF, sNewE, sNewL, sLockE, sLockL, hLift, hFin⟩ :=
    writeBootstrap_prefix_to_ws (b := b)
      (bReg := Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp secs tc)
      (bWS := fun r => Body.Kernel.snapshot.write_staged dest inp r.deref snapshot.BOOTSTRAP_SOURCE)
      (dest := dest) rfl hrep_g hq hreg tNew tLock
  obtain ⟨gPidC, gOpenC, fMidC, hc1, hc2, hc3, hc4⟩ :=
    stagedCreate_steps dest pid suffix suffixBytes hfmt hbytes (.Err err) tPid tOpen
  have hWSErr : ∀ (bW : Body Generated.signature (core.result.Result snapshot.Staged core.io.error.Error))
      (okBranch : snapshot.Staged × std.fs.File →
        Body Generated.signature (core.result.Result snapshot.Staged core.io.error.Error))
      (hbW : bW = (Body.Kernel.snapshot.Staged.create dest).bind fun a =>
        core.result.Result.casesOn a okBranch (fun e => Body.lift (.ok (.Err e)))),
      ∃ (gPidW gOpenW : bW.Frame) (fMidW : CursorState bW.Frame),
        BodyPrefix bW (.running bW.entry) ([.enter tPid .processId ()] : List BindEvent) (.waiting gPidW tPid) ∧
        BodyPrefix bW (.waiting gPidW tPid) ([.leave ⟨.processId, (), pid, tPid⟩] : List BindEvent) fMidW ∧
        BodyPrefix bW fMidW ([.enter tOpen .fileOpen (stagedPath, createNewOpts)] : List BindEvent) (.waiting gOpenW tOpen) ∧
        FinishedFrom bW (.waiting gOpenW tOpen) ([.leave ⟨.fileOpen, (stagedPath, createNewOpts), .Err err, tOpen⟩] : List BindEvent) (.Err err) := by
    intro bW okBranch hbW
    subst hbW
    refine ⟨_, _, _, bp_mapInl hc1, bp_mapInl hc2, bp_mapInl hc3, ?_⟩
    obtain ⟨fc, hpc, hdc⟩ := hc4
    exact ⟨Sum.inr ⟨core.result.Result.Err err, ()⟩,
      bp_trans (bp_mapInl hpc) (.reduce (by dsimp [Body.bind]; rw [hdc]; rfl) (.stop _)), rfl⟩
  obtain ⟨gPidW, gOpenW, fMidW, hw1, hw2, hw3, hw4⟩ :=
    hWSErr (Body.Kernel.snapshot.write_staged dest inp reg.deref snapshot.BOOTSTRAP_SOURCE) _ rfl
  let wsCont : core.result.Result snapshot.Staged core.io.error.Error →
      Body Generated.signature (core.result.Result Unit core.io.error.Error) := fun a =>
    core.result.Result.casesOn a
      (fun a => (Body.Kernel.snapshot.Staged.rename a dest).bind fun a =>
        (Body.read (σ := Generated.signature) (.mutexUnlock .staging) g0).bind fun _ => Body.lift (.ok a))
      (fun a => (Body.read (σ := Generated.signature) (.mutexUnlock .staging) g0).bind fun _ => Body.lift (.ok (.Err a)))
  have hOpenL : BodyPrefix ((Body.Kernel.snapshot.write_staged dest inp reg.deref snapshot.BOOTSTRAP_SOURCE).bind wsCont)
      (.waiting (Sum.inl gOpenW) tOpen)
      ([.leave ⟨.fileOpen, (stagedPath, createNewOpts), .Err err, tOpen⟩] : List BindEvent)
      (.running (Sum.inr ⟨core.result.Result.Err err, Sum.inl none⟩)) := by
    obtain ⟨fw, hpw, hdw⟩ := hw4
    exact bp_trans (bp_mapInl hpw) (.reduce (by dsimp [Body.bind]; rw [hdw]; rfl) (.stop _))
  have hUnlE : BodyPrefix ((Body.Kernel.snapshot.write_staged dest inp reg.deref snapshot.BOOTSTRAP_SOURCE).bind wsCont)
      (.running (Sum.inr ⟨core.result.Result.Err err, Sum.inl none⟩))
      ([.enter tUnl (.mutexUnlock .staging) g0] : List BindEvent)
      (.waiting (Sum.inr ⟨core.result.Result.Err err, Sum.inl none⟩) tUnl) :=
    bp_inr_rw (read_bind_enter' _ tUnl)
  have hUnlL : FinishedFrom ((Body.Kernel.snapshot.write_staged dest inp reg.deref snapshot.BOOTSTRAP_SOURCE).bind wsCont)
      (.waiting (Sum.inr ⟨core.result.Result.Err err, Sum.inl none⟩) tUnl)
      ([.leave ⟨.mutexUnlock .staging, g0, (), tUnl⟩] : List BindEvent) (.Err err) :=
    ff_inr_w ⟨Sum.inr ⟨(), ()⟩, read_bind_leave' (k := .mutexUnlock .staging) _ () tUnl, rfl⟩
  exact ⟨gNew, gLock, _, _, _, fAfterNew, _, _, _,
    sNewE, sNewL, sLockE, sLockL,
    hLift _ _ _ (bp_mapInl hw1), hLift _ _ _ (bp_mapInl hw2),
    hLift _ _ _ (bp_mapInl hw3), hLift _ _ _ hOpenL,
    hLift _ _ _ hUnlE, hFin _ _ _ hUnlL⟩

/-- Exact stepping of the real production `m6EntryCode (.writeBootstrap ...)`
(`Body.Kernel.snapshot.write_bootstrap`) through `STAGING_LOCK`, `Mutex.lock`, `Staged.create`
(`Ok file`), and `BufWriter.with_capacity` (`bufNew` → `bw`), reaching the live frame inside
`write_staged` where `drops = [.bufWriter bw.buffer file.handle, .staged stagedPath, .guard .staging 0]`. -/
theorem writeBootstrap_body_to_bufNew
    (inp : parse.Input) (dest : std.path.Path)
    (secs : Slice (Std.U32 × Array Std.U8 32#usize)) (tc : Array Std.U8 32#usize)
    (reg : alloc.vec.Vec Std.U8) (pid : Std.U32)
    (suffix : String) (suffixBytes : Slice Std.U8)
    (file : std.fs.File) (bw : alloc.io.buffered.bufwriter.BufWriter std.fs.File)
    (hq : inp.ensure_quiescent = .ok (.Ok ()))
    (hreg : FinishedFrom (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp secs tc)
              (.running (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp secs tc).entry)
              ([] : List BindEvent) (.Ok reg))
    (hfmt : alloc.fmt.format () = .ok suffix)
    (hbytes : alloc.string.String.as_bytes suffix = .ok suffixBytes)
    (tNew tLock tPid tOpen tBuf : Nat) :
    let stagedPath : std.path.PathBuf := { bytes := dest.bytes ++ suffixBytes.val }
    let cap : Std.Usize := 1#usize.wrapping_shl_IScalar 22#i32
    let b := Body.Kernel.snapshot.write_bootstrap inp dest secs tc
    ∃ (gNew gLock gPid gOpen gBuf : b.Frame)
      (fAfterNew fAfterLock fAfterPid fAfterOpen fAfterBuf : CursorState b.Frame),
      BodyPrefix b (.running b.entry) ([.enter tNew (.mutexNew .staging) ()] : List BindEvent) (.waiting gNew tNew) ∧
      BodyPrefix b (.waiting gNew tNew) ([.leave ⟨.mutexNew .staging, (), m0, tNew⟩] : List BindEvent) fAfterNew ∧
      BodyPrefix b fAfterNew ([.enter tLock (.mutexLock .staging) m0] : List BindEvent) (.waiting gLock tLock) ∧
      BodyPrefix b (.waiting gLock tLock) ([.leave ⟨.mutexLock .staging, m0, .Ok g0, tLock⟩] : List BindEvent) fAfterLock ∧
      BodyPrefix b fAfterLock ([.enter tPid .processId ()] : List BindEvent) (.waiting gPid tPid) ∧
      BodyPrefix b (.waiting gPid tPid) ([.leave ⟨.processId, (), pid, tPid⟩] : List BindEvent) fAfterPid ∧
      BodyPrefix b fAfterPid ([.enter tOpen .fileOpen (stagedPath, createNewOpts)] : List BindEvent) (.waiting gOpen tOpen) ∧
      BodyPrefix b (.waiting gOpen tOpen) ([.leave ⟨.fileOpen, (stagedPath, createNewOpts), .Ok file, tOpen⟩] : List BindEvent) fAfterOpen ∧
      BodyPrefix b fAfterOpen ([.enter tBuf .bufNew (cap, file)] : List BindEvent) (.waiting gBuf tBuf) ∧
      BodyPrefix b (.waiting gBuf tBuf) ([.leave ⟨.bufNew, (cap, file), bw, tBuf⟩] : List BindEvent) fAfterBuf := by
  intro stagedPath cap b
  obtain ⟨gNew, gLock, fAfterNew, liftF, sNewE, sNewL, sLockE, sLockL, hLift, _⟩ :=
    writeBootstrap_prefix_to_ws (b := b)
      (bReg := Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry inp secs tc)
      (bWS := fun r => Body.Kernel.snapshot.write_staged dest inp r.deref snapshot.BOOTSTRAP_SOURCE)
      (dest := dest) rfl (.inl rfl) hq hreg tNew tLock
  obtain ⟨gPidC, gOpenC, fMidC, hc1, hc2, hc3, hc4⟩ :=
    stagedCreate_steps dest pid suffix suffixBytes hfmt hbytes (.Ok file) tPid tOpen
  let staged : snapshot.Staged := { path := stagedPath, settled := false }
  have hCapBuf : ∀ (bW : Body Generated.signature (core.result.Result snapshot.Staged core.io.error.Error))
      (tail : (snapshot.Staged × std.fs.File) → alloc.io.buffered.bufwriter.BufWriter std.fs.File →
        Body Generated.signature (core.result.Result snapshot.Staged core.io.error.Error))
      (hbW : bW = (Body.Kernel.snapshot.Staged.create dest).bind fun a =>
        core.result.Result.casesOn a
          (fun p => (Body.lift (Aeneas.Std.lift (1#usize.wrapping_shl_IScalar 22#i32))).bind fun a_1 =>
            (Body.read (σ := Generated.signature) .bufNew (a_1, p.2)).bind (tail p))
          (fun e => Body.lift (.ok (.Err e)))),
      ∃ (gPidW gOpenW gBufW : bW.Frame) (fMidW fAfterOpenW fAfterBufW : CursorState bW.Frame),
        BodyPrefix bW (.running bW.entry) ([.enter tPid .processId ()] : List BindEvent) (.waiting gPidW tPid) ∧
        BodyPrefix bW (.waiting gPidW tPid) ([.leave ⟨.processId, (), pid, tPid⟩] : List BindEvent) fMidW ∧
        BodyPrefix bW fMidW ([.enter tOpen .fileOpen (stagedPath, createNewOpts)] : List BindEvent) (.waiting gOpenW tOpen) ∧
        BodyPrefix bW (.waiting gOpenW tOpen) ([.leave ⟨.fileOpen, (stagedPath, createNewOpts), .Ok file, tOpen⟩] : List BindEvent) fAfterOpenW ∧
        BodyPrefix bW fAfterOpenW ([.enter tBuf .bufNew (cap, file)] : List BindEvent) (.waiting gBufW tBuf) ∧
        BodyPrefix bW (.waiting gBufW tBuf) ([.leave ⟨.bufNew, (cap, file), bw, tBuf⟩] : List BindEvent) fAfterBufW := by
    intro bW tail hbW
    subst hbW
    refine ⟨Sum.inl gPidC, Sum.inl gOpenC,
      Sum.inr ⟨core.result.Result.Ok (staged, file), Sum.inr ⟨cap, Sum.inl none⟩⟩,
      csMap Sum.inl fMidC,
      .running (Sum.inr ⟨core.result.Result.Ok (staged, file), Sum.inl ()⟩),
      .running (Sum.inr ⟨core.result.Result.Ok (staged, file), Sum.inr ⟨cap, Sum.inr ⟨bw, (tail (staged, file) bw).entry⟩⟩⟩),
      bp_mapInl hc1, bp_mapInl hc2, bp_mapInl hc3, ?_, ?_, ?_⟩
    · obtain ⟨fc, hpc, hdc⟩ := hc4
      exact bp_trans (bp_mapInl hpc) (.reduce (by dsimp [Body.bind]; rw [hdc]; rfl) (.stop _))
    · apply bp_inr_rw
      refine bp_bind_lift_rw (v := cap) rfl ?_
      exact read_bind_enter' _ tBuf
    · apply bp_inr_wr; apply bp_inr_wr
      exact read_bind_leave' (k := .bufNew) _ bw tBuf
  obtain ⟨gPidW, gOpenW, gBufW, fMidW, fAfterOpenW, fAfterBufW, hw1, hw2, hw3, hw4, hw5, hw6⟩ :=
    hCapBuf (Body.Kernel.snapshot.write_staged dest inp reg.deref snapshot.BOOTSTRAP_SOURCE) _ rfl
  exact ⟨gNew, gLock, _, _, _, fAfterNew, _, _, _, _,
    sNewE, sNewL, sLockE, sLockL,
    hLift _ _ _ (bp_mapInl hw1), hLift _ _ _ (bp_mapInl hw2),
    hLift _ _ _ (bp_mapInl hw3), hLift _ _ _ (bp_mapInl hw4),
    hLift _ _ _ (bp_mapInl hw5), hLift _ _ _ (bp_mapInl hw6)⟩

/-! ### Helper replay combinators on `m6PublicOps 0` -/

private def m6LaneStack {code : CodeTable m6ABI} (stk : List (Saved code 0)) :
    ResourceId 0 .lane → List (Saved code 0) :=
  fun l => if l = wLane then stk else ([] : List _)

private theorem m6LaneStack_self {code : CodeTable m6ABI} (stk : List (Saved code 0)) :
    m6LaneStack stk wLane = stk := by simp [m6LaneStack]

private theorem m6LaneStack_other {code : CodeTable m6ABI} (s₁ s₂ : List (Saved code 0))
    (l : ResourceId 0 .lane) (hne : l ≠ wLane) : m6LaneStack s₁ l = m6LaneStack s₂ l := by
  simp [m6LaneStack, hne]

noncomputable def m6Code : CodeTable m6ABI := fun
  | .abi c args => m6EntryCode c args
  | .site k a => siteEntryCode k a
  | .thread s => threadEntryCode s
  | .stagedDrop path => stagedDropEntryCode path

private theorem m6Code_pinned : CodePinned m6Code m6EntryCode :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

private def m6Atom (log : List (Label m6ABI 0)) (preds : Nat → List Nat := fun _ => ([] : List _)) :
    AtomicExecution 0 where
  event i := (log[i]?).map fun l => ⟨l.activation.lane, preds i, l.action⟩
  initial _ := none
  source _ := .initial
  modificationBefore _ _ _ := False

private theorem m6ReplayPrimSite
    {atom : AtomicExecution 0} {owner : Activation 0} {ancestor : Option (Activation 0)}
    {e : Entry m6ABI} {f : CursorState (m6Code e).body.Frame} {g : (m6Code e).body.Frame}
    {f' : CursorState (m6Code e).body.Frame} {drops drops' : List DropItem}
    {rest : List (Saved m6Code 0)} {k : Generated.Site} {a : Generated.Arg k} {v : Generated.Reply k}
    {pub : HostStateM6} {cells cells' : CellState 0} {hist : List (Label m6ABI 0)} {tk : Nat}
    {preds : List Nat}
    (hprim : siteEntryCode (A := m6ABI) k a = ⟨Unit, Body.lift (Result.ok ()), fun _ => ()⟩)
    (hleaf : e.resourceLeaf = false)
    (hnotInit : isOnceLockGetOrInit k = false)
    (hnotCatch : isCatchErr ⟨k, a, v, tk⟩ = false)
    (hri : returnInputs ⟨k, a, v, tk⟩ = ([] : List _))
    (hnd : (⟨owner, .returnSite ⟨k, a, v, tk⟩⟩ : Label m6ABI 0).drawEvent = none)
    (howner : owner.lane = wLane)
    (hreg : cells.heap.read ⟨.lane, wLane, .threadLocal⟩ = some (ThreadLocal.initial 0))
    (hatom0 : atom.event hist.length = some ⟨wLane, ([] : List _), .other⟩)
    (hatom1 : atom.event (hist.length + 1) = some ⟨wLane, preds, (⟨owner, .returnSite ⟨k, a, v, tk⟩⟩ : Label m6ABI 0).action⟩)
    (heff : SiteEffect owner (ThreadLocal.initial 0) (hist.length + 1) cells ⟨k, a, v, tk⟩ cells' preds)
    (hdraw' : cells'.draws = cells.draws)
    (henter : BodyPrefix (m6Code e).body f ([.enter tk k a] : List BindEvent) (.waiting g tk))
    (hleave : BodyPrefix (m6Code e).body (.waiting g tk) ([.leave ⟨k, a, v, tk⟩] : List BindEvent) f')
    (hup : UpdateDrops drops ⟨k, a, v, tk⟩ drops') :
    BoundaryReplay (m6PublicOps 0) atom hist
      ⟨pub, cells, m6LaneStack (code := m6Code) (⟨owner, ancestor, e, f, false, drops⟩ :: rest), tk⟩
      ([⟨owner, .beginSite ⟨tk⟩ k a⟩, ⟨owner, .returnSite ⟨k, a, v, tk⟩⟩] : List _)
      ⟨pub, cells', m6LaneStack (code := m6Code) (⟨owner, ancestor, e, f', false, drops'⟩ :: rest), tk + 1⟩ := by
  let s0 : Resources m6Code 0 := ⟨pub, cells, m6LaneStack (code := m6Code) (⟨owner, ancestor, e, f, false, drops⟩ :: rest), tk⟩
  let s1 : Resources m6Code 0 :=
    ⟨pub, cells, m6LaneStack (code := m6Code) (Saved.start m6Code ⟨wLane, ⟨tk⟩⟩ (some owner) (.site k a) ::
      ⟨owner, ancestor, e, .waiting g tk, false, drops⟩ :: rest), tk + 1⟩
  let s2 : Resources m6Code 0 := ⟨pub, cells', m6LaneStack (code := m6Code) (⟨owner, ancestor, e, f', false, drops'⟩ :: rest), tk + 1⟩
  have step0 : BoundaryStep (m6PublicOps 0) atom hist s0 ⟨owner, .beginSite ⟨tk⟩ k a⟩ s1 :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨([] : List _), ⟨ThreadLocal.initial 0, howner ▸ hreg, rfl, rfl⟩,
            by simpa [Label.action, howner] using hatom0⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            cases owner with | mk ln tko =>
            dsimp only at howner; subst howner
            simp only [Resources.activations, s0, s1, m6LaneStack_self, Label.bracket]
            exact .beginSite hleaf rfl henter
          otherLanes := fun l hl => m6LaneStack_other _ _ l (howner ▸ hl) } }
  have step1 : BoundaryStep (m6PublicOps 0) atom (hist ++ ([⟨owner, .beginSite ⟨tk⟩ k a⟩] : List _))
      s1 ⟨owner, .returnSite ⟨k, a, v, tk⟩⟩ s2 :=
    { publicEffect := rfl
      cells :=
        { draw := by simp [DrawAt, hnd, s1, s2, hdraw']
          heapAndAtomic := ⟨preds, ⟨ThreadLocal.initial 0, howner ▸ hreg, by
              simpa [List.length_append, List.length_singleton] using heff⟩,
            by simpa [List.length_append, List.length_singleton, howner] using hatom1⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            cases owner with | mk ln tko =>
            dsimp only at howner; subst howner
            simp only [Resources.activations, s1, s2, m6LaneStack_self, Label.bracket, Saved.start]
            refine .returnSite hnotInit hnotCatch ?_ hleave hup
            rw [hri]
            change FinishedFrom (siteEntryCode k a).body (.running (siteEntryCode k a).body.entry) ([] : List _) ((siteEntryCode k a).pack v)
            rw [hprim]
            exact ⟨(), .stop _, rfl⟩
          otherLanes := fun l hl => m6LaneStack_other _ _ l (howner ▸ hl) } }
  exact .cons step0 (.cons step1 (.nil _ _))

private noncomputable def m6SmInit : StdMutexState 0 :=
  (StdMutexState.empty (p := 0)).set .staging 0 (some ⟨(), none, false, none⟩)

private noncomputable def m6SmHeld (tk : Nat) (poisoned : Bool) (lastRel : Option Nat) : StdMutexState 0 :=
  (StdMutexState.empty (p := 0)).set .staging 0 (some ⟨(), some ((wLane, ⟨tk⟩), false), poisoned, lastRel⟩)

private noncomputable def m6SmReleased (poisoned : Bool) (pos : Nat) : StdMutexState 0 :=
  (StdMutexState.empty (p := 0)).set .staging 0 (some ⟨(), none, poisoned, some pos⟩)

private theorem m6Sm_set_eq (a b : Option (Mutex 0 Unit)) :
    ((StdMutexState.empty (p := 0)).set .staging 0 a).set .staging 0 b =
    (StdMutexState.empty (p := 0)).set .staging 0 b := by
  cases h : StdMutexState.empty (p := 0)
  simp only [StdMutexState.set]
  congr 1; funext m id
  by_cases hm : m = .staging
  · subst hm; by_cases hi : id = 0 <;> simp [hi]
  · simp [hm]

private def m6FsAfterOpen (src : std.path.PathBuf) : FileState :=
  { paths := fun p => if p = src.bytes then some 0 else none
    inodes := fun i => if i = 0 then some ([] : List _) else none
    handles := fun h => if h = 0 then some ⟨0, 0, false⟩ else none
    buffers := fun _ => none
    nextInode := 1, nextHandle := 1, nextBuffer := 0 }

private def m6FsAfterBufNew (src : std.path.PathBuf) : FileState :=
  { m6FsAfterOpen src with
    nextBuffer := 1
    buffers := fun b => if b = 0 then some (0, ([] : List _)) else none }

private def m6FsAfterDropBuf (src : std.path.PathBuf) : FileState :=
  { m6FsAfterOpen src with nextBuffer := 1 }

private def m6FsAfterRemove (fs : FileState) (src : std.path.PathBuf) : FileState :=
  { fs with paths := fun p => if p = src.bytes then none else fs.paths p }

private theorem m6FsAfterOpen_fresh (src : std.path.PathBuf) : (m6FsAfterOpen src).Fresh := by
  refine ⟨fun i hi => by dsimp [m6FsAfterOpen] at hi ⊢; split <;> [omega; rfl],
          fun h hh => by dsimp [m6FsAfterOpen] at hh ⊢; split <;> [omega; rfl],
          fun _ _ => rfl,
          fun q i h => by dsimp [m6FsAfterOpen] at h ⊢; split at h <;> cases h; omega,
          fun h fh hh => by dsimp [m6FsAfterOpen] at hh ⊢; split at hh <;> cases hh; dsimp; omega,
          fun _ _ _ h => by simp [m6FsAfterOpen] at h⟩

private theorem m6FsAfterBufNew_fresh (src : std.path.PathBuf) : (m6FsAfterBufNew src).Fresh := by
  have hf := m6FsAfterOpen_fresh src
  refine ⟨hf.1, hf.2.1,
    fun b hb => by dsimp [m6FsAfterBufNew] at hb ⊢; split <;> [omega; rfl],
    hf.2.2.2.1, hf.2.2.2.2.1,
    fun b h pending hb => by dsimp [m6FsAfterBufNew] at hb ⊢; split at hb <;> cases hb; dsimp [m6FsAfterOpen]; omega⟩

private theorem m6FsAfterDropBuf_fresh (src : std.path.PathBuf) : (m6FsAfterDropBuf src).Fresh := by
  have hf := m6FsAfterOpen_fresh src
  exact ⟨hf.1, hf.2.1, fun _ _ => rfl, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩

private theorem m6FsAfterDropBuf_drop (src : std.path.PathBuf) :
    FileState.dropBuffer (m6FsAfterBufNew src) (m6FsAfterDropBuf src) 0 0 := by
  refine ⟨([] : List _), ⟨0, 0, false⟩, m6FsAfterBufNew src, rfl, rfl, .inr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  · intro fh hh; exact ⟨fh, hh, rfl⟩
  · simp [m6FsAfterDropBuf, m6FsAfterBufNew, m6FsAfterOpen]
    funext c; by_cases hc : c = 0 <;> simp [hc]

private theorem m6FsAfterRemove_fresh {fs : FileState} (hf : fs.Fresh) (src : std.path.PathBuf) :
    (m6FsAfterRemove fs src).Fresh :=
  ⟨hf.1, hf.2.1, hf.2.2.1,
   fun q i h => by
     dsimp [m6FsAfterRemove] at h
     split at h
     · cases h
     · exact hf.2.2.2.1 q i h,
   hf.2.2.2.2.1, hf.2.2.2.2.2⟩

/-! ### Production Witness C1: `m6EntryCode (.writeBootstrap ...)` normal `fileOpen` error path -/

/-- **Production Witness C1**: Executes the real production `m6EntryCode (.writeBootstrap ...)`
(`Body.Kernel.snapshot.write_bootstrap`) under `CodePinned m6Code m6EntryCode` and `m6PublicOps 0`
on the lock-acquired `fileOpen` error path: `mutexNew .staging` → `mutexLock .staging` (`Ok g0`) →
`processId` → `fileOpen` (`Err err`) → `mutexUnlock .staging` → `leaveABI (.Err err)`. -/
theorem witness_prod_writeBootstrap_fileOpen_err
    (inp : parse.Input) (path : String)
    (secs : List (U32 × Model.Digest)) (hsecs : secs.length ≤ Usize.max) (tc : Model.Digest)
    (reg : alloc.vec.Vec Std.U8) (pid : Std.U32)
    (suffix : String) (suffixBytes : Slice Std.U8) (err : core.io.error.Error)
    (hq : inp.ensure_quiescent = .ok (.Ok ()))
    (hreg : FinishedFrom (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry
                inp (abiSections secs hsecs) (abiDigest tc))
              (.running (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry
                inp (abiSections secs hsecs) (abiDigest tc)).entry)
              ([] : List BindEvent) (.Ok reg))
    (hfmt : alloc.fmt.format () = .ok suffix)
    (hbytes : alloc.string.String.as_bytes suffix = .ok suffixBytes) :
    let pub0 : HostStateM6 := HostStateM6.empty.allocInput inp
    let base : Resources m6Code 0 :=
      { «public» := pub0, cells := { CellState.empty 0 with heap := wHeap }, stack := m6LaneStack (code := m6Code) ([] : List _), nextTicket := 0 }
    ∃ (log : List (Label m6ABI 0)) (now : Resources m6Code 0),
      CodePinned m6Code m6EntryCode ∧
      BoundaryReplay (m6PublicOps 0) (m6Atom log) ([] : List _) base log now ∧
      DisjointLivePublicM6 log ∧
      PublicWellBracketedM6 log ∧
      NoReuseAfterUnwindM6 log ∧
      OpenPublicM6 log = ([] : List _) ∧
      now.cells.stdMutexes.entries .staging 0 = some ⟨(), none, false, some 10⟩ := by
  intro pub0 base
  let dest : std.path.Path := pathOfString path
  let stagedPath : std.path.PathBuf := { bytes := dest.bytes ++ suffixBytes.val }
  let c : CallM6 := .writeBootstrap 0 path secs tc
  let args : ArgsM6 c := ⟨⟨inp, ⟨hsecs⟩⟩⟩
  obtain ⟨gNew, gLock, gPid, gOpen, gUnl, f1, f2, f3, f4,
      sNewE, sNewL, sLockE, sLockL, sPidE, sPidL, sOpenE, sOpenL, sUnlE, sUnlL⟩ :=
    writeBootstrap_body_fileOpen_err inp dest (abiSections secs hsecs) (abiDigest tc)
      reg pid suffix suffixBytes err (.Ok g0) (.inl rfl) hq hreg hfmt hbytes 1 2 3 4 5
  obtain ⟨fDone, hpDone, hdDone⟩ := sUnlL
  let l0 : Label m6ABI 0 := ⟨wAct 0, .enterABI c args⟩
  let l1 : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨1⟩ (.mutexNew .staging) ()⟩
  let l2 : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.mutexNew .staging, (), m0, 1⟩⟩
  let l3 : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨2⟩ (.mutexLock .staging) m0⟩
  let l4 : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.mutexLock .staging, m0, .Ok g0, 2⟩⟩
  let l5 : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨3⟩ .processId ()⟩
  let l6 : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.processId, (), pid, 3⟩⟩
  let l7 : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨4⟩ .fileOpen (stagedPath, createNewOpts)⟩
  let l8 : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.fileOpen, (stagedPath, createNewOpts), .Err err, 4⟩⟩
  let l9 : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨5⟩ (.mutexUnlock .staging) g0⟩
  let l10 : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.mutexUnlock .staging, g0, (), 5⟩⟩
  let l11 : Label m6ABI 0 := ⟨wAct 0, .leaveABI c args (.Err err) (.Err err)⟩
  let log : List (Label m6ABI 0) := ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] : List _)
  let atom := m6Atom log
  have hAllLane : ∀ x ∈ log, x.activation.lane = wLane := by
    intro x hx; simp only [log, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hatom : ∀ i (hi : i < log.length), atom.event i = some ⟨wLane, ([] : List _), (log[i]'hi).action⟩ := by
    intro i hi
    simp only [atom, m6Atom, List.getElem?_eq_getElem hi, Option.map_some]
    have hln : (log[i]'hi).activation.lane = wLane := hAllLane _ (List.getElem_mem hi)
    congr 2
  let cells0 : CellState 0 := { CellState.empty 0 with heap := wHeap }
  let cells1 : CellState 0 := { cells0 with stdMutexes := m6SmInit }
  let cells2 : CellState 0 := { cells0 with stdMutexes := m6SmHeld 0 false none }
  let cells3 : CellState 0 := { cells0 with stdMutexes := m6SmReleased false 10 }
  have hargs : m6ArgsAt pub0 c args := by simp [pub0, c, args, m6ArgsAt, HostStateM6.allocInput, HostStateM6.empty, setFnM6]
  have hEnter : BoundaryStep (m6PublicOps 0) atom ([] : List _) base l0
      ⟨pub0, cells0, m6LaneStack (code := m6Code) ([Saved.start m6Code (wAct 0) none (.abi c args)] : List _), 1⟩ :=
    { publicEffect := ⟨_, wHeap_declaring, by simp [base, m6PublicOps, hargs]⟩
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 0 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, base, wAct, l0, m6LaneStack_self, Label.bracket]; exact .enter rfl
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hNew := m6ReplayPrimSite (atom := atom) (hist := ([l0] : List _)) (pub := pub0) (cells := cells0) (cells' := cells1)
    (owner := wAct 0) (ancestor := none) (e := .abi c args) (drops := ([] : List _)) (drops' := ([] : List _)) (rest := ([] : List _))
    (k := .mutexNew .staging) (a := ()) (v := m0) (tk := 1) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 1 (by simp [log])) (hatom 2 (by simp [log]))
    ⟨rfl, by simp [cells1, cells0, m6SmInit, CellState.empty, StdMutexState.empty], rfl⟩
    rfl sNewE sNewL rfl
  have hLock := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2] : List _)) (pub := pub0) (cells := cells1) (cells' := cells2)
    (owner := wAct 0) (ancestor := none) (e := .abi c args) (drops := ([] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .mutexLock .staging) (a := m0) (v := .Ok g0) (tk := 2) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 3 (by simp [log])) (hatom 4 (by simp [log]))
    (by
      refine ⟨⟨(), none, false, none⟩, false, (), ⟨(), some ((wLane, ⟨0⟩), false), false, none⟩,
        by simp [cells1, m6SmInit, StdMutexState.set], rfl, rfl, ?_, rfl⟩
      simp [cells1, cells2, m6SmInit, m6SmHeld, m6Sm_set_eq])
    rfl sLockE sLockL (by simp [UpdateDrops])
  have hPid := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2, l3, l4] : List _)) (pub := pub0) (cells := cells2) (cells' := cells2)
    (owner := wAct 0) (ancestor := none) (e := .abi c args) (drops := ([.guard .staging 0] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .processId) (a := ()) (v := pid) (tk := 3) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 5 (by simp [log])) (hatom 6 (by simp [log]))
    ⟨cells2.files, ⟨rfl, FileState.empty_fresh⟩, rfl, rfl⟩ rfl sPidE sPidL (by simp [UpdateDrops])
  have hOpen := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2, l3, l4, l5, l6] : List _)) (pub := pub0) (cells := cells2) (cells' := cells2)
    (owner := wAct 0) (ancestor := none) (e := .abi c args) (drops := ([.guard .staging 0] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .fileOpen) (a := (stagedPath, createNewOpts)) (v := .Err err) (tk := 4) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 7 (by simp [log])) (hatom 8 (by simp [log]))
    ⟨cells2.files, ⟨rfl, FileState.empty_fresh⟩, rfl, rfl⟩ rfl sOpenE sOpenL (by simp [UpdateDrops])
  have hUnl := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2, l3, l4, l5, l6, l7, l8] : List _)) (pub := pub0) (cells := cells2) (cells' := cells3)
    (owner := wAct 0) (ancestor := none) (e := .abi c args) (drops := ([.guard .staging 0] : List _)) (drops' := ([] : List _)) (rest := ([] : List _))
    (k := .mutexUnlock .staging) (a := g0) (v := ()) (tk := 5) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 9 (by simp [log])) (hatom 10 (by simp [log]))
    (by
      refine ⟨⟨(), some ((wLane, ⟨0⟩), false), false, none⟩, ⟨(), none, false, some 10⟩,
        by simp [cells2, m6SmHeld, StdMutexState.set], rfl, ?_, rfl⟩
      simp [cells2, cells3, m6SmHeld, m6SmReleased, m6Sm_set_eq])
    rfl sUnlE hpDone ⟨⟨([] : List _), ([] : List _), rfl, rfl⟩, fun _ _ h => by simp at h⟩
  have hLeave : BoundaryStep (m6PublicOps 0) atom ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] : List _)
      ⟨pub0, cells3, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c args, .running fDone, false, ([] : List _)⟩] : List _), 6⟩ l11
      ⟨pub0, cells3, m6LaneStack (code := m6Code) ([] : List _), 6⟩ :=
    { publicEffect := by simp [l11, PublicStep, m6PublicOps, m6LeaveState, c]; rfl
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 11 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, wAct, l11, m6LaneStack_self, Label.bracket]; exact .leave ⟨fDone, .stop _, hdDone⟩
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hrep : BoundaryReplay (m6PublicOps 0) atom ([] : List _) base log ⟨pub0, cells3, m6LaneStack (code := m6Code) ([] : List _), 6⟩ := by
    have r1 := (BoundaryReplay.cons hEnter (.nil _ _)).append (by simpa [Saved.start, m6Code, m6EntryCode] using hNew)
    have r2 := r1.append (by simpa [List.append_assoc] using hLock)
    have r3 := r2.append (by simpa [List.append_assoc] using hPid)
    have r4 := r3.append (by simpa [List.append_assoc] using hOpen)
    have r5 := r4.append (by simpa [List.append_assoc] using hUnl)
    have r5' : BoundaryReplay (m6PublicOps 0) atom ([] : List _) base ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] : List _) _ := r5
    have r6 := r5'.append (BoundaryReplay.cons hLeave (.nil _ _))
    simpa [log, List.append_assoc] using r6
  have hsplit : ∀ pre l, pre ++ ([l] : List _) <+: log →
      (pre = ([] : List _) ∧ l = l0) ∨
      (pre = ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] : List _) ∧ l = l11) ∨
      (l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) := by
    intro pre l ⟨suf, hs⟩
    have hlt : pre.length < log.length := by
      have := congrArg List.length hs; simp at this; omega
    have hl : l = log[pre.length]'hlt := by
      have := congrArg (fun xs => xs[pre.length]?) hs
      simp [List.getElem?_eq_getElem hlt] at this
      exact this
    have h12 : pre.length < 12 := by simpa [log] using hlt
    match hlen : pre.length with
    | 0 => left; cases pre with | nil => exact ⟨rfl, by simpa [log, hlen] using hl⟩ | cons _ _ => simp at hlen
    | 11 =>
      right; left
      have hs' : pre ++ ([l] ++ suf) = log := by simpa [List.append_assoc] using hs
      have htk := congrArg (List.take 11) hs'
      rw [List.take_left' hlen] at htk
      exact ⟨by simpa [log] using htk, by simpa [log, hlen] using hl⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      right; right; rw [hl]; simp [hlen, log, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, Label.isABI]
    | n + 12 => omega
  have hDisj : DisjointLivePublicM6 log := by
    refine ⟨?_, ?_⟩
    · intro pre l hp c' args' hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
      · cases hobs
        exact ⟨fun _ _ h => by simp [OpenPublicM6] at h, fun _ h => by simp [OpenPublicM6] at h⟩
      · cases hobs
      · rw [Label.isABI, hobs] at habi; cases habi
    · intro pre l hp id hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hnd⟩
      · cases hobs
      · cases hobs
      · exact absurd hobs (hnd (.input id))
  have hBrack : PublicWellBracketedM6 log := by
    refine ⟨?_, ?_, ?_⟩
    · intro pre l hp c' args' ret out hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
      · cases hobs
      · cases hobs
        refine ⟨by simp [OpenPublicM6, openPublicStepM6, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11],
          ([] : List _), ([l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] : List _), rfl, fun l' hl' _ => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [Label.isABI, hobs] at habi; cases habi
    · intro pre l hp _ pre' l' hp' _
      have hm1 : l ∈ log := hp.subset (by simp)
      have hm2 : l' ∈ log := (List.IsPrefix.trans hp' (List.IsPrefix.trans ⟨([l] : List _), rfl⟩ hp)).subset (by simp)
      rw [hAllLane l hm1, hAllLane l' hm2]
    · intro pre l hp c' args' hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
      · cases hobs
      · cases hobs
      · rw [Label.isABI, hobs] at habi; cases habi
  have hNoReuse : NoReuseAfterUnwindM6 log := by
    intro pre l post heq c' args' hobs
    have hp : pre ++ ([l] : List _) <+: log := ⟨post, by simpa [List.append_assoc] using heq.symm⟩
    rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
    · cases hobs
    · cases hobs
    · rw [Label.isABI, hobs] at habi; cases habi
  refine ⟨log, ⟨pub0, cells3, m6LaneStack (code := m6Code) ([] : List _), 6⟩, m6Code_pinned, hrep, hDisj, hBrack, hNoReuse,
    by simp [log, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, OpenPublicM6, openPublicStepM6],
    by simp [cells3, m6SmReleased, StdMutexState.set]⟩

/-! ### Production Witness C2: `m6EntryCode (.writeBootstrap ...)` unwind + pinned `Staged::drop` + poisoned-lock resume on same lane -/

/-- **Production Witness C2**: End-to-end replay executing the real production
`m6EntryCode (.writeBootstrap ...)` (`Body.Kernel.snapshot.write_bootstrap`) and pinned
`stagedDropEntryCode` (`Body.Kernel.snapshot.Staged.Insts.CoreOpsDropDrop.drop ⟨stagedPath, false⟩`):
1. Call 1 (`.writeBootstrap 0 ...`) runs `STAGING_LOCK`, `Mutex.lock` (`Ok g0`), `Staged.create`
   (`Ok ⟨0⟩`), and `BufWriter.with_capacity` (`bufNew` → `⟨⟨0⟩, 0⟩`), accumulating
   `drops = [.bufWriter 0 0, .staged stagedPath, .guard .staging 0]`.
2. A panic inside `encode` unwinds in exact source drop order:
   `dropBuffer 0 0` → `beginStagedDrop` → pinned `Staged::drop` `.removeFile stagedPath` →
   `endStagedDrop` → `unwindMutex .staging 0 ()` (poisons cell 0!) → `leaveUnwoundABI`.
3. Call 2 (`.writeBootstrap 1 ...`) on the **same lane** with a fresh `Input 1` re-runs
   `m6EntryCode (.writeBootstrap ...)`, acquires the **poisoned** `.staging` lock (`Err ⟨g0⟩`),
   recovers the guard via the generated `Result.unwrap_or_else PoisonError.into_inner`, unlocks
   cell 0 cleanly (holder = none, poisoned preserved), and leaves normally via `leaveABI`.
4. Proves `CodePinned m6Code m6EntryCode`, `BoundaryReplay (m6PublicOps 0)`,
   `DisjointLivePublicM6`, `PublicWellBracketedM6`, `NoReuseAfterUnwindM6`, `OpenPublicM6 = []`,
   `stagedPath` unlinked, `.staging` lock free (`holder = none`, `poisoned = true`), and that a later call on the
   unwound `Input 0` violates `NoReuseAfterUnwindM6`. -/
theorem witness_prod_writeBootstrap_unwind_then_resumed_call
    (inp0 inp1 : parse.Input) (path : String)
    (secs : List (U32 × Model.Digest)) (hsecs : secs.length ≤ Usize.max) (tc : Model.Digest)
    (reg0 reg1 : alloc.vec.Vec Std.U8) (pid : Std.U32)
    (suffix : String) (suffixBytes : Slice Std.U8) (err : core.io.error.Error)
    (hq0 : inp0.ensure_quiescent = .ok (.Ok ()))
    (hq1 : inp1.ensure_quiescent = .ok (.Ok ()))
    (hreg0 : FinishedFrom (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry
                inp0 (abiSections secs hsecs) (abiDigest tc))
              (.running (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry
                inp0 (abiSections secs hsecs) (abiDigest tc)).entry)
              ([] : List BindEvent) (.Ok reg0))
    (hreg1 : FinishedFrom (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry
                inp1 (abiSections secs hsecs) (abiDigest tc))
              (.running (Body.Kernel.parse.artifact.io.bootstrap.encode_bootstrap_registry
                inp1 (abiSections secs hsecs) (abiDigest tc)).entry)
              ([] : List BindEvent) (.Ok reg1))
    (hfmt : alloc.fmt.format () = .ok suffix)
    (hbytes : alloc.string.String.as_bytes suffix = .ok suffixBytes) :
    let pub0 : HostStateM6 := (HostStateM6.empty.allocInput inp0).allocInput inp1
    let base : Resources m6Code 0 :=
      { «public» := pub0, cells := { CellState.empty 0 with heap := wHeap }, stack := m6LaneStack (code := m6Code) ([] : List _), nextTicket := 0 }
    let stagedPath : std.path.PathBuf := { bytes := (pathOfString path).bytes ++ suffixBytes.val }
    ∃ (log : List (Label m6ABI 0)) (preds : Nat → List Nat) (now : Resources m6Code 0),
      CodePinned m6Code m6EntryCode ∧
      BoundaryReplay (m6PublicOps 0) (m6Atom log preds) ([] : List _) base log now ∧
      DisjointLivePublicM6 log ∧
      PublicWellBracketedM6 log ∧
      NoReuseAfterUnwindM6 log ∧
      OpenPublicM6 log = ([] : List _) ∧
      now.cells.stdMutexes.entries .staging 0 = some ⟨(), none, true, some 28⟩ ∧
      now.cells.files.paths stagedPath.bytes = none ∧
      ¬ NoReuseAfterUnwindM6 (log ++ ([⟨wAct 14, .enterABI (.writeBootstrap 0 path secs tc) ⟨⟨inp0, ⟨hsecs⟩⟩⟩⟩] : List _)) := by
  intro pub0 base stagedPath
  let dest : std.path.Path := pathOfString path
  let cap : Std.Usize := 1#usize.wrapping_shl_IScalar 22#i32
  let c0 : CallM6 := .writeBootstrap 0 path secs tc
  let args0 : ArgsM6 c0 := ⟨⟨inp0, ⟨hsecs⟩⟩⟩
  let c1 : CallM6 := .writeBootstrap 1 path secs tc
  let args1 : ArgsM6 c1 := ⟨⟨inp1, ⟨hsecs⟩⟩⟩
  let file0 : std.fs.File := ⟨0⟩
  let bw0 : alloc.io.buffered.bufwriter.BufWriter std.fs.File := ⟨file0, 0⟩
  obtain ⟨gNew0, gLock0, gPid0, gOpen0, gBuf0, fNew0, fLock0, fPid0, fOpen0, fBuf0,
      sNewE0, sNewL0, sLockE0, sLockL0, sPidE0, sPidL0, sOpenE0, sOpenL0, sBufE0, sBufL0⟩ :=
    writeBootstrap_body_to_bufNew inp0 dest (abiSections secs hsecs) (abiDigest tc)
      reg0 pid suffix suffixBytes file0 bw0 hq0 hreg0 hfmt hbytes 1 2 3 4 5
  obtain ⟨gRem, fRemRes, hsdE, hsdL, hsdFin⟩ := stagedDropEntryCode_steps (A := m6ABI) stagedPath 7
  obtain ⟨gNew1, gLock1, gPid1, gOpen1, gUnl1, fNew1, fLock1, fPid1, fOpen1,
      sNewE1, sNewL1, sLockE1, sLockL1, sPidE1, sPidL1, sOpenE1, sOpenL1, sUnlE1, sUnlL1⟩ :=
    writeBootstrap_body_fileOpen_err inp1 dest (abiSections secs hsecs) (abiDigest tc)
      reg1 pid suffix suffixBytes err (.Err ⟨g0⟩) (.inr rfl) hq1 hreg1 hfmt hbytes 9 10 11 12 13
  obtain ⟨fDone1, hpDone1, hdDone1⟩ := sUnlL1
  let l0  : Label m6ABI 0 := ⟨wAct 0, .enterABI c0 args0⟩
  let l1  : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨1⟩ (.mutexNew .staging) ()⟩
  let l2  : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.mutexNew .staging, (), m0, 1⟩⟩
  let l3  : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨2⟩ (.mutexLock .staging) m0⟩
  let l4  : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.mutexLock .staging, m0, .Ok g0, 2⟩⟩
  let l5  : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨3⟩ .processId ()⟩
  let l6  : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.processId, (), pid, 3⟩⟩
  let l7  : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨4⟩ .fileOpen (stagedPath, createNewOpts)⟩
  let l8  : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.fileOpen, (stagedPath, createNewOpts), .Ok file0, 4⟩⟩
  let l9  : Label m6ABI 0 := ⟨wAct 0, .beginSite ⟨5⟩ .bufNew (cap, file0)⟩
  let l10 : Label m6ABI 0 := ⟨wAct 0, .returnSite ⟨.bufNew, (cap, file0), bw0, 5⟩⟩
  let l11 : Label m6ABI 0 := ⟨wAct 0, .dropBuffer 0 0⟩
  let l12 : Label m6ABI 0 := ⟨wAct 0, .beginStagedDrop ⟨6⟩ stagedPath⟩
  let l13 : Label m6ABI 0 := ⟨wAct 6, .beginSite ⟨7⟩ .removeFile stagedPath⟩
  let l14 : Label m6ABI 0 := ⟨wAct 6, .returnSite ⟨.removeFile, stagedPath, .Ok (), 7⟩⟩
  let l15 : Label m6ABI 0 := ⟨wAct 0, .endStagedDrop ⟨6⟩ stagedPath⟩
  let l16 : Label m6ABI 0 := ⟨wAct 0, .unwindMutex .staging 0 ()⟩
  let l17 : Label m6ABI 0 := ⟨wAct 0, .leaveUnwoundABI c0 args0⟩
  let l18 : Label m6ABI 0 := ⟨wAct 8, .enterABI c1 args1⟩
  let l19 : Label m6ABI 0 := ⟨wAct 8, .beginSite ⟨9⟩ (.mutexNew .staging) ()⟩
  let l20 : Label m6ABI 0 := ⟨wAct 8, .returnSite ⟨.mutexNew .staging, (), m0, 9⟩⟩
  let l21 : Label m6ABI 0 := ⟨wAct 8, .beginSite ⟨10⟩ (.mutexLock .staging) m0⟩
  let l22 : Label m6ABI 0 := ⟨wAct 8, .returnSite ⟨.mutexLock .staging, m0, .Err ⟨g0⟩, 10⟩⟩
  let l23 : Label m6ABI 0 := ⟨wAct 8, .beginSite ⟨11⟩ .processId ()⟩
  let l24 : Label m6ABI 0 := ⟨wAct 8, .returnSite ⟨.processId, (), pid, 11⟩⟩
  let l25 : Label m6ABI 0 := ⟨wAct 8, .beginSite ⟨12⟩ .fileOpen (stagedPath, createNewOpts)⟩
  let l26 : Label m6ABI 0 := ⟨wAct 8, .returnSite ⟨.fileOpen, (stagedPath, createNewOpts), .Err err, 12⟩⟩
  let l27 : Label m6ABI 0 := ⟨wAct 8, .beginSite ⟨13⟩ (.mutexUnlock .staging) g0⟩
  let l28 : Label m6ABI 0 := ⟨wAct 8, .returnSite ⟨.mutexUnlock .staging, g0, (), 13⟩⟩
  let l29 : Label m6ABI 0 := ⟨wAct 8, .leaveABI c1 args1 (.Err err) (.Err err)⟩
  let preds : Nat → List Nat := fun i => if i = 22 then ([16] : List _) else ([] : List _)
  let log : List (Label m6ABI 0) :=
    ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17,
      l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29] : List _)
  let atom := m6Atom log preds
  have hAllLane : ∀ x ∈ log, x.activation.lane = wLane := by
    intro x hx; simp only [log, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hatom : ∀ i (hi : i < log.length), atom.event i = some ⟨wLane, preds i, (log[i]'hi).action⟩ := by
    intro i hi
    simp only [atom, m6Atom, List.getElem?_eq_getElem hi, Option.map_some]
    have hln : (log[i]'hi).activation.lane = wLane := hAllLane _ (List.getElem_mem hi)
    congr 2
  let cells0 : CellState 0 := { CellState.empty 0 with heap := wHeap }
  let cells1 : CellState 0 := { cells0 with stdMutexes := m6SmInit }
  let cells2 : CellState 0 := { cells0 with stdMutexes := m6SmHeld 0 false none }
  let cellsOpen : CellState 0 := { cells2 with files := m6FsAfterOpen stagedPath }
  let cellsBuf : CellState 0 := { cells2 with files := m6FsAfterBufNew stagedPath }
  let cellsDropB : CellState 0 := { cells2 with files := m6FsAfterDropBuf stagedPath }
  let cellsRem : CellState 0 := { cells2 with files := m6FsAfterRemove (m6FsAfterDropBuf stagedPath) stagedPath }
  let cellsUnwM : CellState 0 := { cellsRem with stdMutexes := m6SmReleased true 16 }
  let cellsLock2 : CellState 0 := { cellsRem with stdMutexes := m6SmHeld 8 true (some 16) }
  let cellsUnl2 : CellState 0 := { cellsRem with stdMutexes := m6SmReleased true 28 }
  have hargs0 : m6ArgsAt pub0 c0 args0 := by
    simp [pub0, c0, args0, m6ArgsAt, HostStateM6.allocInput, HostStateM6.empty, setFnM6]
  have hargs1 : m6ArgsAt pub0 c1 args1 := by
    simp [pub0, c1, args1, m6ArgsAt, HostStateM6.allocInput, HostStateM6.empty, setFnM6]
  have hEnter0 : BoundaryStep (m6PublicOps 0) atom ([] : List _) base l0
      ⟨pub0, cells0, m6LaneStack (code := m6Code) ([Saved.start m6Code (wAct 0) none (.abi c0 args0)] : List _), 1⟩ :=
    { publicEffect := ⟨_, wHeap_declaring, by simp [base, m6PublicOps, hargs0]⟩
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 0 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, base, wAct, l0, m6LaneStack_self, Label.bracket]; exact .enter rfl
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hNew0 := m6ReplayPrimSite (atom := atom) (hist := ([l0] : List _)) (pub := pub0) (cells := cells0) (cells' := cells1)
    (owner := wAct 0) (ancestor := none) (e := .abi c0 args0) (drops := ([] : List _)) (drops' := ([] : List _)) (rest := ([] : List _))
    (k := .mutexNew .staging) (a := ()) (v := m0) (tk := 1) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 1 (by simp [log])) (hatom 2 (by simp [log]))
    ⟨rfl, by simp [cells1, cells0, m6SmInit, CellState.empty, StdMutexState.empty], rfl⟩
    rfl sNewE0 sNewL0 rfl
  have hLock0 := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2] : List _)) (pub := pub0) (cells := cells1) (cells' := cells2)
    (owner := wAct 0) (ancestor := none) (e := .abi c0 args0) (drops := ([] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .mutexLock .staging) (a := m0) (v := .Ok g0) (tk := 2) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 3 (by simp [log])) (hatom 4 (by simp [log]))
    (by refine ⟨⟨(), none, false, none⟩, false, (), ⟨(), some ((wLane, ⟨0⟩), false), false, none⟩,
          by simp [cells1, m6SmInit, StdMutexState.set], rfl, rfl, ?_, rfl⟩
        simp [cells1, cells2, m6SmInit, m6SmHeld, m6Sm_set_eq])
    rfl sLockE0 sLockL0 (by simp [UpdateDrops])
  have hPid0 := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2, l3, l4] : List _)) (pub := pub0) (cells := cells2) (cells' := cells2)
    (owner := wAct 0) (ancestor := none) (e := .abi c0 args0) (drops := ([.guard .staging 0] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .processId) (a := ()) (v := pid) (tk := 3) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 5 (by simp [log])) (hatom 6 (by simp [log]))
    ⟨cells2.files, ⟨rfl, FileState.empty_fresh⟩, rfl, rfl⟩ rfl sPidE0 sPidL0 (by simp [UpdateDrops])
  have hOpen0 := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2, l3, l4, l5, l6] : List _)) (pub := pub0) (cells := cells2) (cells' := cellsOpen)
    (owner := wAct 0) (ancestor := none) (e := .abi c0 args0) (drops := ([.guard .staging 0] : List _)) (drops' := ([.staged stagedPath, .guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .fileOpen) (a := (stagedPath, createNewOpts)) (v := .Ok file0) (tk := 4) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 7 (by simp [log])) (hatom 8 (by simp [log]))
    (by
      refine ⟨m6FsAfterOpen stagedPath, ⟨?_, m6FsAfterOpen_fresh stagedPath⟩, rfl, rfl⟩
      refine ⟨0, true, ([] : List _), ?_, rfl, ?_⟩
      · simp [cells2, cells0, CellState.empty, FileState.empty, createNewOpts]
      · simp [cells2, cells0, CellState.empty, FileState.empty, m6FsAfterOpen, createNewOpts]
        funext h; by_cases hh : h = 0 <;> simp [hh])
    rfl sOpenE0 sOpenL0 (by simp [UpdateDrops, createNewOpts])
  have hBuf0 := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2, l3, l4, l5, l6, l7, l8] : List _)) (pub := pub0) (cells := cellsOpen) (cells' := cellsBuf)
    (owner := wAct 0) (ancestor := none) (e := .abi c0 args0) (drops := ([.staged stagedPath, .guard .staging 0] : List _))
    (drops' := ([.bufWriter 0 0, .staged stagedPath, .guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .bufNew) (a := (cap, file0)) (v := bw0) (tk := 5) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 9 (by simp [log])) (hatom 10 (by simp [log]))
    (by
      refine ⟨m6FsAfterBufNew stagedPath, ⟨?_, m6FsAfterBufNew_fresh stagedPath⟩, rfl, rfl⟩
      refine ⟨rfl, by simp [cellsOpen, m6FsAfterOpen, file0], ?_⟩
      simp [cellsOpen, m6FsAfterOpen, m6FsAfterBufNew, file0]
      funext c; by_cases hc : c = 0 <;> simp [hc])
    rfl sBufE0 sBufL0 (by simp [UpdateDrops, bw0, file0])
  have hDropB : BoundaryStep (m6PublicOps 0) atom ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10] : List _)
      ⟨pub0, cellsBuf, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c0 args0, fBuf0, false, ([.bufWriter 0 0, .staged stagedPath, .guard .staging 0] : List _)⟩] : List _), 6⟩ l11
      ⟨pub0, cellsDropB, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c0 args0, fBuf0, false, ([.staged stagedPath, .guard .staging 0] : List _)⟩] : List _), 6⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, ⟨m6FsAfterDropBuf stagedPath, m6FsAfterDropBuf_drop stagedPath, m6FsAfterDropBuf_fresh stagedPath, rfl, rfl⟩⟩, hatom 11 (by simp [log])⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by simp only [Resources.activations, wAct, l11, m6LaneStack_self, Label.bracket]; exact .dropBuffer ⟨([] : List _), ([.staged stagedPath, .guard .staging 0] : List _), rfl, rfl⟩
          otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hBegSD : BoundaryStep (m6PublicOps 0) atom ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] : List _)
      ⟨pub0, cellsDropB, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c0 args0, fBuf0, false, ([.staged stagedPath, .guard .staging 0] : List _)⟩] : List _), 6⟩ l12
      ⟨pub0, cellsDropB, m6LaneStack (code := m6Code) ([Saved.start m6Code (wAct 6) (some (wAct 0)) (.stagedDrop stagedPath),
        ⟨wAct 0, none, .abi c0 args0, fBuf0, true, ([.staged stagedPath, .guard .staging 0] : List _)⟩] : List _), 7⟩ :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 12 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, wAct, l12, m6LaneStack_self, Label.bracket]
                   exact .beginStagedDrop rfl rfl List.mem_cons_self (fun d hd => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> rfl)
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hRem := m6ReplayPrimSite (atom := atom) (hist := ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12] : List _))
    (pub := pub0) (cells := cellsDropB) (cells' := cellsRem)
    (owner := wAct 6) (ancestor := some (wAct 0)) (e := .stagedDrop stagedPath) (drops := ([] : List _)) (drops' := ([] : List _))
    (rest := ([⟨wAct 0, none, .abi c0 args0, fBuf0, true, ([.staged stagedPath, .guard .staging 0] : List _)⟩] : List _))
    (k := .removeFile) (a := stagedPath) (v := .Ok ()) (tk := 7) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 13 (by simp [log])) (hatom 14 (by simp [log]))
    ⟨m6FsAfterRemove (m6FsAfterDropBuf stagedPath) stagedPath,
      ⟨⟨by simp [cellsDropB, m6FsAfterDropBuf, m6FsAfterOpen], rfl⟩,
       m6FsAfterRemove_fresh (m6FsAfterDropBuf_fresh stagedPath) stagedPath⟩, rfl, rfl⟩
    rfl hsdE hsdL ⟨(fun h => by cases h), Or.inl ⟨by simp, rfl⟩⟩
  have hEndSD : BoundaryStep (m6PublicOps 0) atom ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] : List _)
      ⟨pub0, cellsRem, m6LaneStack (code := m6Code) ([⟨wAct 6, some (wAct 0), .stagedDrop stagedPath, .running (fRemRes (.Ok ())), false, ([] : List _)⟩,
        ⟨wAct 0, none, .abi c0 args0, fBuf0, true, ([.staged stagedPath, .guard .staging 0] : List _)⟩] : List _), 8⟩ l15
      ⟨pub0, cellsRem, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c0 args0, fBuf0, true, ([.guard .staging 0] : List _)⟩] : List _), 8⟩ :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 15 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by
                   simp only [Resources.activations, wAct, l15, m6LaneStack_self, Label.bracket]
                   exact .endStagedDrop hsdFin ⟨([] : List _), ([.guard .staging 0] : List _), rfl, rfl⟩
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hUnwM : BoundaryStep (m6PublicOps 0) atom ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15] : List _)
      ⟨pub0, cellsRem, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c0 args0, fBuf0, true, ([.guard .staging 0] : List _)⟩] : List _), 8⟩ l16
      ⟨pub0, cellsUnwM, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c0 args0, fBuf0, true, ([] : List _)⟩] : List _), 8⟩ :=
    { publicEffect := rfl
      cells :=
        { draw := rfl
          heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, by
            refine ⟨⟨(), some ((wLane, ⟨0⟩), false), false, none⟩, ⟨(), none, true, some 16⟩,
              by simp [cellsRem, cells2, m6SmHeld, StdMutexState.set], rfl, ?_, rfl⟩
            simp [cellsRem, cellsUnwM, cells2, m6SmHeld, m6SmReleased, m6Sm_set_eq]⟩, hatom 16 (by simp [log])⟩
          readSource := fun _ _ _ h => by cases h }
      stack :=
        { current := by
            simp only [Resources.activations, wAct, l16, m6LaneStack_self, Label.bracket]
            exact .unwindMutex ⟨([] : List _), ([] : List _), rfl, rfl⟩ (fun _ _ h => nomatch h)
          otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hLeaveU : BoundaryStep (m6PublicOps 0) atom ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] : List _)
      ⟨pub0, cellsUnwM, m6LaneStack (code := m6Code) ([⟨wAct 0, none, .abi c0 args0, fBuf0, true, ([] : List _)⟩] : List _), 8⟩ l17
      ⟨pub0, cellsUnwM, m6LaneStack (code := m6Code) ([] : List _), 8⟩ :=
    { publicEffect := rfl
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 17 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, wAct, l17, m6LaneStack_self, Label.bracket]; exact .leaveUnwoundABI
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  let hPre2 : List (Label m6ABI 0) := ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17] : List _)
  have hEnter1 : BoundaryStep (m6PublicOps 0) atom hPre2
      ⟨pub0, cellsUnwM, m6LaneStack (code := m6Code) ([] : List _), 8⟩ l18
      ⟨pub0, cellsUnwM, m6LaneStack (code := m6Code) ([Saved.start m6Code (wAct 8) none (.abi c1 args1)] : List _), 9⟩ :=
    { publicEffect := ⟨_, wHeap_declaring, by simp [m6PublicOps, hargs1]⟩
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 18 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, wAct, l18, m6LaneStack_self, Label.bracket]; exact .enter rfl
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hNew1 := m6ReplayPrimSite (atom := atom) (hist := hPre2 ++ ([l18] : List _)) (pub := pub0) (cells := cellsUnwM) (cells' := cellsUnwM)
    (owner := wAct 8) (ancestor := none) (e := .abi c1 args1) (drops := ([] : List _)) (drops' := ([] : List _)) (rest := ([] : List _))
    (k := .mutexNew .staging) (a := ()) (v := m0) (tk := 9) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 19 (by simp [log])) (hatom 20 (by simp [log]))
    ⟨rfl, by simp [cellsUnwM, m6SmReleased, StdMutexState.set], rfl⟩
    rfl sNewE1 sNewL1 rfl
  have hLock1 := m6ReplayPrimSite (atom := atom) (hist := hPre2 ++ ([l18, l19, l20] : List _)) (pub := pub0) (cells := cellsUnwM) (cells' := cellsLock2)
    (owner := wAct 8) (ancestor := none) (e := .abi c1 args1) (drops := ([] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .mutexLock .staging) (a := m0) (v := .Err ⟨g0⟩) (tk := 10) (preds := ([16] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 21 (by simp [log])) (hatom 22 (by simp [log]))
    (by
      refine ⟨⟨(), none, true, some 16⟩, true, (), ⟨(), some ((wLane, ⟨8⟩), false), true, some 16⟩,
        by simp [cellsUnwM, m6SmReleased, StdMutexState.set], rfl, rfl, ?_, rfl⟩
      simp [cellsUnwM, cellsLock2, m6SmReleased, m6SmHeld, m6Sm_set_eq])
    rfl sLockE1 sLockL1 (by simp [UpdateDrops])
  have hPid1 := m6ReplayPrimSite (atom := atom) (hist := hPre2 ++ ([l18, l19, l20, l21, l22] : List _)) (pub := pub0) (cells := cellsLock2) (cells' := cellsLock2)
    (owner := wAct 8) (ancestor := none) (e := .abi c1 args1) (drops := ([.guard .staging 0] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .processId) (a := ()) (v := pid) (tk := 11) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 23 (by simp [log])) (hatom 24 (by simp [log]))
    ⟨cellsLock2.files, ⟨rfl, m6FsAfterRemove_fresh (m6FsAfterDropBuf_fresh stagedPath) stagedPath⟩, rfl, rfl⟩
    rfl sPidE1 sPidL1 (by simp [UpdateDrops])
  have hOpen1 := m6ReplayPrimSite (atom := atom) (hist := hPre2 ++ ([l18, l19, l20, l21, l22, l23, l24] : List _)) (pub := pub0) (cells := cellsLock2) (cells' := cellsLock2)
    (owner := wAct 8) (ancestor := none) (e := .abi c1 args1) (drops := ([.guard .staging 0] : List _)) (drops' := ([.guard .staging 0] : List _)) (rest := ([] : List _))
    (k := .fileOpen) (a := (stagedPath, createNewOpts)) (v := .Err err) (tk := 12) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 25 (by simp [log])) (hatom 26 (by simp [log]))
    ⟨cellsLock2.files, ⟨rfl, m6FsAfterRemove_fresh (m6FsAfterDropBuf_fresh stagedPath) stagedPath⟩, rfl, rfl⟩
    rfl sOpenE1 sOpenL1 (by simp [UpdateDrops])
  have hUnl1 := m6ReplayPrimSite (atom := atom) (hist := hPre2 ++ ([l18, l19, l20, l21, l22, l23, l24, l25, l26] : List _)) (pub := pub0) (cells := cellsLock2) (cells' := cellsUnl2)
    (owner := wAct 8) (ancestor := none) (e := .abi c1 args1) (drops := ([.guard .staging 0] : List _)) (drops' := ([] : List _)) (rest := ([] : List _))
    (k := .mutexUnlock .staging) (a := g0) (v := ()) (tk := 13) (preds := ([] : List _))
    rfl rfl rfl rfl rfl rfl rfl wHeap_read (hatom 27 (by simp [log])) (hatom 28 (by simp [log]))
    (by
      refine ⟨⟨(), some ((wLane, ⟨8⟩), false), true, some 16⟩, ⟨(), none, true, some 28⟩,
        by simp [cellsLock2, m6SmHeld, StdMutexState.set], rfl, ?_, rfl⟩
      simp [cellsLock2, cellsUnl2, m6SmHeld, m6SmReleased, m6Sm_set_eq])
    rfl sUnlE1 hpDone1 ⟨⟨([] : List _), ([] : List _), rfl, rfl⟩, fun _ _ h => by simp at h⟩
  have hLeave1 : BoundaryStep (m6PublicOps 0) atom (hPre2 ++ ([l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28] : List _))
      ⟨pub0, cellsUnl2, m6LaneStack (code := m6Code) ([⟨wAct 8, none, .abi c1 args1, .running fDone1, false, ([] : List _)⟩] : List _), 14⟩ l29
      ⟨pub0, cellsUnl2, m6LaneStack (code := m6Code) ([] : List _), 14⟩ :=
    { publicEffect := by simp [l29, PublicStep, m6PublicOps, m6LeaveState, c1]; rfl
      cells := { draw := rfl, heapAndAtomic := ⟨([] : List _), ⟨_, wHeap_read, rfl, rfl⟩, hatom 29 (by simp [log])⟩,
                 readSource := fun _ _ _ h => by cases h }
      stack := { current := by simp only [Resources.activations, wAct, l29, m6LaneStack_self, Label.bracket]; exact .leave ⟨fDone1, .stop _, hdDone1⟩
                 otherLanes := fun l hl => m6LaneStack_other _ _ l hl } }
  have hrep : BoundaryReplay (m6PublicOps 0) atom ([] : List _) base log ⟨pub0, cellsUnl2, m6LaneStack (code := m6Code) ([] : List _), 14⟩ := by
    have r1 := (BoundaryReplay.cons hEnter0 (.nil _ _)).append (by simpa [Saved.start, m6Code, m6EntryCode] using hNew0)
    have r2 := r1.append (by simpa [List.append_assoc] using hLock0)
    have r3 := r2.append (by simpa [List.append_assoc] using hPid0)
    have r4 := r3.append (by simpa [List.append_assoc] using hOpen0)
    have r5 := r4.append (by simpa [List.append_assoc] using hBuf0)
    have r6 := r5.append (by simpa [List.append_assoc] using (BoundaryReplay.cons hDropB (BoundaryReplay.cons hBegSD (.nil _ _))))
    have r7 := r6.append (by simpa [Saved.start, m6Code, m6EntryCode, List.append_assoc] using hRem)
    have r7' : BoundaryReplay (m6PublicOps 0) atom ([] : List _) base ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] : List _) _ := r7
    have r8 := r7'.append (BoundaryReplay.cons hEndSD (BoundaryReplay.cons hUnwM (BoundaryReplay.cons hLeaveU (.nil _ _))))
    have r9 := r8.append (by simpa [hPre2, List.append_assoc] using (BoundaryReplay.cons hEnter1 (.nil _ _)))
    have r10 := r9.append (by simpa [Saved.start, m6Code, m6EntryCode, hPre2, List.append_assoc] using hNew1)
    have r11 := r10.append (by simpa [hPre2, List.append_assoc] using hLock1)
    have r12 := r11.append (by simpa [hPre2, List.append_assoc] using hPid1)
    have r13 := r12.append (by simpa [hPre2, List.append_assoc] using hOpen1)
    have r14 := r13.append (by simpa [hPre2, List.append_assoc] using hUnl1)
    have r14' : BoundaryReplay (m6PublicOps 0) atom ([] : List _) base (hPre2 ++ ([l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28] : List _)) _ := r14
    have r15 := r14'.append (BoundaryReplay.cons hLeave1 (.nil _ _))
    simpa [log, hPre2, List.append_assoc] using r15
  have hsplit : ∀ pre l, pre ++ ([l] : List _) <+: log →
      (pre = ([] : List _) ∧ l = l0) ∨
      (pre = ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] : List _) ∧ l = l17) ∨
      (pre = hPre2 ∧ l = l18) ∨
      (pre = hPre2 ++ ([l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28] : List _) ∧ l = l29) ∨
      (l.isABI = false ∧ ∀ d, l.observation ≠ .dropPublic d) := by
    intro pre l ⟨suf, hs⟩
    have hlt : pre.length < log.length := by
      have := congrArg List.length hs; simp at this; omega
    have hl : l = log[pre.length]'hlt := by
      have := congrArg (fun xs => xs[pre.length]?) hs
      simp [List.getElem?_eq_getElem hlt] at this
      exact this
    have h30 : pre.length < 30 := by simpa [log] using hlt
    match hlen : pre.length with
    | 0 => left; cases pre with | nil => exact ⟨rfl, by simpa [log, hlen] using hl⟩ | cons _ _ => simp at hlen
    | 17 =>
      right; left
      have hs' : pre ++ ([l] ++ suf) = log := by simpa [List.append_assoc] using hs
      have htk := congrArg (List.take 17) hs'; rw [List.take_left' hlen] at htk
      exact ⟨by simpa [log] using htk, by simpa [log, hlen] using hl⟩
    | 18 =>
      right; right; left
      have hs' : pre ++ ([l] ++ suf) = log := by simpa [List.append_assoc] using hs
      have htk := congrArg (List.take 18) hs'; rw [List.take_left' hlen] at htk
      exact ⟨by simpa [log, hPre2] using htk, by simpa [log, hlen] using hl⟩
    | 29 =>
      right; right; right; left
      have hs' : pre ++ ([l] ++ suf) = log := by simpa [List.append_assoc] using hs
      have htk := congrArg (List.take 29) hs'; rw [List.take_left' hlen] at htk
      exact ⟨by simpa [log, hPre2] using htk, by simpa [log, hlen] using hl⟩
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
    | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 =>
      right; right; right; right; rw [hl]
      simp [hlen, log, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16,
            l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, Label.isABI]
    | n + 30 => omega
  have hOpenPre2 : OpenPublicM6 hPre2 = ([] : List _) := by
    simp [hPre2, OpenPublicM6, openPublicStepM6, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17]
  have hDisj : DisjointLivePublicM6 log := by
    refine ⟨?_, ?_⟩
    · intro pre l hp c' args' hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
      · cases hobs; exact ⟨fun _ _ h => by simp [OpenPublicM6] at h, fun _ h => by simp [OpenPublicM6] at h⟩
      · cases hobs
      · cases hobs; exact ⟨fun _ _ h => by rw [hOpenPre2] at h; simp at h, fun _ h => by rw [hOpenPre2] at h; simp at h⟩
      · cases hobs
      · rw [Label.isABI, hobs] at habi; cases habi
    · intro pre l hp id hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, hnd⟩
      · cases hobs
      · cases hobs
      · cases hobs
      · cases hobs
      · exact absurd hobs (hnd (.input id))
  have hBrack : PublicWellBracketedM6 log := by
    refine ⟨?_, ?_, ?_⟩
    · intro pre l hp c' args' ret out hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
      · cases hobs
      · cases hobs
      · cases hobs
      · cases hobs
        refine ⟨by simp [hPre2, OpenPublicM6, openPublicStepM6, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29],
          hPre2, ([l19, l20, l21, l22, l23, l24, l25, l26, l27, l28] : List _), rfl, fun l' hl' _ => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [Label.isABI, hobs] at habi; cases habi
    · intro pre l hp _ pre' l' hp' _
      have hm1 : l ∈ log := hp.subset (by simp)
      have hm2 : l' ∈ log := (List.IsPrefix.trans hp' (List.IsPrefix.trans ⟨([l] : List _), rfl⟩ hp)).subset (by simp)
      rw [hAllLane l hm1, hAllLane l' hm2]
    · intro pre l hp c' args' hobs
      rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
      · cases hobs
      · cases hobs
        refine ⟨by simp [OpenPublicM6, openPublicStepM6, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17],
          ([] : List _), ([l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] : List _), rfl, fun l' hl' _ => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · cases hobs
      · cases hobs
      · rw [Label.isABI, hobs] at habi; cases habi
  have hNoReuse : NoReuseAfterUnwindM6 log := by
    intro pre l post heq c' args' hobs h hu l' hl' c'' args'' hobs'
    have hp : pre ++ ([l] : List _) <+: log := ⟨post, by simpa [List.append_assoc] using heq.symm⟩
    rcases hsplit pre l hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habi, _⟩
    · cases hobs
    · cases hobs
      have hpost : post = ([l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29] : List _) := by
        have h1 : ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] : List _) ++ l17 :: post =
            ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] : List _) ++
              l17 :: ([l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29] : List _) := heq.symm
        exact (List.cons.inj (List.append_cancel_left h1)).2
      rw [hpost] at hl'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hobs'
      simp [retiredOnUnwindM6, receiverAccessM6, c0, c1] at hu ⊢
      subst hu; intro hm; cases hm
    · cases hobs
    · cases hobs
    · rw [Label.isABI, hobs] at habi; cases habi
  have hBanReuse : ¬ NoReuseAfterUnwindM6 (log ++ ([⟨wAct 14, .enterABI c0 args0⟩] : List _)) := by
    intro hno
    have hforbid := hno ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] : List _) l17
      (([l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29] : List _) ++ ([⟨wAct 14, .enterABI c0 args0⟩] : List _))
      (by simp [log]) c0 args0 rfl (.input 0)
      (by simp [retiredOnUnwindM6, receiverAccessM6, c0])
      ⟨wAct 14, .enterABI c0 args0⟩ (by simp) c0 args0 rfl
    exact hforbid (by simp [retiredOnUnwindM6, receiverAccessM6, c0])
  refine ⟨log, preds, ⟨pub0, cellsUnl2, m6LaneStack (code := m6Code) ([] : List _), 14⟩, m6Code_pinned, hrep, hDisj, hBrack, hNoReuse,
    by simp [log, OpenPublicM6, openPublicStepM6, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29],
    by simp [cellsUnl2, m6SmReleased, StdMutexState.set],
    by simp [cellsUnl2, cellsRem, m6FsAfterRemove],
    hBanReuse⟩

end Layered.Stateful.UnwindWitnessesM6
