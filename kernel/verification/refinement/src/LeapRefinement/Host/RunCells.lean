module

public import LeapRefinement.Host.RunDraws

/-!
# Mutex cells along a run

The `std::sync::Mutex` cell counter never decreases along a run on a well-behaved host, so every `Mutex::new` a run
returns names a cell no earlier `Mutex::new` returned. In particular the result receivers of two checking-pool
handles (`Handle(Mutex::new(receiver))`) are distinct cells.
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

private theorem siteEffect_mutexNext_le {p : Nat} {owner : Activation p} {tls : ThreadLocal p} {pos : Nat}
    {s t : CellState p} {r : ReplyAt Generated.signature} {preds : List Nat}
    (heff : SiteEffect owner tls pos s r t preds) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨site, arg, val, tk⟩ := r
  cases site with
  | localKeyGet | atomicBoolLoad | exclusive _ | vecCapacity _ | hintTailCapacity | cacheCapacity
  | onceLockNew _ _ | onceLockGetOrInit _ _ | channelNew _ =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
  | atomicUpdate | mappedAligned | storeSize | decodedBytes _
  | arcStrongCount _ | arcPtrEqImage
  | catchWorker_parse_worker_entry_0 | catchWorker_parse_worker_entry_1
  | catchWorker_parse_Input_recheck_0 =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | onceLockGetMut _ | onceLockGetMutBack _ | onceLockTake _ =>
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.2.1).symm
  | mutexNew m =>
    cases m with
    | idle | staging =>
      have ht := congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1
      dsimp only at ht
      split at ht
      · exact Nat.le_of_eq ht.symm
      · exact Nat.le_of_eq ht.symm
    | residents _ | claimQueue | handle =>
      have ht := congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1
      dsimp only [StdMutexState.alloc, StdMutexState.set] at ht
      omega
  | mutexLock _ =>
    obtain ⟨_, _, _, _, -, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | mutexUnlock _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | mutexIntoInner =>
    obtain ⟨_, -, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | send _ =>
    obtain ⟨tx, v⟩ := arg
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | recv _ =>
    obtain ⟨_, _, -, -, ht⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | senderClone _ =>
    obtain ⟨_, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | spawn =>
    obtain ⟨_, _⟩ := arg
    cases val with
    | Ok _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
    | Err _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | processId | fileOpen | fileSyncAll | fsRename | removeFile
  | bufNew | bufWriteAll | bufFlush | bufSeek | bufStreamPosition | bufIntoInner =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm

/-- No row lowers the mutex cell counter. -/
theorem cellEffect_mutexNext_le {A : ABI} {p : Nat} {pos : Nat} {s t : CellState p} {l : Label A p}
    {preds : List Nat} (heff : CellEffect s l pos t preds) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | envFile _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | returnSite _ =>
    obtain ⟨_, -, heff⟩ := heff
    exact siteEffect_mutexNext_le heff
  | worker _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | pushScope _ _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | popScope _ | flagWrite _ _ =>
    obtain ⟨_, -, _, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | poll f _ _ =>
    obtain ⟨_, -, heff⟩ := heff
    cases f with
    | allocated _ => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.2.1).symm
    | never => exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) heff.1).symm
  | dropPublic _ | enterABI _ _ | leaveABI _ _ _ _ | beginSite _ _ _ | draw _ _ _ | leaveThread _
  | beginStagedDrop _ _ | endStagedDrop _ _ | leaveUnwoundSite _ _ _ | leaveUnwoundABI _ _ | leaveUnwoundThread _ =>
    obtain ⟨_, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | enterThread _ | onceLockInit _ _ _ _ _ =>
    obtain ⟨_, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | dropBuffer _ _ =>
    obtain ⟨_, -, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm
  | unwindMutex _ _ _ =>
    obtain ⟨_, -, _, _, -, -, ht, -⟩ := heff
    exact Nat.le_of_eq (congrArg (fun c : CellState p => c.stdMutexes.nextId) ht).symm

/-- No reference row lowers the mutex cell counter. -/
theorem RefStep.mutexNext_le {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {l : Label A p} (h : RefStep atom pos s l t) : s.stdMutexes.nextId ≤ t.stdMutexes.nextId := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  split at heff
  · rw [heff.2.2.2.1]
  · exact cellEffect_mutexNext_le heff

/-- A pool handle's `Mutex::new` takes the counter's cell and advances the counter. -/
theorem RefStep.mutexNew_handle {A : ABI} {p : Nat} {atom : AtomicExecution p} {pos : Nat} {s t : CellState p}
    {act : Activation p} {a : Arg (.mutexNew .handle)} {m : Reply (.mutexNew .handle)} {tk : Nat}
    (h : RefStep atom pos s (⟨act, .returnSite ⟨.mutexNew .handle, a, m, tk⟩⟩ : Label A p) t) :
    m.cell = s.stdMutexes.nextId ∧ t.stdMutexes.nextId = s.stdMutexes.nextId + 1 := by
  obtain ⟨-, ⟨preds, heff, -⟩, -⟩ := h
  rw [ite_eq_right (by simp [Label.group, Site.group])] at heff
  obtain ⟨tls, -, heff⟩ := heff
  unfold SiteEffect at heff
  obtain ⟨hm, ht, -⟩ := heff
  refine ⟨by rw [hm], ?_⟩
  have := congrArg (fun c : CellState p => c.stdMutexes.nextId) ht
  simpa [StdMutexState.alloc, StdMutexState.set] using this

variable {b : BuildIdentity} {H : Host sessionABI}

/-- The mutex cell counter never decreases along a run on a well-behaved host. -/
theorem Run.mutexNext_mono (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.log.length) :
    (r.states i).cells.stdMutexes.nextId ≤ (r.states j).cells.stdMutexes.nextId := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (hH.refStep (r.step j (by omega)).cells).mutexNext_le

/-- Two pool handles a run creates at different positions hold different mutex cells. -/
theorem Run.handle_cells_ne (hH : WellBehavedHost H) (r : Run b H) {i j : Nat} (hij : i < j)
    {act₁ act₂ : Activation r.p} {a₁ a₂ : Arg (.mutexNew .handle)} {m₁ m₂ : Reply (.mutexNew .handle)}
    {tk₁ tk₂ : Nat}
    (h₁ : r.log[i]? = some ⟨act₁, .returnSite ⟨.mutexNew .handle, a₁, m₁, tk₁⟩⟩)
    (h₂ : r.log[j]? = some ⟨act₂, .returnSite ⟨.mutexNew .handle, a₂, m₂, tk₂⟩⟩) : m₁.cell ≠ m₂.cell := by
  obtain ⟨hi, hl₁⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hjl, hl₂⟩ := List.getElem?_eq_some_iff.mp h₂
  have s₁ := hH.refStep (r.step i hi).cells
  rw [hl₁] at s₁
  have s₂ := hH.refStep (r.step j hjl).cells
  rw [hl₂] at s₂
  obtain ⟨c₁, n₁⟩ := s₁.mutexNew_handle
  obtain ⟨c₂, -⟩ := s₂.mutexNew_handle
  have mono := r.mutexNext_mono hH (show i + 1 ≤ j by omega) (by omega)
  omega

end Leap.EndStatement
