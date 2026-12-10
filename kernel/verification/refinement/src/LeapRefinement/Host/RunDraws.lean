module

public import LeapRefinement.Host.WellBehaved

/-!
# Draw order along a run

Facts about where a run's checkpoint draws lie in its log, for the refinement of a run into simple-host steps:
every activation on a stack and every parent it names has a ticket below the ticket counter (`TicketsBelow`), so a
draw a public call makes is linearized after that call's entry (`Run.linearize_after_enter`).
-/

@[expose] public section
noncomputable section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

/-- Every saved activation, and every parent one names, was issued before the ticket counter. -/
def TicketsBelow {A : ABI} {p : Nat} {code : CodeTable A} (a : Activations code p) : Prop :=
  ∀ lane sv, sv ∈ a.stack lane →
    sv.activation.ticket.serial < a.nextTicket ∧ ∀ par, sv.parent = some par → par.ticket.serial < a.nextTicket

theorem ticketsBelow_empty {A : ABI} {p : Nat} (code : CodeTable A) :
    TicketsBelow (Activations.empty code (p := p)) := by
  intro _ _ h
  cases h

/-- One stack step keeps every ticket below the counter. -/
theorem _root_.Leap.Host.Occurrence.ActivationStep.ticketsBelow {A : ABI} {p : Nat} {code : CodeTable A} {s t : Activations code p}
    {l : Label A p} (h : ActivationStep s l t) (hs : TicketsBelow s) : TicketsBelow t := by
  have mono : s.nextTicket ≤ t.nextTicket := h.current.monotone
  intro lane sv hsv
  by_cases hl : lane = l.activation.lane
  · subst hl
    have step := h.current
    have old : ∀ x ∈ s.stack l.activation.lane,
        x.activation.ticket.serial < t.nextTicket ∧ ∀ par, x.parent = some par → par.ticket.serial < t.nextTicket :=
      fun x hx => ⟨Nat.lt_of_lt_of_le (hs _ x hx).1 mono, fun par hp => Nat.lt_of_lt_of_le ((hs _ x hx).2 par hp) mono⟩
    generalize s.stack l.activation.lane = before at step old
    generalize t.stack l.activation.lane = after at step hsv
    generalize s.nextTicket = n at step mono
    generalize t.nextTicket = m at step mono old ⊢
    generalize l.bracket = br at step
    cases step with
    | other => exact old sv hsv
    | callerDrop => cases hsv
    | enter fresh =>
      simp only [List.mem_singleton] at hsv
      subst hsv
      exact ⟨by simp [Saved.start]; omega, by simp [Saved.start]⟩
    | leave => cases hsv
    | beginSite _ fresh _ =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · refine ⟨by simp [Saved.start]; omega, ?_⟩
        intro par hp
        simp only [Saved.start, Option.some.injEq] at hp
        subst hp
        exact (old _ (List.mem_cons_self ..)).1
      · rcases List.mem_cons.mp hsv with rfl | hsv
        · have h := old _ (List.mem_cons_self ..)
          exact h
        · exact old sv (List.mem_cons_of_mem _ hsv)
    | returnSite =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact h
      · exact old sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsv))
    | returnCatchErr =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact h
      · exact old sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsv))
    | returnOnceLockGetOrInit =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact h
      · exact old sv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsv))
    | draw =>
      rcases List.mem_cons.mp hsv with rfl | hsv
      · have h := old _ (List.mem_cons_self ..)
        exact h
      · exact old sv (List.mem_cons_of_mem _ hsv)
    | onceLockInit => exact old sv hsv
    | enterThread fresh =>
      simp only [List.mem_singleton] at hsv
      subst hsv
      exact ⟨by simp [Saved.start]; omega, by simp [Saved.start]⟩
    | leaveThread => cases hsv
  · rw [h.otherLanes lane hl] at hsv
    exact ⟨Nat.lt_of_lt_of_le (hs _ sv hsv).1 mono, fun par hp => Nat.lt_of_lt_of_le ((hs _ sv hsv).2 par hp) mono⟩

variable {b : BuildIdentity} {H : Host sessionABI}

/-- Every state of a run keeps its tickets below the counter. -/
theorem Run.ticketsBelow (r : Run b H) : ∀ j, j ≤ r.log.length → TicketsBelow (r.states j).activations := by
  intro j hj
  induction j with
  | zero =>
    rw [r.start.act]
    exact ticketsBelow_empty _
  | succ j ih =>
    exact (r.step j (by omega)).stack.ticketsBelow (ih (by omega))

/-- The ticket counter never decreases along a run. -/
theorem Run.nextTicket_mono (r : Run b H) {i j : Nat} (hij : i ≤ j) (hj : j ≤ r.log.length) :
    (r.states i).activations.nextTicket ≤ (r.states j).activations.nextTicket := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    exact Nat.le_trans (ih (by omega)) (r.step j (by omega)).stack.current.monotone

/-- A label whose draw event is a linearization is a `draw` label, and the record names the label's activation. -/
theorem drawEvent_linearize {A : ABI} {p : Nat} {l : Label A p} {rec : DrawRecord p}
    (h : l.drawEvent = some (.linearize rec)) :
    ∃ ticket arg answer, l.observation = .draw ticket arg answer ∧
      rec = ⟨⟨l.activation.lane, l.activation.ticket, ticket, arg⟩, answer⟩ := by
  obtain ⟨act, obs⟩ := l
  cases obs with
  | draw ticket arg answer =>
    simp only [Label.drawEvent, Option.some.injEq, DrawEvent.linearize.injEq] at h
    exact ⟨ticket, arg, answer, rfl, h.symm⟩
  | returnSite r =>
    obtain ⟨site, arg, val, t⟩ := r
    cases site <;> simp [Label.drawEvent] at h
  | _ => simp [Label.drawEvent] at h

/-- A draw linearized for a public call comes after that call's entry: the call's activation is issued at its entry,
and a draw can only name a live activation as its parent. -/
theorem Run.linearize_after_enter (r : Run b H) {e L : Nat} {owner : Activation r.p} {c : Call}
    {args : SessionArgs c} {rec : DrawRecord r.p}
    (he : r.log[e]? = some ⟨owner, .enterABI c args⟩)
    (hL : (r.log.map Label.drawEvent)[L]? = some (some (.linearize rec)))
    (hpar : rec.call.parent = owner.ticket) : e < L := by
  obtain ⟨hle, hlabel⟩ := List.getElem?_eq_some_iff.mp he
  rw [List.getElem?_map] at hL
  obtain ⟨l, hl, hev⟩ := Option.map_eq_some_iff.mp hL
  obtain ⟨hLt, hlL⟩ := List.getElem?_eq_some_iff.mp hl
  obtain ⟨ticket, arg, answer, hobs, rfl⟩ := drawEvent_linearize hev
  -- the parent's ticket is below the counter at the draw
  have live : (r.states L).activations.stack l.activation.lane ≠ [] ∧
      l.activation.ticket.serial < (r.states L).activations.nextTicket := by
    have step := (r.step L hLt).stack
    rw [hlL] at step
    obtain ⟨act, obs⟩ := l
    simp only at hobs
    subst hobs
    obtain ⟨f, stack, hs⟩ := step.draw_is_live
    have below := r.ticketsBelow L (by omega) act.lane _ (by rw [hs]; exact List.mem_cons_self ..)
    exact ⟨by rw [hs]; simp, below.2 act rfl⟩
  -- the call's ticket equals the counter at its entry
  have fresh : owner.ticket.serial = (r.states e).activations.nextTicket := by
    have step := (r.step e hle).stack.current
    rw [hlabel] at step
    simp only [Label.bracket] at step
    generalize (r.states e).activations.stack owner.lane = s₁ at step
    generalize (r.states (e + 1)).activations.stack owner.lane = s₂ at step
    generalize (r.states (e + 1)).activations.nextTicket = n₂ at step
    cases step with
    | enter hf => exact hf
  have hparent : l.activation.ticket = owner.ticket := hpar
  by_contra hnot
  have hLe : L ≤ e := Nat.le_of_not_lt hnot
  have mono := r.nextTicket_mono hLe (by omega)
  rw [hparent] at live
  omega

/-- The activation stacks follow the run's log from any position to its end. -/
theorem Run.activationsFrom (r : Run b H) : ∀ j, j ≤ r.log.length →
    ActivationReplay (r.states j).activations (r.log.drop j) (r.states r.log.length).activations := by
  intro j hj
  induction h : r.log.length - j generalizing j with
  | zero =>
    have hjl : j = r.log.length := by omega
    subst hjl
    rw [List.drop_length]
    exact .nil _
  | succ n ih =>
    have hj' : j < r.log.length := by omega
    rw [List.drop_eq_getElem_cons hj']
    exact .cons (r.step j hj').stack (ih (j + 1) (by omega) (by omega))

/-- The activation stacks follow the whole log. -/
theorem Run.activations (r : Run b H) :
    ActivationReplay (r.states 0).activations r.log (r.states r.log.length).activations := by
  simpa using r.activationsFrom 0 (Nat.zero_le _)

/-- While a call holds input `iid` exclusively, no other public call that uses `iid` enters: the caller's borrowing
discipline. -/
theorem Run.no_enter_while_exclusive (r : Run b H) (hc : r.WellBehavedCaller)
    {owner : Activation r.p} {prior inner later : List (Label sessionABI r.p)}
    {c : Call} {args : SessionArgs c} {ret : CallReturn c} {out : SessionWriteback c args ret} {iid : InputId}
    (hlog : r.log = prior ++ ⟨owner, .enterABI c args⟩ :: (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later))
    (hacc : receiverAccess c = .exclusive iid)
    {l : Label sessionABI r.p} {c' : Call} {args' : SessionArgs c'} (hl : l ∈ inner)
    (hobs : l.observation = .enterABI c' args')
    (hacc' : receiverAccess c' = .exclusive iid ∨ receiverAccess c' = .shared iid) : False := by
  obtain ⟨hdisj, hbr⟩ := wellBehavedCaller_session hc
  have hno := inner_no_owner_abi hbr r.activations hlog
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hl
  have hxsNo : ∀ l' ∈ xs, l'.activation = owner → l'.isABI = false :=
    fun l' hl' => hno l' (List.mem_append_left _ hl')
  have hOwnerIn : (owner, receiverAccess c) ∈ OpenPublic (prior ++ ⟨owner, .enterABI c args⟩ :: xs) := by
    rw [show prior ++ ⟨owner, .enterABI c args⟩ :: xs =
      (prior ++ [⟨owner, .enterABI c args⟩]) ++ xs by simp [List.append_assoc]]
    rw [OpenPublic_append]
    exact openPublic_mem_preserved openPublic_mem_of_enter hxsNo
  have hPref : (prior ++ ⟨owner, .enterABI c args⟩ :: xs) ++ [l] <+: r.log := by
    rw [hlog]
    exact ⟨ys ++ ⟨owner, .leaveABI c args ret out⟩ :: later, by simp [List.append_assoc]⟩
  have hd := hdisj.1 _ l hPref c' args' hobs
  rw [hacc] at hOwnerIn
  rcases hacc' with he | hs
  · rw [he] at hd
    exact (hd.2 owner).1 hOwnerIn
  · rw [hs] at hd
    exact hd.2 owner hOwnerIn

end Leap.EndStatement
