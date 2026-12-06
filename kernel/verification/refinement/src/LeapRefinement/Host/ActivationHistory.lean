module

public import LeapRefinement.Host.PublicReplay

/-! Reconstruction of each live frame from the direct binds of its own activation. -/

@[expose] public section

namespace Leap.Host.Occurrence

theorem bindEvents_append {A p} (owner : Activation p) (xs ys : List (Label A p)) :
    bindEvents owner (xs ++ ys) = bindEvents owner xs ++ bindEvents owner ys :=
  List.filterMap_append ..

private theorem noBind_of_ne {A p} {owner : Activation p} {l : Label A p}
    (other : l.activation ≠ owner) : bindEvents owner [l] = [] := by
  simp [bindEvents, other]

private def bracketEvents {A p} (owner : Activation p) (emitter : Activation p)
    (b : Option (Bracket A p)) : List BindEvent :=
  if emitter = owner then
    match b with
    | some (.beginSite t k a) => [.enter t.serial k a]
    | some (.returnSite r) => [.leave r]
    | _ => []
  else []

private theorem singletonEvents {A p} (owner : Activation p) (l : Label A p) :
    bindEvents owner [l] = bracketEvents owner l.activation l.bracket := by
  obtain ⟨act, op⟩ := l
  by_cases same : act = owner <;> cases op <;> simp [same, bindEvents, Label.bracket, bracketEvents]

/-- Every saved frame is on its own lane, has a smaller serial than the frame above it,
and follows precisely the direct bind events recorded for it. -/
inductive StackHistory {A p} {code : CodeTable A} (history : List (Label A p)) (lane : ResourceId p .lane) :
    Nat → List (Saved code p) → Prop where
  | nil {n} : StackHistory history lane n []
  | cons {n frame tail} (onLane : frame.activation.lane = lane)
      (issued : frame.activation.ticket.serial < n) (prefixRun : SuspendedAt frame history)
      (older : StackHistory history lane frame.activation.ticket.serial tail) :
      StackHistory history lane n (frame :: tail)

namespace StackHistory

theorem widen {A p} {code : CodeTable A} {history lane n m} {stack : List (Saved code p)}
    (frames : StackHistory history lane n stack) (le : n ≤ m) : StackHistory history lane m stack := by
  cases frames with
  | nil => exact .nil
  | cons onLane issued prefixRun older => exact .cons onLane (Nat.lt_of_lt_of_le issued le) prefixRun older

theorem skip {A p} {code : CodeTable A} {history lane n} {stack : List (Saved code p)} {l : Label A p}
    (frames : StackHistory history lane n stack)
    (silent : ∀ a : Activation p, a.lane = lane → a.ticket.serial < n → bindEvents a [l] = []) :
    StackHistory (history ++ [l]) lane n stack := by
  induction frames with
  | nil => exact .nil
  | @cons n frame tail onLane issued prefixRun older ih =>
    refine .cons onLane issued ?_ (ih (fun a on lt => silent a on (Nat.lt_trans lt issued)))
    simpa [SuspendedAt, bindEvents_append, silent _ onLane issued] using prefixRun

end StackHistory

/-- Fresh tickets have no earlier binds and every lane's saved stack replays the prefix. -/
structure ActivationHistory {A p} {code : CodeTable A} (history : List (Label A p))
    (s : Activations code p) : Prop where
  fresh : ∀ a : Activation p, s.nextTicket ≤ a.ticket.serial → bindEvents a history = []
  frames : ∀ lane, StackHistory history lane s.nextTicket (s.stack lane)

theorem ActivationHistory.empty {A p} (code : CodeTable A) :
    ActivationHistory [] (Activations.empty (p := p) code) where
  fresh := by intros; rfl
  frames := fun _ => .nil

private theorem shadowed {A p} {code : CodeTable A} {history stack} (l : Label A p)
    (frames : @StackHistory A p code history l.activation.lane l.activation.ticket.serial stack) :
    StackHistory (history ++ [l]) l.activation.lane l.activation.ticket.serial stack :=
  frames.skip fun _ _ lt => noBind_of_ne (fun eq => (Nat.lt_irrefl _ (eq ▸ lt)))

private theorem start_prefix {A p} (code : CodeTable A) (owner : Activation p) (parent)
    (entry : Entry A) {history : List (Label A p)} (empty : bindEvents owner history = []) :
    SuspendedAt (Saved.start code owner parent entry) history := by
  simp only [SuspendedAt, Saved.start, empty]
  exact .stop _

private theorem current_history {A p} {code : CodeTable A} {history n stack op next after}
    (l : Label A p) (br : l.bracket = op)
    (step : BracketStep code l.activation n stack op next after)
    (frames : StackHistory history l.activation.lane n stack)
    (fresh : ∀ a : Activation p, n ≤ a.ticket.serial → bindEvents a history = []) :
    StackHistory (history ++ [l]) l.activation.lane next after := by
  cases step with
  | other => exact frames.skip fun a _ _ => by rw [singletonEvents, br]; simp [bracketEvents]
  | callerDrop | leave => exact .nil
  | enter h =>
    refine .cons rfl (by simp [Saved.start, h]) (start_prefix _ _ _ _ ?_) .nil
    rw [bindEvents_append, fresh _ (by omega), singletonEvents, br]
    simp [bracketEvents]
  | @beginSite ancestor e f g t k arg stack ht call =>
    cases frames with
    | cons _ issued previous older =>
      change l.activation.ticket.serial < n at issued
      let child : Activation p := ⟨l.activation.lane, t⟩
      have different : l.activation ≠ child := fun eq => by
        have := congrArg (fun (a : Activation p) => a.ticket.serial) eq
        change l.activation.ticket.serial = t.serial at this
        omega
      refine .cons rfl (by simp [Saved.start, ht]) (start_prefix _ _ _ _ ?_) (.cons rfl (by simpa [Saved.start, ht] using issued) ?_ (shadowed l older))
      · rw [bindEvents_append, fresh child (by simp [child, ht]), noBind_of_ne different]; rfl
      · unfold SuspendedAt at *
        rw [bindEvents_append, singletonEvents, br]
        simpa [bracketEvents] using previous.append call
  | @returnSite ancestor e f g t k a v child stack done_ resume =>
    cases frames with
    | cons _ childIssued _ parents =>
      cases parents with
      | cons _ parentIssued previous older =>
        refine .cons rfl (Nat.lt_trans parentIssued childIssued) ?_ (shadowed l older)
        unfold SuspendedAt at *
        rw [bindEvents_append, singletonEvents, br]
        simpa [bracketEvents] using previous.append resume
  | draw => exact frames.skip fun a _ _ => by rw [singletonEvents, br]; simp [bracketEvents]

private theorem BracketStep.monotone {A p} {code : CodeTable A} {owner : Activation p}
    {n stack op next after} (step : BracketStep code owner n stack op next after) : n ≤ next := by
  cases step <;> omega

private theorem future_silent {A p} {code : CodeTable A} {history n stack op next after}
    (l : Label A p) (br : l.bracket = op)
    (step : BracketStep code l.activation n stack op next after)
    (frames : StackHistory history l.activation.lane n stack) (a : Activation p)
    (future : next ≤ a.ticket.serial) : bindEvents a [l] = [] := by
  by_cases same : l.activation = a
  · subst a
    rw [singletonEvents, br]
    cases step <;> try simp [bracketEvents]
    · cases frames with
      | cons _ issued _ _ =>
        change l.activation.ticket.serial < n at issued
        omega
    · cases frames with
      | cons _ childIssued _ parents =>
        cases parents with
        | cons _ parentIssued _ _ =>
          exact False.elim ((Nat.not_lt_of_ge future) (Nat.lt_trans parentIssued childIssued))
  · exact noBind_of_ne same

theorem ActivationHistory.step {A p} {code : CodeTable A} {history : List (Label A p)}
    {s t : Activations code p} {l : Label A p} (prev : ActivationHistory history s)
    (step : ActivationStep s l t) : ActivationHistory (history ++ [l]) t where
  fresh a future := by
    rw [bindEvents_append, prev.fresh a (step.current.monotone.trans future),
      future_silent l rfl step.current (prev.frames _) a future]
    rfl
  frames lane := by
    by_cases same : lane = l.activation.lane
    · subst lane
      exact current_history l rfl step.current (prev.frames _) prev.fresh
    · rw [step.otherLanes lane same]
      apply StackHistory.widen _ step.current.monotone
      exact (prev.frames lane).skip fun a on _ =>
        noBind_of_ne fun eq => same (on.symm.trans (congrArg Activation.lane eq).symm)

theorem ActivationReplay.history {A p} {code : CodeTable A} {history labels : List (Label A p)}
    {s t : Activations code p} (run : ActivationReplay s labels t) (prev : ActivationHistory history s) :
    ActivationHistory (history ++ labels) t := by
  induction run generalizing history with
  | nil => simpa using prev
  | cons step _ ih => simpa using ih (prev.step step)

private theorem finish_saved {A p} {code : CodeTable A} {owner : Activation p}
    {parent e f history} {r : e.Return}
    (prev : SuspendedAt (Saved.mk (code := code) owner parent e f) history)
    (done_ : FinishedFrom (code e).body f ((code e).pack r)) :
    FinishedAt code owner e r history := by
  obtain ⟨last, tail, result⟩ := done_
  exact ⟨last, by simpa using prev.append tail, result⟩

theorem ActivationStep.finished_abi {A p} {code : CodeTable A}
    {history} {s t : Activations code p} {owner : Activation p} {c args ret out}
    (step : ActivationStep s ⟨owner, .leaveABI c args ret out⟩ t)
    (prev : ActivationHistory history s) :
    FinishedAt code owner (.abi c args) ⟨ret, out⟩ history := by
  have frames := prev.frames owner.lane
  have one := step.current
  change BracketStep code owner _ _ (some (.leave c args ret out)) _ _ at one
  generalize s.stack owner.lane = stack at one frames
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | leave done_ =>
    cases frames with
    | cons _ _ suspended _ => exact finish_saved suspended done_

theorem ActivationStep.finished_site {A p} {code : CodeTable A}
    {history} {s t : Activations code p} {owner : Activation p} {k args value ticket}
    (step : ActivationStep s ⟨owner, .returnSite ⟨k, args, value, ticket⟩⟩ t)
    (prev : ActivationHistory history s) :
    FinishedAt code ⟨owner.lane, ⟨ticket⟩⟩ (.site k args) value history := by
  have frames := prev.frames owner.lane
  have one := step.current
  change BracketStep code owner _ _ (some (.returnSite ⟨k, args, value, ticket⟩)) _ _ at one
  generalize s.stack owner.lane = stack at one frames
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | returnSite done_ _ =>
    cases frames with
    | cons _ _ suspended _ => exact finish_saved suspended done_

/-- A public return in the replay recovers its completed body on this activation's
projection of the preceding process log, even when other lanes interleave. -/
theorem BoundaryReplay.finished_abi {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t before later} {owner : Activation p} {c args ret out}
    (run : BoundaryReplay ops atom [] s (before ++ ⟨owner, .leaveABI c args ret out⟩ :: later) t)
    (initial : s.activations = Activations.empty code) :
    FinishedAt code owner (.abi c args) ⟨ret, out⟩ before := by
  obtain ⟨_, _, front, step, _⟩ := run.stepAt
  have start : ActivationHistory [] s.activations := initial ▸ ActivationHistory.empty code
  exact step.stack.finished_abi (by simpa using front.activations.history start)

private theorem ActivationStep.enter_fresh {A p} {code : CodeTable A} {s t : Activations code p}
    {owner : Activation p} {c args}
    (step : ActivationStep s ⟨owner, .enterABI c args⟩ t) : owner.ticket.serial = s.nextTicket := by
  have one := step.current
  change BracketStep code owner _ _ (some (.enter c args)) _ _ at one
  generalize s.stack owner.lane = stack at one
  generalize t.nextTicket = next at one
  generalize t.stack owner.lane = after at one
  cases one with
  | enter fresh => exact fresh

/-- The matching public entry starts a fresh ticket. The only binds needed at its exit
therefore come from the slice between the two labels. -/
theorem BoundaryReplay.finished_between {A p} {code : CodeTable A} {ops : PublicOps A p}
    {atom s t prior inner later} {owner : Activation p} {c args ret out}
    (run : BoundaryReplay ops atom [] s
      (prior ++ ⟨owner, .enterABI c args⟩ :: (inner ++ ⟨owner, .leaveABI c args ret out⟩ :: later)) t)
    (initial : s.activations = Activations.empty code) :
    FinishedAt code owner (.abi c args) ⟨ret, out⟩ inner := by
  obtain ⟨_, _, front, enterStep, _⟩ := run.stepAt
  have start : ActivationHistory [] s.activations := initial ▸ ActivationHistory.empty code
  have entered := front.activations.history start
  have empty : bindEvents owner prior = [] := by
    simpa using entered.fresh owner enterStep.stack.enter_fresh.ge
  have done_ := BoundaryReplay.finished_abi (before := prior ++ ⟨owner, .enterABI c args⟩ :: inner)
    (by simpa only [List.append_assoc, List.cons_append] using run) initial
  unfold FinishedAt at done_ ⊢
  rw [bindEvents_append, empty, List.nil_append] at done_
  simpa [bindEvents, List.filterMap_cons] using done_

end Leap.Host.Occurrence
