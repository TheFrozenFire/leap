module

public import LeapRefinement.Host.Runtime

/-! The brackets of public calls and their directly reached instruction sites.
Each instruction return resumes the exact parent continuation that opened it. -/

@[expose] public section

namespace Leap.Host.Occurrence

inductive Bracket (A : ABI) (p : Nat) where
  | callerDrop
  | enter (call : A.Call) (args : A.Args call)
  | leave (call : A.Call) (args : A.Args call) (ret : A.Return call)
      (out : A.Writeback call args ret)
  | beginSite (ticket : ResourceId p .invocation) (site : Generated.Site) (arg : Generated.Arg site)
  | returnSite (reply : ReplyAt Generated.signature)
  | draw (ticket : ResourceId p .invocation) (arg : Generated.Arg DrawSite)

def Label.bracket {A p} (l : Label A p) : Option (Bracket A p) :=
  match l.observation with
  | .dropPublic _ => some .callerDrop
  | .enterABI c a => some (.enter c a)
  | .leaveABI c a r out => some (.leave c a r out)
  | .beginSite t k a => some (.beginSite t k a)
  | .returnSite r => some (.returnSite r)
  | .draw t a _ => some (.draw t a)
  | .worker .. | .pushScope .. | .popScope .. | .bindPool .. | .flagWrite .. | .poll .. => none

def Saved.start {A p} (code : CodeTable A) (owner : Activation p) (parent : Option (Activation p))
    (e : Entry A) : Saved code p :=
  ⟨owner, parent, e, .running (code e).body.entry⟩

def FinishedFrom {α} (b : Body α) (frame : CursorState b.Frame) (value : α) : Prop :=
  ∃ f, BodyPrefix b frame [] (.running f) ∧ b.next f = .done value

/-- This projection tracks the call stack of the selected lane. Cell events
with no bracket have their resource effects checked in the common cell replay. -/
inductive BracketStep {A p} (code : CodeTable A) (owner : Activation p) :
    Nat → List (Saved code p) → Option (Bracket A p) → Nat → List (Saved code p) → Prop where
  | other {n stack} : BracketStep code owner n stack none n stack
  | callerDrop {n} : BracketStep code owner n [] (some .callerDrop) n []
  | enter {n c a} (fresh : owner.ticket.serial = n) :
      BracketStep code owner n [] (some (.enter c a)) (n+1)
        [Saved.start code owner none (.abi c a)]
  | leave {n c a r out f}
      (done_ : FinishedFrom (code (.abi c a)).body f ((code (.abi c a)).pack ⟨r,out⟩)) :
      BracketStep code owner n [⟨owner, none, .abi c a, f⟩] (some (.leave c a r out)) n []
  | beginSite {n ancestor e f g t k a stack} (fresh : t.serial = n)
      (call : BodyPrefix (code e).body f [.enter t.serial k a] (.waiting g t.serial)) :
      BracketStep code owner n (⟨owner, ancestor, e, f⟩ :: stack) (some (.beginSite t k a))
        (n+1) (Saved.start code ⟨owner.lane,t⟩ (some owner) (.site k a) ::
          ⟨owner, ancestor, e, .waiting g t.serial⟩ :: stack)
  | returnSite {n ancestor e f g t k a v child stack}
      (done_ : FinishedFrom (code (.site k a)).body child ((code (.site k a)).pack v))
      (resume : BodyPrefix (code e).body (.waiting f t.serial) [.leave ⟨k,a,v,t.serial⟩] g) :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site k a, child⟩ ::
        ⟨owner, ancestor, e, .waiting f t.serial⟩ :: stack) (some (.returnSite ⟨k,a,v,t.serial⟩))
        n (⟨owner, ancestor, e, g⟩ :: stack)
  | draw {n t a f stack} :
      BracketStep code owner n (⟨⟨owner.lane,t⟩, some owner, .site DrawSite a, f⟩ :: stack)
        (some (.draw t a)) n (⟨⟨owner.lane,t⟩, some owner, .site DrawSite a, f⟩ :: stack)

theorem BracketStep.monotone {A p} {code : CodeTable A} {owner : Activation p}
    {n stack op next after} (step : BracketStep code owner n stack op next after) : n ≤ next := by
  cases step <;> omega

structure Activations {A : ABI} (code : CodeTable A) (p : Nat) where
  stack : ResourceId p .lane → List (Saved code p)
  nextTicket : Nat

def Resources.activations {A p} {code : CodeTable A} (r : Resources code p) : Activations code p :=
  ⟨r.stack, r.nextTicket⟩

def Activations.empty {A p} (code : CodeTable A) : Activations code p := ⟨fun _ => [], 0⟩

structure ActivationStep {A p} {code : CodeTable A}
    (s : Activations code p) (l : Label A p) (t : Activations code p) : Prop where
  current : BracketStep code l.activation s.nextTicket (s.stack l.activation.lane)
    l.bracket t.nextTicket (t.stack l.activation.lane)
  otherLanes : ∀ lane, lane ≠ l.activation.lane → t.stack lane = s.stack lane

inductive ActivationReplay {A p} {code : CodeTable A} :
    Activations code p → List (Label A p) → Activations code p → Prop where
  | nil (s) : ActivationReplay s [] s
  | cons {s l t ls u} : ActivationStep s l t → ActivationReplay t ls u →
      ActivationReplay s (l :: ls) u

/-- A logged checkpoint linearization occurs inside its own live typed call.
The draw component separately checks the actual static, successor and later return. -/
theorem ActivationStep.draw_is_live {A p} {code : CodeTable A}
    {s t : Activations code p} {owner : Activation p} {ticket arg reply}
    (h : ActivationStep s ⟨owner, .draw ticket arg reply⟩ t) :
    ∃ f stack, s.stack owner.lane =
      ⟨⟨owner.lane,ticket⟩, some owner, .site DrawSite arg, f⟩ :: stack := by
  have step := h.current
  change BracketStep code owner _ _ (some (.draw ticket arg)) _ _ at step
  generalize eq : s.stack owner.lane = stack at step
  generalize t.nextTicket = next at step
  generalize t.stack owner.lane = after at step
  cases step
  exact ⟨_, _, rfl⟩

end Leap.Host.Occurrence
