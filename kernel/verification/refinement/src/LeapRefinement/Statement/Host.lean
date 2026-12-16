module

public import LeapRefinement.Host.Occurrence

/-!
# The caller's obligations

What a program that embeds the kernel must respect at the kernel's public boundary, for any ABI: Rust's ownership
discipline on the handles it passes (`Borrowing`) and the pairing of each call's entry with its return
(`ReturnPairing`). Together they are `WellBehavedCaller`.
-/

@[expose] public section

namespace Leap.Statement

open Leap.Host.Occurrence

/-- How a kernel call accesses a caller-owned handle: shared borrow (`&`), exclusive borrow (`&mut`), or move. -/
inductive Use where
  | shared
  | exclusive
  | moved
  deriving DecidableEq

/-- Ownership rules for caller-owned handles in ABI `A`: which handles each call borrows or moves, returns live, or retires if the call unwinds. -/
structure HandleDiscipline (A : ABI) where
  uses : A.Call → List (A.Drop × Use)
  returned : (c : A.Call) → A.Return c → List A.Drop
  /-- Handles whose state is invalidated for subsequent public calls if `c` exits by unwinding
  (for Leap's session ABI: the call's receiver `Input`, never a borrowed `Checkpoint` token). -/
  retiredOnUnwind : A.Call → List A.Drop

variable {A : ABI} {p : Nat}

/-- Public calls entered in `log` that have not yet returned or unwound, paired with their active call frames. -/
def OpenCalls (log : List (Label A p)) : List (Activation p × A.Call) :=
  log.foldl (fun acc l => match l.observation with
    | .enterABI c _ => (l.activation, c) :: acc
    | .leaveABI .. | .leaveUnwoundABI .. => acc.filter fun x => decide (x.1 ≠ l.activation)
    | _ => acc) []

/-- Handle `h` is live after `log`: an earlier return created it and no subsequent caller drop or move has consumed it. -/
def Live (D : HandleDiscipline A) (log : List (Label A p)) (h : A.Drop) : Prop :=
  ∃ pre l post, log = pre ++ l :: post ∧
    (∃ c args ret out, l.observation = .leaveABI c args ret out ∧ h ∈ D.returned c ret) ∧
    ∀ l' ∈ post, l'.observation ≠ .dropPublic h ∧
      ∀ c args, l'.observation = .enterABI c args → (h, Use.moved) ∉ D.uses c

/-- Rust borrowing discipline at the public boundary: at most one open call per thread lane, live handles on entry and drop, and no aliasing with exclusive borrows or moves. -/
def Borrowing (D : HandleDiscipline A) (log : List (Label A p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log → ∀ c args, l.observation = .enterABI c args →
    (∀ act c', (act, c') ∈ OpenCalls pre → act.lane ≠ l.activation.lane) ∧
    ∀ h u, (h, u) ∈ D.uses c → Live D pre h ∧
      ∀ act c', (act, c') ∈ OpenCalls pre → ∀ u', (h, u') ∈ D.uses c' → u = .shared ∧ u' = .shared) ∧
  (∀ pre l, pre ++ [l] <+: log → ∀ h, l.observation = .dropPublic h →
    Live D pre h ∧ ∀ act c', (act, c') ∈ OpenCalls pre → ∀ u, (h, u) ∉ D.uses c')

/-- Every normal or unwinding exit closes a matching open call on the same thread lane with no intervening public boundary event for that invocation. -/
def ReturnPairing (log : List (Label A p)) : Prop :=
  (∀ pre l, pre ++ [l] <+: log → ∀ c args ret out, l.observation = .leaveABI c args ret out →
    (l.activation, c) ∈ OpenCalls pre ∧
    ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
      ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false) ∧
  (∀ pre l, pre ++ [l] <+: log → l.isABI = true →
    ∀ pre' l', pre' ++ [l'] <+: pre → l'.activation.ticket = l.activation.ticket →
      l'.activation.lane = l.activation.lane) ∧
  (∀ pre l, pre ++ [l] <+: log → ∀ c args, l.observation = .leaveUnwoundABI c args →
    (l.activation, c) ∈ OpenCalls pre ∧
    ∃ prior inner, pre = prior ++ ⟨l.activation, .enterABI c args⟩ :: inner ∧
      ∀ l' ∈ inner, l'.activation = l.activation → l'.isABI = false)

/-- Any handle retired by an unwinding call (such as the affected kernel state) is never passed to a later public call. -/
def NoReuseAfterUnwind (D : HandleDiscipline A) (log : List (Label A p)) : Prop :=
  ∀ pre l post, log = pre ++ l :: post →
    ∀ c args, l.observation = .leaveUnwoundABI c args →
      ∀ h ∈ D.retiredOnUnwind c,
        ∀ l' ∈ post,
          ∀ c' args', l'.observation = .enterABI c' args' → ∀ u', (h, u') ∉ D.uses c'

/-- Caller discipline required by the session theorem: Rust borrowing rules, matched call-return pairing per lane, and no reuse of handles retired on unwind. -/
def WellBehavedCaller (D : HandleDiscipline A) (log : List (Label A p)) : Prop :=
  Borrowing D log ∧ ReturnPairing log ∧ NoReuseAfterUnwind D log

end Leap.Statement
