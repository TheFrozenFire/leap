module

public import LeapRefinement.Fixpoint

/-! Ordered replies to boundary calls in a generated kernel equation. -/

@[expose] public section

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

namespace Leap.Host

/-- Argument and returned value of one instruction, including its mutable outputs. -/
structure Signature where
  Site : Type
  Arg : Site → Type
  Reply : Site → Type

structure ReplyAt (σ : Signature) where
  site : σ.Site
  arg : σ.Arg site
  val : σ.Reply site
  ticket : Nat

abbrev Cursor (σ : Signature) := List (ReplyAt σ)
abbrev Core (σ : Signature) (α : Type) := Cursor σ → Result (α × Cursor σ)

variable {σ : Signature} {α β : Type}

def readAt (k : σ.Site) (a : σ.Arg k) (v : σ.Reply k) (q rest : Cursor σ) : Prop :=
  ∃ ticket, q = ⟨k, a, v, ticket⟩ :: rest

noncomputable def takeReply (k : σ.Site) (a : σ.Arg k) : Core σ (σ.Reply k) := by
  classical
  intro q
  exact match q with
    | [] => .fail .panic
    | r :: rest =>
      if h : r.site = k then
        if h ▸ r.arg = a then .ok (h ▸ r.val, rest) else .fail .panic
      else .fail .panic

theorem takeReply_ok_iff (k : σ.Site) (a : σ.Arg k) (v : σ.Reply k) (q rest : Cursor σ) :
    takeReply k a q = ok (v, rest) ↔ readAt k a v q rest := by
  classical
  cases q with
  | nil => simp [takeReply, readAt]
  | cons r rs =>
    obtain ⟨site, arg, val, ticket⟩ := r
    by_cases h : site = k
    · subst site
      by_cases ha : arg = a
      · subst arg
        simp [takeReply, readAt, and_comm, and_left_comm]
      · simp [takeReply, readAt, ha]
    · simp [takeReply, readAt, h]

def liftCore (f : Result α) : Core σ α := fun q => do
  let x ← f
  ok (x, q)

def pureCore (x : α) : Core σ α := fun q => ok (x, q)

def bindCore (f : Core σ α) (g : α → Core σ β) : Core σ β := fun q => do
  let (x, rest) ← f q
  g x rest

/-- Each consumed reply agrees with the original instruction at its recorded arguments. -/
def Matches (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)) (used : Cursor σ) : Prop :=
  ∀ r ∈ used, call r.site r.arg = ok r.val

/-- Assign invocation tickets in execution order while keeping each site's arguments and reply. -/
def reticket (tickets : Nat → Nat) : Nat → Cursor σ → Cursor σ
  | _, [] => []
  | i, r :: rs => { r with ticket := tickets i } :: reticket tickets (i + 1) rs

theorem matches_reticket (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (tickets : Nat → Nat) (i : Nat) (used : Cursor σ) :
    Matches call (reticket tickets i used) ↔ Matches call used := by
  induction used generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [reticket, Matches, List.forall_mem_cons] at ih ⊢
    rw [ih]

theorem reticket_append (tickets : Nat → Nat) (i : Nat) (xs ys : Cursor σ) :
    reticket tickets i (xs ++ ys) =
      reticket tickets i xs ++ reticket tickets (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [reticket]
  | cons x xs ih => simp [reticket, ih, Nat.add_assoc, Nat.add_comm]

/-- Any returning source path can be replayed with an arbitrary suffix. Conversely,
a returning core consumes a prefix, whose agreement suffices to recover the source result. -/
structure Factors (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (original : Result α) (core : Core σ α) : Prop where
  replay : ∀ x, original = ok x → ∃ used, Matches call used ∧
    ∀ tickets i rest, core (reticket tickets i used ++ rest) = ok (x, rest)
  recover : ∀ q x rest, core q = ok (x, rest) →
    ∃ used, q = used ++ rest ∧ (Matches call used → original = ok x)

variable {call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)}

theorem Factors.liftCore (f : Result α) : Factors call f (liftCore f) where
  replay x hx := ⟨[], by simp [Matches], by simp [reticket, Leap.Host.liftCore, hx, bind_ok]⟩
  recover q x rest h := by
    obtain ⟨v, hv, eq⟩ := bind_eq_ok h
    cases Result.ok_injective eq
    exact ⟨[], rfl, fun _ => hv⟩

theorem Factors.takeReply (k : σ.Site) (a : σ.Arg k) :
    Factors call (call k a) (takeReply k a) where
  replay x hx := by
    refine ⟨[⟨k, a, x, 0⟩], ?_, fun tickets i _ => (takeReply_ok_iff ..).2 ⟨tickets i, rfl⟩⟩
    simpa [Matches] using hx
  recover q x rest h := by
    obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 h
    exact ⟨[⟨k, a, x, t⟩], rfl, fun m => m _ (List.mem_singleton_self _)⟩

theorem Factors.bind {f : Result α} {g : α → Result β} {fc : Core σ α} {gc : α → Core σ β}
    (hf : Factors call f fc) (hg : ∀ x, Factors call (g x) (gc x)) :
    Factors call (f >>= g) (bindCore fc gc) where
  replay y h := by
    obtain ⟨x, hx, hy⟩ := bind_eq_ok h
    obtain ⟨left, ml, hl⟩ := hf.replay x hx
    obtain ⟨right, mr, hr⟩ := (hg x).replay y hy
    refine ⟨left ++ right, ?_, fun tickets i rest => ?_⟩
    · intro r mem
      exact (List.mem_append.mp mem).elim (ml r) (mr r)
    · simp only [reticket_append, List.append_assoc, bindCore, hl, bind_ok]
      exact hr tickets (i + left.length) rest
  recover q y rest h := by
    obtain ⟨⟨x, mid⟩, hx, hy⟩ := bind_eq_ok h
    obtain ⟨left, rfl, hl⟩ := hf.recover q x mid hx
    obtain ⟨right, rfl, hr⟩ := (hg x).recover mid y rest hy
    refine ⟨left ++ right, (List.append_assoc ..).symm, fun m => ?_⟩
    change Std.bind f g = ok y
    rw [hl (fun r mem => m r (List.mem_append_left _ mem)), bind_ok]
    exact hr (fun r mem => m r (List.mem_append_right _ mem))

/-- Paired interpretations of a nonrecursive body. The source projection lets Lean check
the generated bind tree against the extracted declaration by definitional equality. -/
structure Equation (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)) (α : Type) where
  source : Result α
  core : Core σ α
  factors : Factors call source core

/-- A callee implementation indexed by its concrete extracted source expression. -/
structure Implementation (call : (k : σ.Site) → σ.Arg k → Result (σ.Reply k))
    (original : Result α) where
  core : Core σ α
  factors : Factors call original core

def Implementation.lift (f : Result α) : Implementation call f :=
  ⟨liftCore f, .liftCore f⟩

noncomputable def Implementation.read (k : σ.Site) (a : σ.Arg k) : Implementation call (call k a) :=
  ⟨takeReply k a, .takeReply k a⟩

def Implementation.bind {f : Result α} {g : α → Result β} (fc : Implementation call f)
    (gc : ∀ x, Implementation call (g x)) : Implementation call (f >>= g) :=
  ⟨bindCore fc.core (fun x => (gc x).core), fc.factors.bind (fun x => (gc x).factors)⟩

def Implementation.equation {original : Result α} (f : Implementation call original) :
    Equation call α := ⟨original, f.core, f.factors⟩

def Equation.lift (f : Result α) : Equation call α :=
  ⟨f, liftCore f, .liftCore f⟩

noncomputable def Equation.read (k : σ.Site) (a : σ.Arg k) : Equation call (σ.Reply k) :=
  ⟨call k a, takeReply k a, .takeReply k a⟩

instance : Monad (Equation call) where
  pure x := .lift (ok x)
  bind f g := ⟨f.source >>= fun x => (g x).source,
    bindCore f.core (fun x => (g x).core), f.factors.bind (fun x => (g x).factors)⟩

instance : MonadLift Result (Equation call) := ⟨Equation.lift⟩

end Leap.Host
