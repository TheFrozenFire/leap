import Layered.Stateful.EvalPollSimQuote

/-! # The false-poll simulation as a relation on generated runs

`FalsePollSim own src R q a rest` says of a returning run from `q` to `rest` with value `a`: when the cursor is legal
and every poll the run consumed answered `false`, the source call `src` returns a value related to `a` by `R`. A body is
simulated by stating `MBodySpec spec (FalsePollSim own src R)` of its local body; the combinators below compose the
statement along binds, lifted steps, embedded bodies, group-internal calls and conditionals, splitting the consumed
prefix, the legality of the suffix and the false polls once. Every other reply stays unrestricted. -/

set_option autoImplicit false

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement

/-- A run from `q` to `rest` with value `a` simulates `src` up to `R` on a legal cursor whose consumed polls answered
`false`. -/
def FalsePollSim (own : Option InputId) {α β : Type} (src : Result β) (R : α → β → Prop)
    (q : Cursor pureSignature) (a : α) (rest : Cursor pureSignature) : Prop :=
  AllReplies (LegalReply pureClosures own) q → (∀ u, q = u ++ rest → AllFalsePolls u) →
    ∃ b, src = .ok b ∧ R a b

/-- A bind returns what its continuation returns at the value its first step returns. -/
theorem bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {y : β} (hx : x = .ok a)
    (hf : f a = .ok y) : Aeneas.Std.bind x f = .ok y := by
  rw [hx, bind_ok, hf]

/-- A simulation up to `R` is one up to any weaker relation. -/
theorem FalsePollSim.mono {own : Option InputId} {α β : Type} {src : Result β} {R R' : α → β → Prop}
    {q rest : Cursor pureSignature} {a : α} (h : FalsePollSim own src R q a rest) (hR : ∀ a b, R a b → R' a b) :
    FalsePollSim own src R' q a rest := fun legal hfalse =>
  let ⟨b, hb, hr⟩ := h legal hfalse
  ⟨b, hb, hR a b hr⟩

section Combinators

variable {I : Type} {In Out : I → Type} {spec : ∀ i, In i → Cursor pureSignature → Out i → Cursor pureSignature → Prop}
variable {own : Option InputId}

/-- A sequence simulates the source bind when its first part does and its continuation does at every related
value. The consumed prefix is split at the first part's return. -/
theorem FalsePollSim.bind (hpre : ∀ j x q w mid, spec j x q w mid → ∃ u, q = u ++ mid)
    {α β α' β' : Type} {m : MBody pureSignature I In Out α} {g : α → MBody pureSignature I In Out β}
    {src : Result α'} {k : α' → Result β'} {R : α → α' → Prop} {R' : β → β' → Prop}
    (hm : MBodySpec spec (FalsePollSim own src R) m)
    (hg : ∀ a a', R a a' → MBodySpec spec (FalsePollSim own (k a') R') (g a)) :
    MBodySpec spec (FalsePollSim own (Aeneas.Std.bind src k) R') (m.bind g) := by
  intro callCore hcalls q y rest run legal hfalse
  obtain ⟨a, mid, front, back⟩ := MBody.evalWith_bind_ok run
  have consumed : ∀ j x q w mid, callCore j x q = .ok (w, mid) → ∃ u, q = u ++ mid :=
    fun j x q w mid h => hpre j x q w mid (hcalls j x q w mid h)
  obtain ⟨u₁, pre₁⟩ := member_prefix consumed _ _ front
  have cuts := allFalsePolls_split hfalse ⟨u₁, pre₁⟩ (member_prefix consumed _ _ back)
  obtain ⟨a', hsrc, hR⟩ := hm callCore hcalls q a mid front legal cuts.1
  obtain ⟨b, hk, hR'⟩ := hg a a' hR callCore hcalls mid y rest back (allReplies_suffix (pre₁ ▸ legal)) cuts.2
  exact ⟨b, by rw [hsrc, bind_ok]; exact hk, hR'⟩

/-- A lifted source step is simulated by the same step at a related value. -/
theorem FalsePollSim.lift {α α' : Type} {v : Result α} {v' : Result α'} {R : α → α' → Prop}
    (h : ∀ a, v = .ok a → ∃ a', v' = .ok a' ∧ R a a') :
    MBodySpec spec (FalsePollSim own v' R) (MBody.lift (I := I) (In := In) (Out := Out) v) :=
  (MBodySpec.lift v).mono fun _ a _ ha _ _ => h a ha.1

/-- A lifted source step followed by a continuation: the continuation at the step's value simulates the source. -/
theorem FalsePollSim.lift_bind {α β β' : Type} {v : Result α} {g : α → MBody pureSignature I In Out β}
    {src : Result β'} {R : β → β' → Prop}
    (h : ∀ a, v = .ok a → MBodySpec spec (FalsePollSim own src R) (g a)) :
    MBodySpec spec (FalsePollSim own src R) ((MBody.lift v).bind g) :=
  MBodySpec.lift_bind h

/-- An embedded body simulates the source when its own runs do. -/
theorem FalsePollSim.ofBody {α β : Type} {b : Body pureSignature α} {src : Result β} {R : α → β → Prop}
    (h : ∀ q a rest, b.eval b.entry q = .ok (a, rest) → FalsePollSim own src R q a rest) :
    MBodySpec spec (FalsePollSim own src R) (MBody.ofBody b) :=
  MBodySpec.ofBody h

/-- A group-internal call is simulated by its member's specification. -/
theorem FalsePollSim.call {β : Type} {j : I} {x : In j} {src : Result β} {R : Out j → β → Prop}
    (h : ∀ q w mid, spec j x q w mid → FalsePollSim own src R q w mid) :
    MBodySpec spec (FalsePollSim own src R) (MBody.call j x) :=
  (MBodySpec.call j x).mono h

/-- A conditional is simulated when each branch is. -/
theorem FalsePollSim.dite {β β' : Type} {p : Prop} [Decidable p] {t : p → MBody pureSignature I In Out β}
    {e : ¬p → MBody pureSignature I In Out β} {src : Result β'} {R : β → β' → Prop}
    (ht : ∀ hp, MBodySpec spec (FalsePollSim own src R) (t hp))
    (he : ∀ hp, MBodySpec spec (FalsePollSim own src R) (e hp)) :
    MBodySpec spec (FalsePollSim own src R) (_root_.dite p t e) := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact he hp

/-- A conditional is simulated by the source conditional on the same proposition when each branch is simulated by
the matching source branch. -/
theorem FalsePollSim.ite {β β' : Type} {p : Prop} [Decidable p] {t : p → MBody pureSignature I In Out β}
    {e : ¬p → MBody pureSignature I In Out β} {a b : Result β'} {R : β → β' → Prop}
    (ht : ∀ hp, MBodySpec spec (FalsePollSim own a R) (t hp))
    (he : ∀ hp, MBodySpec spec (FalsePollSim own b R) (e hp)) :
    MBodySpec spec (FalsePollSim own (if p then a else b) R) (_root_.dite p t e) := by
  by_cases hp : p
  · rw [dite_eq_left hp, ite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp, ite_eq_right hp]; exact he hp

end Combinators

section BodyCombinators

variable {own : Option InputId}

/-- A body simulates `src` up to `R` when each of its returning runs does. -/
def BodySim (own : Option InputId) {α β : Type} (b : Body pureSignature α) (src : Result β) (R : α → β → Prop) :
    Prop :=
  CoreSpec (FalsePollSim own src R) (b.eval b.entry)

/-- A sequence of bodies simulates the source bind when its first part does and its continuation does at every
related value. -/
theorem BodySim.bind {α β α' β' : Type} {b : Body pureSignature α} {g : α → Body pureSignature β}
    {src : Result α'} {k : α' → Result β'} {R : α → α' → Prop} {R' : β → β' → Prop}
    (hb : BodySim own b src R) (hg : ∀ a a', R a a' → BodySim own (g a) (k a') R') :
    BodySim own (b.bind g) (Aeneas.Std.bind src k) R' := by
  intro q y rest run legal hfalse
  obtain ⟨a, mid, front, back⟩ := body_bind_ok run
  obtain ⟨u₁, pre₁⟩ := body_prefix _ _ front
  have cuts := allFalsePolls_split hfalse ⟨u₁, pre₁⟩ (body_prefix _ _ back)
  obtain ⟨a', hsrc, hR⟩ := hb q a mid front legal cuts.1
  obtain ⟨c, hk, hR'⟩ := hg a a' hR mid y rest back (allReplies_suffix (pre₁ ▸ legal)) cuts.2
  exact ⟨c, by rw [hsrc, bind_ok]; exact hk, hR'⟩

/-- A lifted source step is simulated by the same step at a related value. -/
theorem BodySim.lift {α α' : Type} {v : Result α} {v' : Result α'} {R : α → α' → Prop}
    (h : ∀ a, v = .ok a → ∃ a', v' = .ok a' ∧ R a a') :
    BodySim own (Body.lift v) v' R := by
  intro q a rest run _ _
  exact h a (body_lift_ok run).1

/-- A lifted source step followed by a continuation: the continuation at the step's value simulates the source. -/
theorem BodySim.lift_bind {α β β' : Type} {v : Result α} {g : α → Body pureSignature β}
    {src : Result β'} {R : β → β' → Prop}
    (h : ∀ a, v = .ok a → BodySim own (g a) src R) :
    BodySim own ((Body.lift v).bind g) src R := by
  intro q y rest run
  obtain ⟨a, hv, back⟩ := body_bind_lift_ok run
  exact h a hv q y rest back

/-- A body whose runs on their exact consumed cursor simulate `src` simulates it on every cursor. -/
theorem BodySim.of_cut {α β : Type} {b : Body pureSignature α} {src : Result β} {R : α → β → Prop}
    (h : ∀ used a, AllReplies (LegalReply pureClosures own) used → b.eval b.entry used = .ok (a, []) →
      AllFalsePolls used → ∃ c, src = .ok c ∧ R a c) :
    BodySim own b src R := by
  intro q a rest run legal hfalse
  obtain ⟨used, hq, legalUsed, exact⟩ := eval_to_consumed b legal run
  exact h used a legalUsed exact (hfalse used hq)

/-- A conditional is simulated when each branch is. -/
theorem BodySim.dite {β β' : Type} {p : Prop} [Decidable p] {t : p → Body pureSignature β}
    {e : ¬p → Body pureSignature β} {src : Result β'} {R : β → β' → Prop}
    (ht : ∀ hp, BodySim own (t hp) src R) (he : ∀ hp, BodySim own (e hp) src R) :
    BodySim own (_root_.dite p t e) src R := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact ht hp
  · rw [dite_eq_right hp]; exact he hp

end BodyCombinators

end Layered.Stateful.EvalPollSim
