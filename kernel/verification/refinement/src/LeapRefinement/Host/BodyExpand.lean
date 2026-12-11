module

public import LeapRefinement.Host.BodyComposition

/-! Expansion of a body's reads into operation bodies over another signature (`stateful-layer-plan.md` §4.1): at a read, the caller's continuation is saved, the chosen operation's body runs, and the
caller resumes with its returned value; intermediate frames and terminal controls are preserved. A returning run of
the expansion splits into a returning run of the body over a coarse cursor whose replies are the operations'
returning sub-runs, and recovery composes. -/

@[expose] public section

namespace Leap.Host.Occurrence

open Aeneas Aeneas.Std Result Leap.Refinement.Fixpoint

variable {σ τ : Signature} {R : Type}

/-- The frames of an expanded body: the caller's own frame, or an operation in progress with the caller's saved
continuation. -/
inductive ExpandFrame (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)) : Type where
  | caller (f : b.Frame)
  | inOp (k : σ.Site) (a : σ.Arg k) (resume : σ.Reply k → b.Frame) (g : (op k a).Frame)

/-- Interpret each read of `b` by the body `op k a`. An operation that fails, unwinds or aborts ends the expanded
run there, dropping the caller's continuation; a caught unwind is an operation whose own body handles it (as each
catch site's operation does). -/
def Body.expand (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)) : Body τ R where
  Frame := ExpandFrame b op
  entry := .caller b.entry
  next
    | .caller f =>
      match b.next f with
      | .reduce f' => .reduce (.caller f')
      | .read k a resume => .reduce (.inOp k a resume (op k a).entry)
      | .done v => .done v
      | .fail e => .fail e
      | .diverge => .diverge
      | .unwind e => .unwind e
      | .abort e => .abort e
    | .inOp k a resume g =>
      match (op k a).next g with
      | .reduce g' => .reduce (.inOp k a resume g')
      | .read k' a' resume' => .read k' a' fun r => .inOp k a resume (resume' r)
      | .done v => .reduce (.caller (resume v))
      | .fail e => .fail e
      | .diverge => .diverge
      | .unwind e => .unwind e
      | .abort e => .abort e

/-- A coarse cursor `cs` of `b`'s reads is realized on the fine cursor from `q` to `rest`: each coarse reply is the
value of a returning run of its operation, the runs consuming consecutive segments. -/
inductive RealizedBy (op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)) :
    Cursor τ → Cursor σ → Cursor τ → Prop where
  | nil (q : Cursor τ) : RealizedBy op q [] q
  | cons {k : σ.Site} {a : σ.Arg k} {v : σ.Reply k} {t : Nat} {q mid rest : Cursor τ} {cs : Cursor σ}
      (run : (op k a).eval (op k a).entry q = ok (v, mid)) (tail : RealizedBy op mid cs rest) :
      RealizedBy op q (⟨k, a, v, t⟩ :: cs) rest

/-- Returning runs of a step function, with their number of non-final steps. -/
private inductive RunsN {F α : Type} {ρ : Signature} (step : F → Core ρ (Sum α F)) :
    F → Cursor ρ → α → Cursor ρ → Nat → Prop where
  | done {f q a rest} (h : step f q = ok (.inl a, rest)) : RunsN step f q a rest 0
  | more {f g q mid a rest n} (h : step f q = ok (.inr g, mid)) (tail : RunsN step g mid a rest n) :
      RunsN step f q a rest (n + 1)

private theorem runsN_of_repeat {F α : Type} {ρ : Signature} (step : F → Core ρ (Sum α F)) :
    ∀ f q a rest, repeatCore step f q = ok (a, rest) → ∃ n, RunsN step f q a rest n := by
  partial_induct repeatCore
  intro loop ih f q a rest run
  obtain ⟨⟨op, mid⟩, h, run⟩ := bind_eq_ok run
  cases op with
  | inl out => cases Result.ok_injective run; exact ⟨0, .done h⟩
  | inr g =>
    obtain ⟨n, tail⟩ := ih g mid a rest run
    exact ⟨n + 1, .more h tail⟩

private theorem repeat_done {F α : Type} {ρ : Signature} {step : F → Core ρ (Sum α F)}
    {f : F} {q rest : Cursor ρ} {a : α}
    (h : step f q = ok (.inl a, rest)) : repeatCore step f q = ok (a, rest) := by
  rw [repeatCore, h, bind_ok]
  rfl

private theorem repeat_more {F α : Type} {ρ : Signature} {step : F → Core ρ (Sum α F)}
    {f g : F} {q mid : Cursor ρ}
    (h : step f q = ok (.inr g, mid)) : repeatCore step f q = repeatCore step g mid := by
  rw [repeatCore, h, bind_ok]
  rfl

private theorem RunsN.repeat {F α : Type} {ρ : Signature} {step : F → Core ρ (Sum α F)}
    {f : F} {q rest : Cursor ρ} {a : α} {n : Nat}
    (run : RunsN step f q a rest n) : repeatCore step f q = ok (a, rest) := by
  induction run with
  | done h => exact repeat_done h
  | more h _ ih => exact (repeat_more h).trans ih

private theorem RunsN.inv {F α : Type} {ρ : Signature} {step : F → Core ρ (Sum α F)}
    {f : F} {q rest : Cursor ρ} {a : α} {n : Nat} (r : RunsN step f q a rest n) :
    (n = 0 ∧ step f q = ok (.inl a, rest)) ∨
      ∃ g mid m, n = m + 1 ∧ step f q = ok (.inr g, mid) ∧ RunsN step g mid a rest m := by
  cases r with
  | done h => exact .inl ⟨rfl, h⟩
  | more h tail => exact .inr ⟨_, _, _, rfl, h, tail⟩

variable {b : Body σ R} {op : (k : σ.Site) → σ.Arg k → Body τ (σ.Reply k)}

/-! #### One step of a body and of its expansion -/

section Steps

variable {ρ : Signature} {α : Type} {c : Body ρ α} {f : c.Frame} {q : Cursor ρ}

private theorem step_reduce {f' : c.Frame} (hn : c.next f = .reduce f') : c.step f q = ok (.inr f', q) := by
  unfold Body.step; rw [hn]; rfl

private theorem step_read {k : ρ.Site} {a : ρ.Arg k} {resume : ρ.Reply k → c.Frame} (hn : c.next f = .read k a resume) :
    c.step f q = bindCore (takeReply k a) (fun v => pureCore (.inr (resume v))) q := by
  unfold Body.step; rw [hn]

private theorem step_done {v : α} (hn : c.next f = .done v) : c.step f q = ok (.inl v, q) := by
  unfold Body.step; rw [hn]; rfl

private theorem step_stuck {p : Sum α c.Frame × Cursor ρ}
    (hn : (∃ e, c.next f = .fail e) ∨ c.next f = .diverge ∨ (∃ e, c.next f = .unwind e) ∨ (∃ e, c.next f = .abort e)) :
    c.step f q ≠ ok p := by
  intro h
  unfold Body.step at h
  rcases hn with ⟨e, hn⟩ | hn | ⟨e, hn⟩ | ⟨e, hn⟩ <;> rw [hn] at h <;> simp at h

end Steps

private theorem expand_next_caller (f : b.Frame) :
    (b.expand op).next (.caller f) =
      match b.next f with
      | .reduce f' => .reduce (.caller f')
      | .read k a resume => .reduce (.inOp k a resume (op k a).entry)
      | .done v => .done v
      | .fail e => .fail e
      | .diverge => .diverge
      | .unwind e => .unwind e
      | .abort e => .abort e := rfl

private theorem expand_next_inOp {k : σ.Site} {a : σ.Arg k} {resume : σ.Reply k → b.Frame} (g : (op k a).Frame) :
    (b.expand op).next (.inOp k a resume g) =
      match (op k a).next g with
      | .reduce g' => .reduce (.inOp k a resume g')
      | .read k' a' resume' => .read k' a' fun r => .inOp k a resume (resume' r)
      | .done v => .reduce (.caller (resume v))
      | .fail e => .fail e
      | .diverge => .diverge
      | .unwind e => .unwind e
      | .abort e => .abort e := rfl

/-- A run of the expansion inside an operation splits into the operation's returning run and the rest of the
expansion's run from the caller's resumed frame, which is shorter. -/
private theorem inOp_split {k : σ.Site} {a : σ.Arg k} {resume : σ.Reply k → b.Frame} :
    ∀ n (g : (op k a).Frame) q out rest,
      RunsN (b.expand op).step (.inOp k a resume g) q out rest n →
      ∃ v mid m, (op k a).eval g q = ok (v, mid) ∧
        RunsN (b.expand op).step (.caller (resume v)) mid out rest m ∧ m < n := by
  intro n
  induction n with
  | zero =>
    intro g q out rest run
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, hm, -, -⟩
    · exfalso
      cases hn : (op k a).next g with
      | reduce g₁ =>
        have e := (step_reduce (c := b.expand op) (f := .inOp k a resume g) (q := q) (f' := .inOp k a resume g₁)
          (by rw [expand_next_inOp, hn])).symm.trans h
        cases (Prod.mk.inj (Result.ok_injective e)).1
      | read k' a' resume' =>
        have e := (step_read (c := b.expand op) (f := .inOp k a resume g) (q := q) (resume := fun r => .inOp k a resume (resume' r))
          (by rw [expand_next_inOp, hn])).symm.trans h
        obtain ⟨_, _, e⟩ := bind_eq_ok e
        cases (Prod.mk.inj (Result.ok_injective e)).1
      | done v =>
        have e := (step_reduce (c := b.expand op) (f := .inOp k a resume g) (q := q) (f' := .caller (resume v))
          (by rw [expand_next_inOp, hn])).symm.trans h
        cases (Prod.mk.inj (Result.ok_injective e)).1
      | fail e => exact step_stuck (.inl ⟨e, by rw [expand_next_inOp, hn]⟩) h
      | diverge => exact step_stuck (.inr (.inl (by rw [expand_next_inOp, hn]))) h
      | unwind e => exact step_stuck (.inr (.inr (.inl ⟨e, by rw [expand_next_inOp, hn]⟩))) h
      | abort e => exact step_stuck (.inr (.inr (.inr ⟨e, by rw [expand_next_inOp, hn]⟩))) h
    · omega
  | succ n ih =>
    intro g q out rest run
    rcases run.inv with ⟨hm, -⟩ | ⟨g', mid, m, hm, h, tail⟩
    · omega
    obtain rfl : m = n := by omega
    cases hn : (op k a).next g with
    | reduce g₁ =>
      have e := (step_reduce (c := b.expand op) (f := .inOp k a resume g) (q := q) (f' := .inOp k a resume g₁)
        (by rw [expand_next_inOp, hn])).symm.trans h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective e)
      cases Sum.inr.inj e1; subst e2
      obtain ⟨v, mid', m, hrun, tail', hlt⟩ := ih g₁ q out rest tail
      refine ⟨v, mid', m, ?_, tail', by omega⟩
      unfold Body.eval at hrun ⊢
      exact (repeat_more (step_reduce hn)).trans hrun
    | read k' a' resume' =>
      have e := (step_read (c := b.expand op) (f := .inOp k a resume g) (q := q) (resume := fun r => .inOp k a resume (resume' r))
        (by rw [expand_next_inOp, hn])).symm.trans h
      obtain ⟨⟨r, mid₀⟩, hr, e⟩ := bind_eq_ok e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective e)
      cases Sum.inr.inj e1; subst e2
      obtain ⟨v, mid', m, hrun, tail', hlt⟩ := ih _ _ out rest tail
      refine ⟨v, mid', m, ?_, tail', by omega⟩
      unfold Body.eval at hrun ⊢
      refine (repeat_more ?_).trans hrun
      rw [step_read hn]
      unfold bindCore
      rw [hr, bind_ok]
      rfl
    | done v =>
      have e := (step_reduce (c := b.expand op) (f := .inOp k a resume g) (q := q) (f' := .caller (resume v))
        (by rw [expand_next_inOp, hn])).symm.trans h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective e)
      cases Sum.inr.inj e1; subst e2
      refine ⟨v, q, m, ?_, tail, by omega⟩
      unfold Body.eval
      exact repeat_done (step_done hn)
    | fail e => exact absurd h (step_stuck (.inl ⟨e, by rw [expand_next_inOp, hn]⟩))
    | diverge => exact absurd h (step_stuck (.inr (.inl (by rw [expand_next_inOp, hn]))))
    | unwind e => exact absurd h (step_stuck (.inr (.inr (.inl ⟨e, by rw [expand_next_inOp, hn]⟩))))
    | abort e => exact absurd h (step_stuck (.inr (.inr (.inr ⟨e, by rw [expand_next_inOp, hn]⟩))))

/-- A returning run of the expansion from a caller frame is a returning run of the caller over a coarse cursor that
the operations' sub-runs realize. -/
private theorem caller_split :
    ∀ n (f : b.Frame) q out rest, RunsN (b.expand op).step (.caller f) q out rest n →
      ∃ cs, b.eval f cs = ok (out, []) ∧ RealizedBy op q cs rest := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro f q out rest run
  have stuck : ∀ {p}, ((∃ e, b.next f = .fail e) ∨ b.next f = .diverge ∨ (∃ e, b.next f = .unwind e) ∨
      (∃ e, b.next f = .abort e)) → (b.expand op).step (.caller f) q ≠ ok p := by
    intro p hs
    apply step_stuck (c := b.expand op) (f := .caller f)
    rcases hs with ⟨e, hn⟩ | hn | ⟨e, hn⟩ | ⟨e, hn⟩
    · exact .inl ⟨e, by rw [expand_next_caller, hn]⟩
    · exact .inr (.inl (by rw [expand_next_caller, hn]))
    · exact .inr (.inr (.inl ⟨e, by rw [expand_next_caller, hn]⟩))
    · exact .inr (.inr (.inr ⟨e, by rw [expand_next_caller, hn]⟩))
  cases hn : b.next f with
  | reduce f' =>
    have hs := step_reduce (c := b.expand op) (f := .caller f) (q := q) (f' := .caller f') (by rw [expand_next_caller, hn])
    rcases run.inv with ⟨-, h⟩ | ⟨g, mid, m, rfl, h, tail⟩
    · cases (Prod.mk.inj (Result.ok_injective (hs.symm.trans h))).1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective (hs.symm.trans h))
    cases Sum.inr.inj e1; subst e2
    obtain ⟨cs, hcs, hreal⟩ := ih m (by omega) f' q out rest tail
    exact ⟨cs, (repeat_more (step_reduce hn)).trans hcs, hreal⟩
  | read k a resume =>
    have hs := step_reduce (c := b.expand op) (f := .caller f) (q := q) (f' := .inOp k a resume (op k a).entry)
      (by rw [expand_next_caller, hn])
    rcases run.inv with ⟨-, h⟩ | ⟨g, mid, m, rfl, h, tail⟩
    · cases (Prod.mk.inj (Result.ok_injective (hs.symm.trans h))).1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective (hs.symm.trans h))
    cases Sum.inr.inj e1; subst e2
    obtain ⟨v, mid', m', hrun, tail', hlt⟩ := inOp_split m _ q out rest tail
    obtain ⟨cs, hcs, hreal⟩ := ih m' (by omega) (resume v) mid' out rest tail'
    refine ⟨⟨k, a, v, 0⟩ :: cs, ?_, .cons hrun hreal⟩
    have read : takeReply (σ := σ) k a (⟨k, a, v, 0⟩ :: cs) = ok (v, cs) :=
      (takeReply_ok_iff ..).2 ⟨0, rfl⟩
    unfold Body.eval at hcs ⊢
    refine (repeat_more ?_).trans hcs
    rw [step_read hn]
    unfold bindCore
    rw [read, bind_ok]
    rfl
  | done v =>
    have hs := step_done (c := b.expand op) (f := .caller f) (q := q) (v := v) (by rw [expand_next_caller, hn])
    rcases run.inv with ⟨-, h⟩ | ⟨g, mid, m, rfl, h, tail⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective (hs.symm.trans h))
      cases Sum.inl.inj e1; subst e2
      exact ⟨[], repeat_done (step_done hn), .nil _⟩
    · cases (Prod.mk.inj (Result.ok_injective (hs.symm.trans h))).1
  | fail e =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (stuck (.inl ⟨e, hn⟩))
  | diverge =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (stuck (.inr (.inl hn)))
  | unwind e =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (stuck (.inr (.inr (.inl ⟨e, hn⟩))))
  | abort e =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (stuck (.inr (.inr (.inr ⟨e, hn⟩))))

/-- The expansion theorem on returning runs: a returning run of `b.expand op` is a returning run of `b` over a coarse
cursor realized by returning runs of the operations on consecutive segments of the fine cursor. -/
theorem Body.expand_split {q rest : Cursor τ} {out : R}
    (h : (b.expand op).eval (b.expand op).entry q = ok (out, rest)) :
    ∃ cs, b.eval b.entry cs = ok (out, []) ∧ RealizedBy op q cs rest := by
  obtain ⟨n, run⟩ := runsN_of_repeat _ _ _ _ _ h
  exact caller_split n b.entry q out rest run

/-- A returning run of an operation inside the expansion resumes the caller with its value. -/
private theorem inOp_lift {k : σ.Site} {a : σ.Arg k} {resume : σ.Reply k → b.Frame} :
    ∀ n (g : (op k a).Frame) q v mid, RunsN (op k a).step g q v mid n →
      repeatCore (b.expand op).step (.inOp k a resume g) q =
        repeatCore (b.expand op).step (.caller (resume v)) mid := by
  intro n
  induction n with
  | zero =>
    intro g q v mid run
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, hm, -, -⟩
    · cases hn : (op k a).next g with
      | reduce g₁ => cases (Prod.mk.inj (Result.ok_injective ((step_reduce hn).symm.trans h))).1
      | read k' a' resume' =>
        obtain ⟨_, _, e⟩ := bind_eq_ok ((step_read hn).symm.trans h)
        cases (Prod.mk.inj (Result.ok_injective e)).1
      | done w =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective ((step_done hn).symm.trans h))
        have e3 := Sum.inl.inj e1
        subst e3; subst e2
        exact repeat_more (step_reduce (c := b.expand op) (f := .inOp k a resume g) (f' := .caller (resume w))
          (by rw [expand_next_inOp, hn]))
      | fail e => exact absurd h (step_stuck (.inl ⟨e, hn⟩))
      | diverge => exact absurd h (step_stuck (.inr (.inl hn)))
      | unwind e => exact absurd h (step_stuck (.inr (.inr (.inl ⟨e, hn⟩))))
      | abort e => exact absurd h (step_stuck (.inr (.inr (.inr ⟨e, hn⟩))))
    · omega
  | succ n ih =>
    intro g q v mid run
    rcases run.inv with ⟨hm, -⟩ | ⟨g', mid', m, hm, h, tail⟩
    · omega
    obtain rfl : m = n := by omega
    cases hn : (op k a).next g with
    | reduce g₁ =>
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective ((step_reduce hn).symm.trans h))
      have e3 := Sum.inr.inj e1
      subst e3; subst e2
      exact (repeat_more (step_reduce (c := b.expand op) (f := .inOp k a resume g) (f' := .inOp k a resume g₁)
        (by rw [expand_next_inOp, hn]))).trans (ih g₁ q v mid tail)
    | read k' a' resume' =>
      obtain ⟨⟨r, mid₀⟩, hr, e⟩ := bind_eq_ok ((step_read hn).symm.trans h)
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective e)
      have e3 := Sum.inr.inj e1
      subst e3; subst e2
      refine (repeat_more ?_).trans (ih _ _ v mid tail)
      rw [step_read (c := b.expand op) (f := .inOp k a resume g) (resume := fun r => .inOp k a resume (resume' r))
        (by rw [expand_next_inOp, hn])]
      unfold bindCore
      rw [hr, bind_ok]
      rfl
    | done w => cases (Prod.mk.inj (Result.ok_injective ((step_done hn).symm.trans h))).1
    | fail e => exact absurd h (step_stuck (.inl ⟨e, hn⟩))
    | diverge => exact absurd h (step_stuck (.inr (.inl hn)))
    | unwind e => exact absurd h (step_stuck (.inr (.inr (.inl ⟨e, hn⟩))))
    | abort e => exact absurd h (step_stuck (.inr (.inr (.inr ⟨e, hn⟩))))

/-- The converse of `caller_split`: a returning run of the caller over a realized coarse cursor is a returning run
of the expansion. -/
private theorem caller_join :
    ∀ n (f : b.Frame) (cs : Cursor σ) out, RunsN b.step f cs out [] n →
      ∀ q rest, RealizedBy op q cs rest → repeatCore (b.expand op).step (.caller f) q = ok (out, rest) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro f cs out run q rest hreal
  cases hn : b.next f with
  | reduce f' =>
    rcases run.inv with ⟨-, h⟩ | ⟨g, mid, m, rfl, h, tail⟩
    · cases (Prod.mk.inj (Result.ok_injective ((step_reduce hn).symm.trans h))).1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective ((step_reduce hn).symm.trans h))
    have e3 := Sum.inr.inj e1
    subst e3; subst e2
    exact (repeat_more (step_reduce (c := b.expand op) (f := .caller f) (f' := .caller f')
      (by rw [expand_next_caller, hn]))).trans (ih m (by omega) f' cs out tail q rest hreal)
  | read k a resume =>
    rcases run.inv with ⟨-, h⟩ | ⟨g, mid, m, rfl, h, tail⟩
    · obtain ⟨_, _, e⟩ := bind_eq_ok ((step_read hn).symm.trans h)
      cases (Prod.mk.inj (Result.ok_injective e)).1
    obtain ⟨⟨v, cs'⟩, hv, e⟩ := bind_eq_ok ((step_read hn).symm.trans h)
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective e)
    have e3 := Sum.inr.inj e1
    subst e3; subst e2
    obtain ⟨t, rfl⟩ := (takeReply_ok_iff ..).1 hv
    cases hreal with
    | cons hop htail =>
      obtain ⟨n₁, opRun⟩ := runsN_of_repeat _ _ _ _ _ hop
      refine (repeat_more (step_reduce (c := b.expand op) (f := .caller f) (f' := .inOp k a resume (op k a).entry)
        (by rw [expand_next_caller, hn]))).trans ?_
      exact (inOp_lift (b := b) (resume := resume) n₁ _ q v _ opRun).trans
        (ih m (by omega) (resume v) cs' out tail _ rest htail)
  | done v =>
    rcases run.inv with ⟨-, h⟩ | ⟨g, mid, m, rfl, h, tail⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective ((step_done hn).symm.trans h))
      have e3 := Sum.inl.inj e1
      subst e3; subst e2
      cases hreal
      exact repeat_done (step_done (c := b.expand op) (f := .caller f) (by rw [expand_next_caller, hn]))
    · cases (Prod.mk.inj (Result.ok_injective ((step_done hn).symm.trans h))).1
  | fail e =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (step_stuck (.inl ⟨e, hn⟩))
  | diverge =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (step_stuck (.inr (.inl hn)))
  | unwind e =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (step_stuck (.inr (.inr (.inl ⟨e, hn⟩))))
  | abort e =>
    rcases run.inv with ⟨-, h⟩ | ⟨_, _, _, -, h, -⟩ <;> exact absurd h (step_stuck (.inr (.inr (.inr ⟨e, hn⟩))))

/-- The expansion theorem's converse on returning runs: a returning run of `b` over a coarse cursor realized by
returning runs of the operations is a returning run of `b.expand op`. -/
theorem Body.expand_join {cs : Cursor σ} {out : R} {q rest : Cursor τ}
    (hb : b.eval b.entry cs = ok (out, [])) (hreal : RealizedBy op q cs rest) :
    (b.expand op).eval (b.expand op).entry q = ok (out, rest) := by
  obtain ⟨n, run⟩ := runsN_of_repeat _ _ _ _ _ hb
  exact caller_join n b.entry cs out run q rest hreal

/-- The fine segment a realized coarse cursor consumed: replies obeying `Q` on it make every coarse reply obey `P`,
when each operation's returning runs do so. -/
theorem RealizedBy.consumed {P : ReplyAt σ → Prop} {Q : ReplyAt τ → Prop}
    (hop : ∀ k a q v mid, (op k a).eval (op k a).entry q = ok (v, mid) →
      ∃ used, q = used ++ mid ∧ (AllReplies Q used → ∀ t, P ⟨k, a, v, t⟩))
    {q rest : Cursor τ} {cs : Cursor σ} (h : RealizedBy op q cs rest) :
    ∃ used, q = used ++ rest ∧ (AllReplies Q used → AllReplies P cs) := by
  induction h with
  | nil q => exact ⟨[], rfl, fun _ r hr => by cases hr⟩
  | @cons k a v t q mid rest cs run tail ih =>
    obtain ⟨u₁, rfl, h₁⟩ := hop k a q v mid run
    obtain ⟨u₂, rfl, h₂⟩ := ih
    refine ⟨u₁ ++ u₂, by rw [List.append_assoc], fun hq r hr => ?_⟩
    have hq₁ : AllReplies Q u₁ := fun r hr => hq r (List.mem_append_left _ hr)
    have hq₂ : AllReplies Q u₂ := fun r hr => hq r (List.mem_append_right _ hr)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h₁ hq₁ t
    · exact h₂ hq₂ r hr

/-- Recovery composes through the expansion: if `b` recovers `original` when its coarse replies obey `P`, and each
operation's returning runs give replies obeying `P` when their fine replies obey `Q`, the expansion recovers
`original` when its fine replies obey `Q`. -/
theorem Body.expand_recovers {P : ReplyAt σ → Prop} {Q : ReplyAt τ → Prop} {original : Result R}
    (hb : RecoversOn P original (b.eval b.entry))
    (hop : ∀ k a q v mid, (op k a).eval (op k a).entry q = ok (v, mid) →
      ∃ used, q = used ++ mid ∧ (AllReplies Q used → ∀ t, P ⟨k, a, v, t⟩)) :
    RecoversOn Q original ((b.expand op).eval (b.expand op).entry) := by
  intro q out rest h
  obtain ⟨cs, hcs, hreal⟩ := Body.expand_split h
  obtain ⟨used, rfl, hcons⟩ := hreal.consumed hop
  obtain ⟨ub, hub, hrec⟩ := hb cs out [] hcs
  rw [List.append_nil] at hub
  subst hub
  exact ⟨used, rfl, fun hq => hrec (hcons hq)⟩

/-- `Recovers` instance: a body recovering its source over the coarse signature, expanded by operations each
recovering the coarse source call over the fine signature, recovers the same source over the fine signature. -/
theorem Body.expand_recovers_source {coarse : (k : σ.Site) → σ.Arg k → Result (σ.Reply k)}
    {fine : (k : τ.Site) → τ.Arg k → Result (τ.Reply k)} {original : Result R}
    (hb : Recovers coarse original (b.eval b.entry))
    (hop : ∀ k a, Recovers fine (coarse k a) ((op k a).eval (op k a).entry)) :
    Recovers fine original ((b.expand op).eval (b.expand op).entry) :=
  Body.expand_recovers hb fun k a q v mid run => by
    obtain ⟨used, hq, h⟩ := hop k a q v mid run
    exact ⟨used, hq, fun m _ => h m⟩

end Leap.Host.Occurrence
