import Proof.Levels.Comparison

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

open Classical
noncomputable section

/-- Natural readings with universe parameters indexed by their Rust name handles. -/
inductive ValueReads (source : verified_arena.Arena level_ast.Univ) (ρ : U32 → Nat) :
    U32 → Nat → Prop
  | zero {i} : (arenaData source)[i.val]? = some .Zero → ValueReads source ρ i 0
  | param {i p} : (arenaData source)[i.val]? = some (.Param p) → ValueReads source ρ i (ρ p)
  | succ {i j n} : (arenaData source)[i.val]? = some (.Succ j) →
      ValueReads source ρ j n → ValueReads source ρ i (n + 1)
  | max {i j k n m} : (arenaData source)[i.val]? = some (.Max j k) →
      ValueReads source ρ j n → ValueReads source ρ k m → ValueReads source ρ i (max n m)
  | imax {i j k n m} : (arenaData source)[i.val]? = some (.IMax j k) →
      ValueReads source ρ j n → ValueReads source ρ k m →
      ValueReads source ρ i (if m = 0 then 0 else max n m)

theorem ValueReads.functional {source ρ i n m}
    (h : ValueReads source ρ i n) (h' : ValueReads source ρ i m) : n = m := by
  induction h generalizing m <;> cases h' <;> simp_all <;> grind

/-- A structural-name valuation induces a valuation on every readable name handle. -/
noncomputable def nameValue (names : verified_arena.Arena env.NameKey)
    (φ : ConLeche.Name → Nat) (p : U32) : Nat :=
  if h : ∃ n, NameReads names p n then φ (ConLeche.Name.ofLeanName h.choose) else 0

theorem nameValue_read {names φ p n} (h : NameReads names p n) :
    nameValue names φ p = φ (ConLeche.Name.ofLeanName n) := by
  unfold nameValue
  split
  · next hn => rw [h.functional hn.choose_spec]
  · next hn => exact (hn ⟨n, h⟩).elim

/-- Arena readings agree with con-leche at every natural structural-name valuation. -/
theorem LevelReads.value {names source i u} (h : LevelReads names source i u)
    (φ : ConLeche.Name → Nat) :
    ValueReads source (nameValue names φ) i (ConLeche.Level.eval φ u) := by
  induction h with
  | zero hi => exact .zero hi
  | param hi hn => simpa only [ConLeche.Level.eval, nameValue_read hn] using
      (ValueReads.param (ρ := nameValue names φ) hi)
  | succ hi _ ih => exact .succ hi ih
  | max hi _ _ ih ih' => exact .max hi ih ih'
  | imax hi _ _ ih ih' => exact .imax hi ih ih'

/-- The first zero/positive decision made for a universe parameter. -/
def decision : List (U32 × Bool) → U32 → Option Bool
  | [], _ => none
  | (p, b) :: cs, q => if p = q then some b else decision cs q

/-- Positive branches use a fresh natural variable plus one; zero branches use zero. -/
def assignment (cs : List (U32 × Bool)) (ρ : U32 → Nat) (p : U32) : Nat :=
  match decision cs p with
  | none => ρ p
  | some false => 0
  | some true => ρ p + 1

theorem decision_append (cs ds : List (U32 × Bool)) (p : U32) :
    decision (cs ++ ds) p = (decision cs p).or (decision ds p) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => obtain ⟨q, b⟩ := c; simp [decision, ih]; split <;> simp_all

/-- Every assignment lies in the zero branch or in the successor branch of an undecided parameter. -/
theorem assignment_cases {cs p} (hp : decision cs p = none) (ρ : U32 → Nat) :
    (∃ ψ, assignment (cs ++ [(p, false)]) ψ = assignment cs ρ) ∨
      ∃ ψ, assignment (cs ++ [(p, true)]) ψ = assignment cs ρ := by
  by_cases hz : ρ p = 0
  · left
    refine ⟨ρ, ?_⟩
    funext q
    simp only [assignment, decision_append, decision]
    by_cases hq : p = q
    · subst q; simp [hp, hz]
    · simp [hq, Option.or_none]
  · right
    refine ⟨fun q => if q = p then ρ p - 1 else ρ q, ?_⟩
    funext q
    simp only [assignment, decision_append, decision]
    by_cases hq : p = q
    · subst q; simp [hp]; omega
    · have hqp : q ≠ p := Ne.symm hq
      simp [hq, hqp, Option.or_none]


end
end Kernel.Proof.Levels
