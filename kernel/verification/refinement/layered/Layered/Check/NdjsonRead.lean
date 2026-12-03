import Layered.Check.NdjsonInstall

/-!
# Reading an NDJSON Stream (`parse.rs:488-603`)

`read_inner` runs `ingest::lines` over the stream with a closure whose state is the number of the last
line, the input and the JSON scratch document. `ingest::lines` is external; on success it fed the closure
the lines `1, …, k` in order, each accepted, and handed back the last state (`IngestLinesLaw`). So every
invariant the closure's step keeps holds of the input `read_inner` continues with.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- The state of the closure of `read_inner`: the number of the last line, the input and the JSON scratch
document (`Types.lean:3592`). -/
abbrev ReadState := U64 × parse.Input × json.Document

/-- One accepted line of the closure of `read_inner` (`parse.rs:584-604`). -/
def ReadLineStep {T0 : Type} (inst : alloc.io.read.Read T0) (s s' : ReadState)
    (n : U64) : Prop :=
  ∃ (line : Slice U8) (len : Usize)
    (b0 b1 b2 : ReadState → ReadState),
    parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
      inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2)

/-- The closure of `read_inner` accepted the lines `1, …, k` from `s₀` to `s`. -/
inductive LinesRun {T0 : Type} (inst : alloc.io.read.Read T0) (s₀ : ReadState) :
    Nat → ReadState → Prop
  | nil : LinesRun inst s₀ 0 s₀
  | step {k : Nat} {s s' : ReadState} {n : U64} :
      LinesRun inst s₀ k s → n.val = k + 1 → ReadLineStep inst s s' n → LinesRun inst s₀ (k + 1) s'

/-- `ingest::lines` (`ingest.rs:363-397`) on success fed the closure the lines `1, …, k` in order, each
accepted, and hands back the last state: its line number, input and document. -/
def IngestLinesLaw : Prop :=
  ∀ {T0 : Type} (inst : alloc.io.read.Read T0) (input : T0) (s₀ c c₁ c₂ : ReadState),
    ingest.linesT0read_innerclosure inst inst input s₀ = Result.ok (.Ok (), c, c₁, c₂) →
    ∃ k s, LinesRun inst s₀ k s ∧ c.1 = s.1 ∧ c₁.2.1 = s.2.1 ∧ c₂.2.2 = s.2.2

/-- An invariant of the states that every accepted line keeps holds after the run. -/
theorem LinesRun.inv {T0 : Type} {inst : alloc.io.read.Read T0} {s₀ s : ReadState}
    {k : Nat} {P : Nat → ReadState → Prop}
    (hstep : ∀ k s s' n, n.val = k + 1 → P k s → ReadLineStep inst s s' n → P (k + 1) s')
    (h : LinesRun inst s₀ k s) (h₀ : P 0 s₀) : P k s := by
  induction h with
  | nil => exact h₀
  | step _ hn hs ih => exact hstep _ _ _ _ hn ih hs

/-- The state after an accepted line carries its number. -/
theorem ReadLineStep.line_no {T0 : Type} {inst : alloc.io.read.Read T0} {s s' : ReadState}
    {n : U64} (h : ReadLineStep inst s s' n) : s'.1 = n := by
  obtain ⟨line, len, b0, b1, b2, h⟩ := h
  unfold parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
    at h
  obtain ⟨i, i1, d⟩ := s
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨⟨o, i2⟩, -, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases o with
    | some len' =>
      cases Result.ok_injective h
      rfl
    | none =>
      simp only at h
      split at h
      · obtain ⟨o1, -, h⟩ := bind_eq_ok h
        cases o1 with
        | none =>
          simp only at h
          iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          rfl
        | some t =>
          obtain ⟨d1, value, thm, len'⟩ := t
          simp only at h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).2
          rfl
      · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
        iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        rfl
  · iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).2
    rfl

#print axioms ReadLineStep.line_no

end Layered.Check
