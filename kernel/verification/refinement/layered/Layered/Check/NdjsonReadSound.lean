import Layered.Check.NdjsonTrace

/-!
# A Successful Read (`parse.rs:488-603`)

`read` refuses a failed input, runs `read_inner` and passes its result through `transaction_result`. A
successful `read_inner` without a size hint sets deferred submission and dependency recording, runs
`ingest::lines` over the stream, rejects an empty one, and flushes the queued declarations.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- The input `read_inner` flushes: the read's input with deferred submission and dependency recording
off and the job tables of dependency recording cleared (`parse.rs:597-603`). -/
def flushInput (self2 : parse.Input) : parse.Input :=
  { self2 with
      defer_submit := false
      recording_deps := false
      dep_graph :=
        { self2.dep_graph with
            owner := (alloc.vec.Vec.new Std.U32)
            name_to_job := (alloc.vec.Vec.new Std.U32)
            stamp := (alloc.vec.Vec.new Std.U32) }
      dep_todo := (alloc.vec.Vec.new Std.U32)
      expr_param_ok := (alloc.vec.Vec.new Std.U8)
      param_todo := (alloc.vec.Vec.new Std.U32)
      param_marked := (alloc.vec.Vec.new (Std.U32 × Std.U8)) }

/-- A successful `read` without a size hint (`parse.rs:488-603`): the input had not failed and reads an export;
`ingest::lines` accepted the stream from the input with deferred submission and recording `b` on, at least one
line, and the flush of the last input succeeded. -/
theorem read_ok {T0 : Type} {inst : alloc.io.read.Read T0} {inp out : parse.Input} {input : T0}
    (h : parse.Input.read inst inp input none = Result.ok (.Ok (), out)) :
    inp.transaction_failed = false ∧ inp.root = false ∧
    ∃ (doc : json.Document) (b : Bool) (c c₁ c₂ : ReadState),
      json.Document.Insts.CoreDefaultDefault.default = Result.ok doc ∧
      ingest.linesT0read_innerclosure inst inst input (0#u64, { inp with defer_submit := true, recording_deps := b }, doc) =
        Result.ok (.Ok (), c, c₁, c₂) ∧
      c.1 ≠ 0#u64 ∧ parse.Input.flush (flushInput c₁.2.1) = Result.ok (.Ok (), out) := by
  unfold parse.Input.read at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hr
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    have hf : inp.transaction_failed = false := by
      cases hfl : inp.transaction_failed
      · rfl
      · simp only [hfl, ↓reduceIte] at hr
        obtain ⟨_, -, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
    refine ⟨hf, ?_⟩
    simp only at h
    obtain ⟨⟨res, self1⟩, hri, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
    cases res with
    | Err e =>
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
      · simp only [↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok v =>
      cases v
      have hb0' : b0 = false := by
        simpa [core.result.Result.is_err] using (Result.ok_injective hb0).symm
      subst hb0'
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold parse.Input.read_inner at hri
      obtain ⟨r1, hr1, hri⟩ := bind_eq_ok hri
      unfold parse.Input.ensure_reads at hr1
      cases hroot : inp.root
      · refine ⟨rfl, ?_⟩
        rw [hroot] at hr1
        simp only [Bool.false_eq_true, ↓reduceIte] at hr1
        cases Result.ok_injective hr1
        simp only [bind_ok] at hri
        obtain ⟨doc, hdoc, hri⟩ := bind_eq_ok hri
        obtain ⟨b1, -, hri⟩ := bind_eq_ok hri
        obtain ⟨⟨rr, ⟨lines, i1, d1⟩, ⟨n2, self2, d2⟩, c₂⟩, hl, hri⟩ := bind_eq_ok hri
        simp only [Aeneas.Std.uncurry_apply_pair] at hri
        cases rr with
        | Err e =>
          simp only at hri
          obtain ⟨_, -, hri⟩ := bind_eq_ok hri
          split at hri
          · obtain ⟨self3, -, hri⟩ := bind_eq_ok hri
            obtain ⟨_, -, hri⟩ := bind_eq_ok hri
            obtain ⟨⟨r2, self4⟩, -, hri⟩ := bind_eq_ok hri
            cases r2 with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective hri)).1
            | Ok _ =>
              obtain ⟨⟨r3, self5⟩, -, hri⟩ := bind_eq_ok hri
              cases r3 with
              | Err _ => cases (Prod.mk.inj (Result.ok_injective hri)).1
              | Ok _ => cases (Prod.mk.inj (Result.ok_injective hri)).1
          · cases (Prod.mk.inj (Result.ok_injective hri)).1
        | Ok u =>
          cases u
          dsimp only [Aeneas.Std.uncurry] at hri
          split at hri
          · obtain ⟨_, -, hri⟩ := bind_eq_ok hri
            cases (Prod.mk.inj (Result.ok_injective hri)).1
          · rename_i hc0
            obtain ⟨o, -, hri⟩ := bind_eq_ok hri
            obtain ⟨⟨t, im, im1, im2⟩, hst, hri⟩ := bind_eq_ok hri
            have hst' : (t, im, im1, im2) = (self2.t, self2.names, self2.levels, self2.exprs) := by
              split at hst
              · iterate 37 obtain ⟨_, -, hst⟩ := bind_eq_ok hst
                exact (Result.ok_injective hst).symm
              · exact (Result.ok_injective hst).symm
            obtain ⟨rfl, rfl, rfl, rfl⟩ : t = self2.t ∧ im = self2.names ∧ im1 = self2.levels ∧ im2 = self2.exprs := by
              simpa using hst'
            simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hri
            refine ⟨doc, b1, (lines, i1, d1), (n2, self2, d2), c₂, hdoc, ?_, hc0, hri⟩
            rw [hroot] at hl
            exact hl
      · rw [hroot] at hr1
        simp only [↓reduceIte] at hr1
        obtain ⟨_, -, hr1⟩ := bind_eq_ok hr1
        cases Result.ok_injective hr1
        simp only at hri
        cases (Prod.mk.inj (Result.ok_injective hri)).1

#print axioms read_ok

end Layered.Check
