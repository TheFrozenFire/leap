import Layered.Check.NdjsonLines

/-!
# A Successful Read (`parse.rs:488-603`)

`read` refuses a failed input, runs `read_inner` and passes its result through `transaction_result`. A
successful `read_inner` without a size hint sets deferred submission and dependency recording, runs
`ingest::lines` over the stream, rejects an empty one, and flushes the queued declarations.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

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
      expr_param_ok := { len := 0#usize, pages := alloc.vec.Vec.new _ }
      param_todo := (alloc.vec.Vec.new Std.U32)
      param_marked := (alloc.vec.Vec.new (Std.U32 × Std.U8)) }

/-- The dependency-recording mode a read takes (`parse.rs:521-527`): on with no transaction, no queued
job and no checked dependency. -/
def readRecording (inp : parse.Input) : Result Bool :=
  if core.option.Option.is_none inp.transaction then do
    let b2 ← alloc.vec.Vec.is_empty alloc.alloc.Global inp.jobs
    if b2 then node_memo.NodeMemo.is_empty core.marker.CopyBool Bool.Insts.CoreDefaultDefault inp.dependencies
    else Result.ok false
  else Result.ok false

/-- A successful `read` without a size hint (`parse.rs:488-603`): the input had not failed and reads an export;
`ingest::lines` accepted the stream from the input with deferred submission and recording `b` on, at least one
line, and the flush of the last input succeeded. -/
theorem read_ok {T0 : Type} {inst : alloc.io.read.Read T0} {inp out : parse.Input} {input : T0}
    (h : parse.Input.read inst inp input none = Result.ok (.Ok (), out)) :
    inp.transaction_failed = false ∧ inp.root = false ∧
    ∃ (doc : json.Document) (b : Bool) (c c₁ c₂ : ReadState),
      json.Document.Insts.CoreDefaultDefault.default = Result.ok doc ∧ readRecording inp = Result.ok b ∧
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
        obtain ⟨b1, hb1, hri⟩ := bind_eq_ok hri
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
              · unwind hst
                all_goals exact (Result.ok_injective hst).symm
              · exact (Result.ok_injective hst).symm
            obtain ⟨rfl, rfl, rfl, rfl⟩ : t = self2.t ∧ im = self2.names ∧ im1 = self2.levels ∧ im2 = self2.exprs := by
              simpa using hst'
            simp only [Aeneas.Std.uncurry_apply_pair, node_memo.NodeMemo.Insts.CoreDefaultDefault.default,
              bind_ok, Bool.false_eq_true, ↓reduceIte] at hri
            refine ⟨doc, b1, (lines, i1, d1), (n2, self2, d2), c₂, hdoc, hb1, ?_, hc0, hri⟩
            rw [hroot] at hl
            exact hl
      · rw [hroot] at hr1
        simp only [↓reduceIte] at hr1
        obtain ⟨_, -, hr1⟩ := bind_eq_ok hr1
        cases Result.ok_injective hr1
        simp only at hri
        cases (Prod.mk.inj (Result.ok_injective hri)).1

#print axioms read_ok

/-- **NDJSON read soundness (`read_sound`).** A successful `read` without a size hint, from an input coupled
to the logical target `T₀`, with the read invariant's physical facts (ingest index maps, closed dependency
tables in either recording mode, no open mutual block), moves the logical world by a declaration stream to a
target `T₂` coupled to the read's result, given a trace of the stream's lines with the premises of each line's typed
analogue and the flush as a typed `flush` step. The stream's lines are those `ingest::lines` feeds
(`IngestLinesLaw`). -/
theorem read_sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    (streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)) (hLaw : IngestLinesLaw streamLines)
    {T0 : Type} {inst : alloc.io.read.Read T0} {inp out : parse.Input} {input : T0} {T₀ T₂ : M1Target}
    (hE₀ : EnvWF T₀.E)
    (hRead : parse.Input.read inst inp input none = Result.ok (.Ok (), out))
    (hC : M1InputCoupled inp T₀)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K (T₀.toLogicalWorld inp hE₀))
    (hT : IngestTablesOK inp) (hdc : ∀ b, DepClosed { inp with defer_submit := true, recording_deps := b })
    (hcl : inp.clique = none)
    (hTr : ∀ (b : Bool) (doc : json.Document), json.Document.Insts.CoreDefaultDefault.default = Result.ok doc →
      readRecording inp = Result.ok b →
      ∃ (s : ReadState) (T₁ : M1Target),
        ReadTrace inst 0 (0#u64, { inp with defer_submit := true, recording_deps := b }, doc) T₀ (streamLines inst input)
          s T₁ ∧ Nonempty (M1EntryStep (flushInput s.2.1, T₁) (out, T₂))) :
    ∃ hE₂ : EnvWF T₂.E,
      Nonempty (Σ' tr : DeclStream (T₀.toCheckedWorld inp hE₀) (T₂.toCheckedWorld out hE₂),
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) ∧
      M1InputCoupled out T₂ ∧
      WorldAgreesC (staticWorld out.t out.env out.context out.context.known) T₂.g T₂.K (T₂.toLogicalWorld out hE₂) := by
  obtain ⟨-, -, doc, b, c, c₁, c₂, hdoc, hrec, hl, -, hflush⟩ := read_ok hRead
  obtain ⟨s, T₁, htr, ⟨hstep⟩⟩ := hTr b doc hdoc hrec
  obtain ⟨s', hrun, -, hc₁, -⟩ := hLaw inst input _ c c₁ c₂ hl
  have hss := htr.run_eq hrun
  subst hss
  have hI₀ : ReadInv { inp with defer_submit := true, recording_deps := b } T₀ hE₀ :=
    ⟨hC, hWA, hT, hdc b, rfl, fun m hm => by simp [cliqueDefs, hcl] at hm⟩
  obtain ⟨hE₁, hI₁, ⟨⟨tr, htr'⟩⟩⟩ := htr.sound hbv hArc hI₀
  obtain ⟨hC₁, hWA₁, -⟩ := hI₁
  obtain ⟨hE₂, ⟨⟨st, hC₂, hst⟩⟩⟩ := hstep.toDeclStep hE₁ hC₁ hWA₁
  refine ⟨hE₂, ⟨⟨.snoc tr st, .snoc htr' hst⟩⟩, hC₂, (declStream_worldAgreesC (.snoc tr st) hWA).2⟩

#print axioms read_sound

end Layered.Check
