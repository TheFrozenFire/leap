import Layered.Check.NdjsonReadSound

/-!
# Entry Traces with NDJSON Reads

`EntryTrace` is `M1EntryTrace` with one more step, a successful `read` of an NDJSON stream carrying the
premises of `read_sound`. `entry_stream_sound` is the M1 soundness headline for such traces. Every input of a trace
keeps the tables of an entry point (`EntryPhys`), which a read relies on.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- One entry-point step: a typed step of `M1EntryStep`, or a successful `read` of an NDJSON stream whose
lines `ingest::lines` feeds as `streamLines` says, with the premises of `read_sound`. -/
inductive EntryStep (streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)) :
    (parse.Input × M1Target) → (parse.Input × M1Target) → Type 1 where
  | typed {p₀ p₁ : parse.Input × M1Target} : M1EntryStep p₀ p₁ → EntryStep streamLines p₀ p₁
  | read {T0 : Type} {inst : alloc.io.read.Read T0} {inp out : parse.Input} {input : T0} {T₀ T₂ : M1Target}
      (hRead : parse.Input.read inst inp input none = Result.ok (.Ok (), out))
      (hTr : ∀ (b : Bool) (doc : json.Document), json.Document.Insts.CoreDefaultDefault.default = Result.ok doc →
        readRecording inp = Result.ok b →
        ∃ (s : ReadState) (T₁ : M1Target),
          ReadTrace inst 0 (0#u64, { inp with defer_submit := true, recording_deps := b }, doc) T₀
            (streamLines inst input) s T₁ ∧ Nonempty (M1EntryStep (flushInput s.2.1, T₁) (out, T₂))) :
      EntryStep streamLines (inp, T₀) (out, T₂)

inductive EntryTrace (streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)) :
    (parse.Input × M1Target) → (parse.Input × M1Target) → Type 1 where
  | nil (p : parse.Input × M1Target) : EntryTrace streamLines p p
  | snoc {p₀ p₁ p₂ : parse.Input × M1Target} :
      EntryTrace streamLines p₀ p₁ → EntryStep streamLines p₁ p₂ → EntryTrace streamLines p₀ p₂

/-- Two declaration streams in sequence. -/
def DeclStream.append {S₀ S₁ : CheckedWorld} (tr : DeclStream S₀ S₁) : {S₂ : CheckedWorld} → DeclStream S₁ S₂ →
    DeclStream S₀ S₂
  | _, .nil _ => tr
  | _, .snoc tr' st => .snoc (tr.append tr') st

theorem DeclStream.AllStepOK.append {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop} {S₀ S₁ : CheckedWorld}
    {tr : DeclStream S₀ S₁} (h : DeclStream.AllStepOK p tr) :
    ∀ {S₂ : CheckedWorld} {tr' : DeclStream S₁ S₂}, DeclStream.AllStepOK p tr' →
      DeclStream.AllStepOK p (tr.append tr')
  | _, .nil _, _ => h
  | _, .snoc _ _, .snoc h' hp => .snoc (DeclStream.AllStepOK.append h h') hp

theorem EntryStep.toDeclStream (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    {streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)} (hLaw : IngestLinesLaw streamLines)
    {p₀ p₁ : parse.Input × M1Target} (step : EntryStep streamLines p₀ p₁) (hE₀ : EnvWF p₀.2.E)
    (hC₀ : M1InputCoupled p₀.1 p₀.2)
    (hWA₀ : WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀)) (hP₀ : EntryPhys p₀.1) :
    ∃ hE₁ : EnvWF p₁.2.E,
      Nonempty (Σ' tr : DeclStream (p₀.2.toCheckedWorld p₀.1 hE₀) (p₁.2.toCheckedWorld p₁.1 hE₁),
        M1InputCoupled p₁.1 p₁.2 ∧ DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) ∧
      EntryPhys p₁.1 := by
  cases step with
  | typed s =>
    obtain ⟨hE₁, ⟨⟨st, hC₁, hst⟩⟩⟩ := s.toDeclStep hE₀ hC₀ hWA₀
    obtain ⟨hP₁, hcl⟩ := s.physCore hbv hE₀ hC₀ hWA₀ hC₁ hP₀.1
    exact ⟨hE₁, ⟨⟨.snoc (.nil _) st, hC₁, .snoc (.nil _) hst⟩⟩, hP₁, hcl hP₀.2⟩
  | read hRead hTr =>
    obtain ⟨hE₁, ⟨⟨tr, htr⟩⟩, hC₁, -, hP₁⟩ := read_sound hbv hArc _ hLaw hE₀ hRead hC₀ hWA₀ hP₀ hTr
    exact ⟨hE₁, ⟨⟨tr, hC₁, htr⟩⟩, hP₁⟩

theorem EntryTrace.toDeclStream (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    {streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)} (hLaw : IngestLinesLaw streamLines) :
    {p₀ p₁ : parse.Input × M1Target} → EntryTrace streamLines p₀ p₁ → (hE₀ : EnvWF p₀.2.E) →
    M1InputCoupled p₀.1 p₀.2 →
    WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀) → EntryPhys p₀.1 →
    ∃ hE₁ : EnvWF p₁.2.E,
      Nonempty (Σ' tr : DeclStream (p₀.2.toCheckedWorld p₀.1 hE₀) (p₁.2.toCheckedWorld p₁.1 hE₁),
        M1InputCoupled p₁.1 p₁.2 ∧ DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) ∧
      EntryPhys p₁.1
  | _, _, .nil _, hE₀, hC₀, _, hP₀ => ⟨hE₀, ⟨⟨.nil _, hC₀, .nil _⟩⟩, hP₀⟩
  | _, _, .snoc tr step, hE₀, hC₀, hWA₀, hP₀ => by
    obtain ⟨hEm, ⟨⟨tr', hCm, htr⟩⟩, hPm⟩ := EntryTrace.toDeclStream hbv hArc hLaw tr hE₀ hC₀ hWA₀ hP₀
    have hWAm := (declStream_worldAgreesC tr' hWA₀).2
    obtain ⟨hE₁, ⟨⟨tr₂, hC₁, htr₂⟩⟩, hP₁⟩ := step.toDeclStream hbv hArc hLaw hEm hCm hWAm hPm
    exact ⟨hE₁, ⟨⟨tr'.append tr₂, hC₁, htr.append htr₂⟩⟩, hP₁⟩

/-- **Entry-stream soundness (`entry_stream_sound`).** Every trace of typed entry points and NDJSON reads from
`parse.Input.new` derives `EnvWF T₁.E`, couples the final input to `T₁`, agrees with its world, keeps the tables of
an entry point, and every step of the realized prefix is supported. -/
theorem entry_stream_sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    {streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)} (hLaw : IngestLinesLaw streamLines)
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp₀ inp₁ : parse.Input} {K₀ : U32 → Prop} {T₁ : M1Target}
    (hnew : parse.Input.new threads = Result.ok inp₀)
    (tr : EntryTrace streamLines (inp₀, M1Target.init K₀) (inp₁, T₁)) :
    ∃ hE₁ : EnvWF T₁.E,
      M1InputCoupled inp₁ T₁ ∧
      WorldAgreesC (staticWorld inp₁.t inp₁.env inp₁.context inp₁.context.known)
        T₁.g T₁.K (T₁.toLogicalWorld inp₁ hE₁) ∧
      Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) T₁.pre ∧ EntryPhys inp₁ := by
  obtain ⟨hC₀, hWA₀⟩ := input_new_coupled_init (K₀ := K₀) hnew
  obtain ⟨hE₁, ⟨⟨ds, hC₁, hAll⟩⟩, hP₁⟩ := tr.toDeclStream hbv hArc hLaw Metalean.Checker.Value.punitEnv_wf hC₀ hWA₀
    (input_new_entryPhys hnew)
  exact ⟨hE₁, hC₁, (declStream_worldAgreesC ds hWA₀).2, ds.forallEnv_of_allStepOK .refl hAll, hP₁⟩

#print axioms entry_stream_sound

end Layered.Check
