module

public import Proof.Native.SupportSemantics

@[expose] public section

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native

/-- The exact declaration data used to connect a checked certificate carrier
to a pinned loader reading. Evaluator capabilities and rule firing metadata
are supplied by the certificate install, while names, universe parameters,
types, bodies, package members and recursor equations remain fixed data.
Reducibility hints do not affect meaning. -/
def certificateSkeleton : ConstantInfo → ConstantInfo
  | .indInfo cv caps => .indInfo cv { all := caps.all, nparams := caps.nparams, ctors := caps.ctors }
  | .recInfo cv major rulePrefix rules => .recInfo cv major rulePrefix
      (rules.map fun r => { ctor := r.ctor, nfields := r.nfields, ctorParams := 0, fire := .plain, rhs := r.rhs })
  | .defnInfo cv body _ => .defnInfo cv body .opaque
  | ci => ci

@[simp] theorem certificateSkeleton_signature (ci : ConstantInfo) :
    (certificateSkeleton ci).toConstantVal = ci.toConstantVal := by cases ci <;> rfl

/-- The model-construction package's fixed-source replay obligation. Its
checked certificate environment erases to the same version's complete loader
reading, with no extra constant names. Projection positions are available on
exactly the same fields. This is stronger than denotation agreement and does
not assert any arithmetic equation. -/
structure CertificateEnrichment (raw checked : Env) : Prop where
  constants : ∀ n, (checked.find? n).map certificateSkeleton = (raw.find? n).map certificateSkeleton
  projections : ∀ n i, (checked.findProj? n i).isSome = (raw.findProj? n i).isSome

/-- Erasure agreement is symmetric, including projection availability. -/
theorem CertificateEnrichment.symm {raw checked : Env} (he : CertificateEnrichment raw checked) :
    CertificateEnrichment checked raw where
  constants n := (he.constants n).symm
  projections n i := (he.projections n i).symm

/-- Metadata enrichment retains a source declaration's exact signature. -/
theorem CertificateEnrichment.signature {raw checked : Env} (he : CertificateEnrichment raw checked)
    {n ci} (hf : checked.find? n = some ci) :
    ∃ original, raw.find? n = some original ∧ original.toConstantVal = ci.toConstantVal := by
  have h := he.constants n
  rw [hf] at h
  cases ho : raw.find? n with
  | none => simp only [ho, Option.map_some, Option.map_none] at h; cases h
  | some original =>
    simp only [ho, Option.map_some, Option.some.injEq] at h
    exact ⟨original, rfl, by simpa only [certificateSkeleton_signature] using
      (congrArg ConstantInfo.toConstantVal h).symm⟩

/-- A definition in the raw version image has the same signature and body in
the checked certificate carrier. Only its hint may differ. -/
theorem CertificateEnrichment.definition {raw checked : Env} (he : CertificateEnrichment raw checked)
    {n cv body hint} (hf : raw.find? n = some (.defnInfo cv body hint)) :
    ∃ checkedHint, checked.find? n = some (.defnInfo cv body checkedHint) := by
  have h := he.constants n
  rw [hf] at h
  cases hc : checked.find? n with
  | none => simp only [hc, Option.map_none, Option.map_some] at h; cases h
  | some ci =>
    cases ci <;> simp only [hc, Option.map_some, certificateSkeleton, Option.some.injEq] at h
    all_goals try cases h
    exact ⟨_, rfl⟩

/-- Metadata enrichment preserves each constructor declaration exactly:
its complete signature, parameter count and field count have no erased
evaluator metadata. -/
theorem CertificateEnrichment.constructor {raw checked : Env}
    (he : CertificateEnrichment raw checked) {n cv np nf}
    (hf : raw.find? n = some (.ctorInfo cv np nf)) :
    checked.find? n = some (.ctorInfo cv np nf) := by
  have h := he.constants n
  rw [hf] at h
  cases hc : checked.find? n with
  | none => simp only [hc, Option.map_none, Option.map_some] at h; cases h
  | some ci =>
    cases ci <;> simp only [hc, Option.map_some, certificateSkeleton, Option.some.injEq] at h
    all_goals try cases h
    simpa using congrArg some h

/-- Metadata enrichment can be forgotten before fresh-copy transport. The
certificate carrier and raw source use identical signatures and constant
leaves, while the target's universe parameters still correspond by position. -/
theorem SupportInterpretation.of_enrichment {V : Type v} [SetTheory V]
    {raw checked target : Env} {place : Name → Name} {sourceVal targetVal : Name → (Name → Nat) → V}
    (hi : SupportInterpretation raw target place sourceVal targetVal)
    (he : CertificateEnrichment raw checked) :
    SupportInterpretation checked target place sourceVal targetVal where
  constants n ci hf := by
    obtain ⟨original, ho, hs⟩ := he.signature hf
    obtain ⟨copied, hc, hp, hv⟩ := hi.constants n original ho
    refine ⟨copied, hc, ?_, ?_⟩
    · simpa only [hs] using hp
    · simpa only [hs] using hv
  projections n i entry hf := by
    have h := he.projections n i
    rw [hf] at h
    cases ho : raw.findProj? n i with
    | none => simp only [ho, Option.isSome_none, Option.isSome_some] at h; cases h
    | some original => exact hi.projections n i original ho

end Kernel.Proof.Native
