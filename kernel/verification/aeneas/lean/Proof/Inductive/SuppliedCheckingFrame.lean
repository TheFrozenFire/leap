import Proof.Inductive.SuppliedUniverseGuard
import Proof.Inductive.VerifySupplied
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 10000
set_option synthInstance.maxSize 2147483648
set_option maxHeartbeats 2000000

/-- Instantiating supplied rule bodies changes only term storage. -/
theorem supplied_rules_instantiation_frame (params levels : alloc.vec.Vec U32) :
    ∀ iter before accumulated after result,
      inductive.verify_rec_loop0_loop0 iter before params levels accumulated = ok (after, result) →
      after = {before with t := after.t} := by
  partial_induct inductive.verify_rec_loop0_loop0
  intro rec ih iter before accumulated after result h
  dsimp only at h
  obtain ⟨⟨item, next⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    rfl
  | some rule =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨instantiated, terms⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨pushed, _, h⟩ := bind_eq_ok h
    simpa using ih next {before with t := terms} pushed after result h

/-- Supplied-recursor metadata comparison, instantiation and checking preserve the parser environment and every field except terms and checking storage, for either Rust verdict. -/
theorem verify_rec_loop0_frame :
    ∀ iter input i v i1 ap ai am an ar ak i2 b b1 identity v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 expectedIdentity s s1 out,
      inductive.verify_rec_loop0 iter input i v i1 ap ai am an ar ak i2 b b1 identity v1
        i3 v2 i4 ep ei em en er ek i5 b2 b3 expectedIdentity s s1 = ok out →
      let after := out.elim Prod.snd Prod.snd
      after = {input with t := after.t, checks := after.checks} := by
  partial_induct inductive.verify_rec_loop0
  intro rec ih iter input i v i1 ap ai am an ar ak i2 b b1 identity v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 expectedIdentity s s1 out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | some pair =>
    rcases pair with ⟨actual, expected⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    split at h
    · simp only [bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl
    · split at h
      · simp only [bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rfl
      · simp only [bind_ok] at h
        exact ih next input i v i1 ap ai am an ar ak i2 b b1 identity v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 expectedIdentity s s1 out h
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨us, terms⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨actualType, terms'⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨iterator, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨prepared, rhss⟩, instantiated, h⟩ := bind_eq_ok h
    have frame := supplied_rules_instantiation_frame v us _ _ _ _ _ instantiated
    obtain ⟨seen, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨sameType, seen'⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨flags, _, h⟩ := bind_eq_ok h
    obtain ⟨branch, hb, h⟩ := bind_eq_ok h
    cases branch with
    | inr result =>
      cases sameType with
      | false => simp at hb
      | true =>
        obtain ⟨_, _, hb⟩ := bind_eq_ok hb
        obtain ⟨⟨all, _⟩, _, hb⟩ := bind_eq_ok hb
        cases all
        · simp at hb
        · cases Result.ok_injective hb
          cases Result.ok_injective h
          change prepared = {input with t := prepared.t, checks := prepared.checks}
          have rawChecks := congrArg parse.Input.checks frame
          have sameChecks : prepared.checks = input.checks := by simpa only using rawChecks
          simpa only [sameChecks] using frame
    | inl ignored =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      iterate 4
        obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨result, checker⟩, _, h⟩ := bind_eq_ok h
      simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
      cases Result.ok_injective h
      rw [frame]
      rfl

/-- Public verification of one supplied recursor preserves its declaration environment and parser state outside terms and checking storage. -/
theorem verify_rec_frame {input after actual generated names result}
    (h : inductive.verify_rec input actual generated names = ok (result, after)) :
    after = {input with t := after.t, checks := after.checks} := by
  unfold inductive.verify_rec at h
  obtain ⟨different, _, h⟩ := bind_eq_ok h
  cases different with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rfl
    · simp only [core.slice.Slice.iter, bind_ok] at h
      obtain ⟨⟨found, _⟩, _, h⟩ := bind_eq_ok h
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases found with
      | none =>
        simp only [core.option.Option.ok_or, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rfl
      | some expected =>
        simp only [core.option.Option.ok_or, bind_ok] at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          rfl
        · cases actualKind : actual.d.kind <;> simp only [actualKind] at h <;> try {simp at h}
          case Recursor ap ai am an ar ak parent =>
            obtain ⟨different, _, h⟩ := bind_eq_ok h
            obtain ⟨guarded, guardCall, h⟩ := bind_eq_ok h
            have guardCall : suppliedUniverseGuard input actual ar different = ok guarded := by
              simpa only [suppliedUniverseGuard, core.slice.Slice.iter, bind_ok, core.convert.IntoFrom.into] using guardCall
            have preserved := suppliedUniverseGuard_frame (input := input) (actual := actual) (rules := ar)
              (different := different) guardCall
            rcases preserved with same | ⟨error, rejected⟩
            · subst guarded
              dsimp! only at h
              cases expectedKind : expected.kind <;> simp only [expectedKind] at h <;> try {simp at h}
              case Recursor ep ei em en er ek expectedParent =>
                obtain ⟨different, _, h⟩ := bind_eq_ok h
                cases different with
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  cases Result.ok_injective h
                  rfl
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases Result.ok_injective h
                    rfl
                  · simp only [core.slice.Slice.iter,
                      core.iter.traits.iterator.Iterator.zip.trait_default,
                      core.iter.traits.iterator.Iterator.zip.default,
                      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
                      bind_ok] at h
                    obtain ⟨out, loop, h⟩ := bind_eq_ok h
                    have frame := verify_rec_loop0_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop
                    cases out <;> cases Result.ok_injective h <;> exact frame

            · subst guarded
              cases Result.ok_injective h
              rfl
/-- The complete ordered verification phase keeps the generated declarations installed until source recursors are substituted. -/
theorem SuppliedVerifications.frame {generated names before after recs}
    (h : SuppliedVerifications generated names before recs after) :
    after = {before with t := after.t, checks := after.checks} := by
  induction h with
  | nil => rfl
  | cons checked _ tail =>
    have frame := verify_rec_frame checked
    rw [frame] at tail
    exact tail

/-- Successful public verification replaces precisely its supplied declarations in the generation environment; the verification calls do not change that environment. -/
theorem verify_recs_installation {input after recs generated names}
    (h : inductive.verify_recs input recs generated names = ok (.Ok (), after)) :
    ∃ ds, suppliedDeclarations generated.val recs.val = some ds ∧
      PrunedOverrides input.env after.env ds generated.val := by
  obtain ⟨checked, ds, environment, verification, declarations, frame, overrides⟩ := verify_recs_spec h
  have verificationFrame := verification.frame
  refine ⟨ds, declarations, ?_⟩
  have environmentEq := congrArg parse.Input.env verificationFrame
  simpa only [frame, environmentEq] using overrides

end Kernel.Proof.Inductive
