import Proof.Nbe.ProofIrrelevanceFootprint
import Proof.Nbe.Signature
import Proof.Nbe.TelescopeFootprint
import Proof.Nbe.DeclaredSignature

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The absence scanner returns its input engine on every successful scan. -/
theorem absent_arguments_engine {self n out}
    (call : nbe.Engine.absent_arguments self n = ok out) : out.2 = self := by
  unfold nbe.Engine.absent_arguments at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨decl, _, call⟩ := bind_eq_ok call
  cases decl with
  | Err err => cases Result.ok_injective call; rfl
  | Ok d =>
    cases kind : d.kind <;> simp only [kind] at call
    all_goals try (cases Result.ok_injective call; rfl)
    split at call
    · cases Result.ok_injective call; rfl
    · split at call
      · cases Result.ok_injective call; rfl
      · obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · cases Result.ok_injective call; rfl
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          rfl

/-- Declared signature scanning preserves every local context's local table. -/
def DeclaredSignatureFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → Result (core.result.Result nbe.Signature nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self constant out, f self constant = ok out → ∀ G Δ, Inv W G Δ names self →
    LocalFootprint 0 self out.2

/-- Universe-list interning retains the term-local table. -/
theorem list_local_ids_signature {self levels out}
    (call : nbe.Engine.list self levels = ok out) : out.2.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.list at call
  obtain ⟨hit, _, call⟩ := bind_eq_ok call
  cases hit with
  | some cached => cases Result.ok_injective call; rfl
  | none =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl

/-- Declaration signatures scan a constant type whose reading fits the empty local prefix. -/
theorem declared_signature_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (telescope : TelescopeFootprintContract W names (Proof.Core.telescope_signature fs)) :
    DeclaredSignatureFootprintContract W names (Proof.Core.declared_signature (Proof.Core.body fs)) := by
  intro self n out call G Δ inv
  dsimp only [Proof.Core.declared_signature, Proof.Core.body] at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  cases Result.ok_injective viewed
  obtain ⟨decl, declared, call⟩ := bind_eq_ok call
  cases decl with
  | Err err => cases Result.ok_injective call; exact .refl _ _
  | Ok d =>
    obtain ⟨di, hd, readDecl⟩ := declared_info inv declared
    obtain ⟨⟨levels, universes⟩, params, call⟩ := bind_eq_ok call
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
      parameterLevels_spec W names self d.params di.params levels universes readDecl.params params G Δ inv
    obtain ⟨⟨l, en2⟩, interned, call⟩ := bind_eq_ok call
    have same2 := list_local_ids_signature interned
    have foot2 : LocalFootprint 0 self en2 := .of_eq (congrArg (fun tab => tab.contents) same2)
    obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := levelList_spec W names _ _ l en2 interned G1 Δ1
      (paramLevels di.params) inv1 (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using result1 levels rfl)
    obtain ⟨⟨r3, en3⟩, typed, call⟩ := bind_eq_ok call
    obtain ⟨foot3, prefixes3, bound3⟩ := ih.const_type_footprint en2 n l _ typed G2 Δ2
      (paramLevels di.params) inv2 (result2 l rfl) 0 inv2.prefixes
    obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, result3⟩ := ih.const_type en2 n l _ typed G2 Δ2
      (paramLevels di.params) inv2 (result2 l rfl)
    cases r3 with
    | Err err => cases Result.ok_injective call; exact foot2.trans foot3
    | Ok t =>
      obtain ⟨T, ht, scopeT, useT, _⟩ := result3 t rfl
      obtain ⟨T', ht', withinT⟩ := bound3 t rfl
      cases Reads.functional ht' ht
      obtain ⟨foot4, _⟩ := telescope 0#u32 en3 t out call G3 Δ3 T inv3 ht
        (scopeT _ trivial) (useT _ trivial) 0 prefixes3 withinT
      exact (foot2.trans foot3).trans foot4

/-- Signature caching composes the declaration scan with a read-only absence scan. -/
theorem signature_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (declared : DeclaredSignatureFootprintContract W names (Proof.Core.declared_signature fs)) :
    SignatureFootprintContract W names (Proof.Core.signature (Proof.Core.body fs)) := by
  intro self n out call G Δ inv
  dsimp only [Proof.Core.signature, Proof.Core.body] at call
  obtain ⟨found, _, call⟩ := bind_eq_ok call
  cases found with
  | some sig => cases Result.ok_injective call; exact .refl _ _
  | none =>
    simp only [core.option.Option.take] at call
    obtain ⟨⟨r, en1⟩, scanned, call⟩ := bind_eq_ok call
    have inv0 := inv.probeControls none self.exhausted
    have foot1 := declared _ n _ scanned G Δ inv0
    obtain ⟨G1, Δ1, _, _, inv1, _, _⟩ := ih.declared_signature _ n _ scanned G Δ inv0
    obtain ⟨sig, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨mask, en2⟩, absent, call⟩ := bind_eq_ok call
    have same : en2 = en1 := absent_arguments_engine absent
    subst en2
    obtain ⟨⟨old, signatures⟩, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact foot1

end Kernel.Proof.Nbe
