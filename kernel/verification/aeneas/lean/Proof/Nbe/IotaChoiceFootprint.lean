import Proof.Nbe.EtaFootprint
import Proof.Nbe.ReductionIotaChoices

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A constructor-choice stage retains the prefix in either its continuation or its early exit. -/
def IotaChoiceFootprint (W : World) (names : verified_arena.Arena env.NameKey) (n : Nat)
    (self : nbe.Engine) (choice : Sum (nbe.Engine × nbe.V)
      (core.result.Result (Option nbe.V) nbe.Failure × nbe.Engine)) : Prop :=
  match choice with
  | .inl (en, v) => PrefixPost W names n self (.Ok v, en)
  | .inr out => StepFootprintPost W names n self out

/-- The K choice keeps the selected constructor in the major premise's prefix. -/
theorem iotaKChoice_footprint {W names fs}
    (safe : KFootprintContract W names fs)
    {self induct params k major choice} (call : iotaKChoice fs self induct params k major = ok choice)
    {G Δ m} (inv : Inv W G Δ names self) (read : ReadsVal (Rd.ofEngine names self) major m)
    (below : m.Below Δ.depth) (usable : G.UsableVal Δ major) {n}
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : m.LocalPrefix W n) :
    IotaChoiceFootprint W names n self choice := by
  unfold iotaKChoice at call
  cases k with
  | false =>
    dsimp! at call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun v hv => by cases hv; exact ⟨m, read, within⟩⟩
  | true =>
    dsimp! at call
    obtain ⟨⟨r, en⟩, selected, call⟩ := bind_eq_ok call
    obtain ⟨foot, prefixes1, bounded⟩ := safe induct params self major _ selected G Δ m inv read below usable n prefixes within
    cases r with
    | Err err =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ hv => by cases hv⟩
    | Ok opt =>
      cases opt with
      | none =>
        dsimp! at call
        cases Result.ok_injective call
        exact ⟨foot, prefixes1, fun _ hv => by cases hv⟩
      | some c =>
        dsimp! at call
        cases Result.ok_injective call
        exact ⟨foot, prefixes1, fun v hv => by cases hv; exact bounded c rfl⟩

/-- The eta choice transports expansion's prefix bound and its error footprint. -/
theorem iotaEtaChoice_footprint {W names fs}
    (safe : EtaFootprintContract W names (Proof.Core.structure_eta fs))
    {self induct major b choice} (call : iotaEtaChoice fs self induct major b = ok choice)
    {G Δ m} (inv : Inv W G Δ names self) (read : ReadsVal (Rd.ofEngine names self) major m)
    (below : m.Below Δ.depth) (usable : G.UsableVal Δ major)
    (ctor : b = true ↔ IsCtorV m) {n}
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : m.LocalPrefix W n) :
    IotaChoiceFootprint W names n self choice := by
  unfold iotaEtaChoice at call
  split at call
  · cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun v hv => by cases hv; exact ⟨m, read, within⟩⟩
  · rename_i hn
    obtain ⟨⟨r, en⟩, expanded, call⟩ := bind_eq_ok call
    obtain ⟨foot, prefixes1, bounded⟩ := safe self induct major _ expanded G Δ m inv read below usable
      (fun h => hn (ctor.mpr h)) n prefixes within
    cases r with
    | Err err =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ hv => by cases hv⟩
    | Ok c =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, bounded⟩

/-- Expanding a numeral never creates a term-level local. -/
theorem nat_constructor_local_footprint {self : nbe.Engine} {v out}
    (call : nbe.Engine.nat_constructor self v = ok out) (n : Nat) : LocalFootprint n self out.2 := by
  unfold nbe.Engine.nat_constructor at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨known, _, call⟩ := bind_eq_ok call
    cases known with
    | Err err => cases Result.ok_injective call; exact .refl _ _
    | Ok nm =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨v, en⟩, named, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact (NeedsBE.namedFootprint_spec _ _ _ _ _ named).mono (Nat.zero_le n)
  · obtain ⟨known, _, call⟩ := bind_eq_ok call
    cases known with
    | Err err => cases Result.ok_injective call; exact .refl _ _
    | Ok nm =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨v1, en1⟩, named, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨v2, en2⟩, numeral, call⟩ := bind_eq_ok call
      obtain ⟨⟨v3, en3⟩, applied, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ((NeedsBE.namedFootprint_spec _ _ _ _ _ named).trans
        ((NeedsBE.natFootprint_spec _ _ _ _ numeral).trans
          (NeedsBE.neutralAppFootprint_spec _ _ _ _ _ applied))).mono (Nat.zero_le n)

/-- A literal's constructor representation contains no term-level locals. -/
theorem NatCtor.localPrefix {W k c} (ctor : NatCtor W k c) (n : Nat) : c.LocalPrefix W n := by
  cases k with
  | zero =>
    obtain ⟨z, _, cl, _, rfl⟩ := ctor
    trivial
  | succ k =>
    obtain ⟨s, cl, _, _, rfl⟩ := ctor
    trivial

/-- Literal expansion preserves prefix bounds through numeral and string constructors and reduction. -/
theorem iotaLitChoice_footprint {W names fs} (ih : CoreSpec W names fs)
    (hnat : NeedsBR.NatConstructorSpec W names)
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    {self major val choice} (call : iotaLitChoice fs self major val = ok choice)
    {G Δ a} (inv : Inv W G Δ names self) (read : ReadsVal (Rd.ofEngine names self) major a)
    (view : (Rd.ofEngine names self).slotVal major = some val)
    (below : a.Below Δ.depth) (usable : G.UsableVal Δ major) {n}
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : a.LocalPrefix W n) :
    IotaChoiceFootprint W names n self choice := by
  unfold iotaLitChoice at call
  have read0 := read
  cases read with
  | nat hs hn =>
    rw [view] at hs; cases hs
    dsimp! at call
    obtain ⟨⟨r, en⟩, expanded, call⟩ := bind_eq_ok call
    have foot := nat_constructor_local_footprint expanded n
    obtain ⟨G1, Δ1, _, frame1, inv1, _, result⟩ := hnat self major _ expanded G Δ _ inv read0 below usable
    cases r with
    | Err err =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨foot, inv1.prefixes, fun _ hv => by cases hv⟩
    | Ok c =>
      dsimp! at call
      cases Result.ok_injective call
      obtain ⟨C, hC, _, _, ctor⟩ := result c rfl
      exact ⟨foot, inv1.prefixes, fun v hv => by cases hv; exact ⟨C, hC, (ctor.here inv1.current (frame1.usable usable)).localPrefix n⟩⟩
  | str hs =>
    rw [view] at hs; cases hs
    dsimp! at call
    obtain ⟨⟨r, en⟩, expanded, call⟩ := bind_eq_ok call
    obtain ⟨foot, prefixes1, bounded⟩ := ih.string_constructor_footprint self major _ expanded G Δ _ inv read0 below usable n prefixes within
    cases r with
    | Err err =>
      dsimp! at call
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ hv => by cases hv⟩
    | Ok c =>
      obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := ih.string_constructor self major _ expanded G Δ _ inv read0 below usable
      obtain ⟨C, hC, scopeC, useC, _⟩ := result1 c rfl
      obtain ⟨C', hC', withinC⟩ := bounded c rfl
      cases Reads.functional hC' hC
      dsimp! at call
      obtain ⟨⟨r2, en2⟩, reduced, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2, bounded2⟩ := whnf en c _ reduced G1 Δ1 C inv1 hC
        (scopeC _ (frame1.depth ▸ below)) (useC _ (frame1.usable usable)) n prefixes1 withinC
      cases r2 with
      | Err err =>
        dsimp! at call
        cases Result.ok_injective call
        exact ⟨foot.trans foot2, prefixes2, fun _ hv => by cases hv⟩
      | Ok c2 =>
        dsimp! at call
        cases Result.ok_injective call
        exact ⟨foot.trans foot2, prefixes2, bounded2⟩
  | neutral hs hh he | lam hs he | pi hs he | lamType hs hd he | sort hs hl | unused hs =>
    rw [view] at hs; cases hs
    dsimp! at call
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun v hv => by cases hv; exact ⟨_, read0, within⟩⟩

end Kernel.Proof.Nbe
