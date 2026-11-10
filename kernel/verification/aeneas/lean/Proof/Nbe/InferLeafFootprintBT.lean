import Proof.Nbe.StringTypeFootprintBT
import Proof.Nbe.InferBT
import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.ImportLevelPrimitiveBE
import Proof.Nbe.SubstLevelPrimitiveBE
import Proof.Nbe.SortPrimitiveBE
import Proof.Nbe.LiteralPrimitiveBE
import Proof.Nbe.NatPrimitiveBE
import Proof.Nbe.NamedPrimitiveBE
import Proof.Nbe.PrefixOrigin

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Bound inference uses the prefix of the selected capture at both checking grades. -/
theorem inferBound_footprint {W names fs} (ih : CoreSpec W names fs)
    (value : ValFootprintContract W names (Proof.Core.value_type fs))
    (checked : ValFootprintContract W names (Proof.Core.checked_type fs))
    {self check env e view i out G Δ σ n}
    (call : inferBoundBranchBT fs self check env e view i = ok out)
    (inv : Inv W G Δ names self) (viewed : nbe.Engine.view self = ok view)
    (read : EnvRep (Rd.ofEngine names self) env σ) (below : σ.Below Δ.depth)
    (usable : G.UsableEnv Δ env) (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (within : σ.LocalPrefix W n) : PrefixPost W names n self out := by
  cases Result.ok_injective viewed
  unfold inferBoundBranchBT at call
  obtain ⟨r, lookup, call⟩ := bind_eq_ok call
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun _ h => by cases h⟩
  | Ok a =>
    obtain ⟨⟨A, cell, hA⟩, origin⟩ := lookup_spec inv.handles lookup read
    cases check with
    | false => exact value self a out call G Δ A inv hA (below.cell cell) (origin _ usable) n prefixes (within.cell cell)
    | true => exact checked self a out call G Δ A inv hA (below.cell cell) (origin _ usable) n prefixes (within.cell cell)

/-- Free inference bounds lazy local creation by the free index, then types the bounded local. -/
theorem inferFree_footprint {W names fs} (ih : CoreSpec W names fs)
    (value : ValFootprintContract W names (Proof.Core.value_type fs))
    {self check env e i out G Δ n}
    (call : inferFreeBranchBT fs self check env e i = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Free i))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (term : TermScoped W n e) :
    PrefixPost W names n self out := by
  unfold inferFreeBranchBT at call
  obtain ⟨⟨r, en⟩, localCall, call⟩ := bind_eq_ok call
  obtain ⟨foot, prefixes1, result⟩ := ih.local_footprint self i _ localCall G Δ inv n prefixes (term i (.here node))
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.local_contract.1 self i _ localCall G Δ inv
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot, prefixes1, fun _ h => by cases h⟩
  | Ok v =>
    obtain ⟨a, ha, scopeValue, origin, _⟩ := result1 v rfl
    obtain ⟨a', ha', within⟩ := result v rfl
    cases Reads.functional ha' ha
    have usable : (LocalOrigin.dependent Δ.context).Allows Δ1 := by simpa [LocalOrigin.Allows, frame1.context]
    obtain ⟨foot1, prefixes2, result2⟩ := value en v out call G1 Δ1 a inv1 ha (scopeValue _ trivial)
      (origin _ usable) n prefixes1 within
    exact ⟨foot.trans foot1, prefixes2, result2⟩

/-- Sort inference imports and substitutes universes without creating term-level locals. -/
theorem inferSort_footprint {W names fs}
    {self check env e l out G Δ σ n}
    (call : inferSortBranchBT fs self check env e l = ok out)
    (inv : Inv W G Δ names self) (read : EnvRep (Rd.ofEngine names self) env σ) :
    PrefixPost W names n self out := by
  unfold inferSortBranchBT at call
  obtain ⟨⟨l1, en1⟩, imported, call⟩ := bind_eq_ok call
  obtain ⟨u, _, inv1, growth1, hl1, foot1⟩ := importLevel_inv self l l1 en1 imported W G Δ names inv
  obtain ⟨⟨l2, en2⟩, substituted, call⟩ := bind_eq_ok call
  obtain ⟨inv2, growth2, hl2, foot2⟩ := substLevel_inv inv1 (read.mono growth1) hl1 substituted
  have foot02 := (foot1.trans foot2).mono (Nat.zero_le n)
  have finish : ∀ out, (do
      let (l3, universes) ← term.Universes.succ en2.s.u l2
      let (v, en3) ← nbe.Engine.sort { en2 with s := { en2.s with u := universes } } l3
      ok (core.result.Result.Ok v, en3)) = ok out → PrefixPost W names n self out := by
    intro out call
    obtain ⟨⟨l3, universes⟩, succ, call⟩ := bind_eq_ok call
    obtain ⟨inv3, _, hl3⟩ := (universeConstructors_of_invBT W names).1 en2 l2 l3 universes G Δ _ succ inv2 hl2
    obtain ⟨⟨v, en3⟩, sorted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨post, foot3⟩ := (NeedsBE.sort_spec W names) _ l3 v en3 sorted G Δ _ inv3 hl3
    obtain ⟨G3, Δ3, _, _, inv4, _, result⟩ := post
    refine ⟨foot02.trans (foot3.mono (Nat.zero_le n)), inv4.prefixes, fun r hr => ?_⟩
    cases hr
    obtain ⟨ha, _⟩ := result v rfl
    exact ⟨_, ha, trivial⟩
  cases check with
  | false => exact finish out call
  | true =>
    obtain ⟨allowed, _, call⟩ := bind_eq_ok call
    cases allowed with
    | true => exact finish out call
    | false =>
      obtain ⟨err, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨foot02, inv2.prefixes, fun _ h => by cases h⟩

/-- Numeral inference constructs its independent known type without term-local allocation. -/
theorem inferNat_footprint {W names fs} (named : NamedEmptyBT W names)
    {self check env e view b out G Δ n}
    (call : inferNatBranchBT fs self check env e view = ok out)
    (inv : Inv W G Δ names self) (viewed : nbe.Engine.view self = ok view)
    (node : W.node e = some (.Nat b)) : PrefixPost W names n self out := by
  unfold inferNatBranchBT at call
  obtain ⟨r, known, call⟩ := bind_eq_ok call
  cases r with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨.refl _ _, inv.prefixes, fun _ h => by cases h⟩
  | Ok constant =>
    have hknown := (knownConstant_of_worldBT W names) self view self.known.nat _ constant G Δ viewed known inv
    have hknown' : W.Known W.known.nat constant := by simpa only [inv.world.known] using hknown
    obtain ⟨levels, empty, call⟩ := bind_eq_ok call
    have hempty : levels.val = [] := by
      simp only [lift, Array.to_slice, Std.Array.empty] at empty
      cases Result.ok_injective empty
      rfl
    obtain ⟨⟨v, en⟩, constructed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨G1, Δ1, _, _, inv1, _, result⟩ := named self constant levels v en G Δ constructed hempty inv
      (inv.world.declaredName hknown'.2)
    refine ⟨(NeedsBE.namedFootprint_spec _ _ _ _ _ constructed).mono (Nat.zero_le n), inv1.prefixes, fun t ht => ?_⟩
    cases ht
    obtain ⟨T, hT, _, origin, _⟩ := result v rfl
    exact ⟨T, hT, hT.independentPrefix inv1.handles (LocalOrigin.refines_independentBT Δ1 origin) n⟩

/-- String inference allocates the literal independently and preserves the checked string helper's footprint. -/
theorem inferStr_footprint {W names fs}
    (string : StringTypeFootprintContractBT W names (Proof.Core.string_type fs))
    {self check env e s out G Δ n}
    (call : inferStrBranchBT fs self check env e = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Str s)) : PrefixPost W names n self out := by
  unfold inferStrBranchBT at call
  obtain ⟨⟨v, en⟩, literal, call⟩ := bind_eq_ok call
  obtain ⟨post, foot⟩ := (NeedsBE.literal_of_nat (NeedsBE.nat_spec W names)) self e v en literal G Δ inv (.inr ⟨s, node⟩)
  obtain ⟨G1, Δ1, _, _, inv1, _, result⟩ := post
  obtain ⟨a, ha, _, origin, evaluation⟩ := result v rfl
  have eq : a = .str e := by
    have hd := evaluation (.mk id []) Δ1 inv1.current trivial
    cases hd <;> simp_all
  subst a
  obtain ⟨foot1, prefixes1, result1⟩ := string check en v out call G1 Δ1 e inv1 ha
    (by change (G1.handles.val v).Allows Δ1; rw [origin]; trivial) n inv1.prefixes
  exact ⟨(foot.mono (Nat.zero_le n)).trans foot1, prefixes1, result1⟩

end Kernel.Proof.Nbe
