import Proof.Nbe.ConversionEffects

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- A value-returning run preserves the invariant and returns a currently usable, scoped prefix-bounded value. -/
def PrefixRunPost (W : World) (names : verified_arena.Arena env.NameKey) (G : Ghost) (Δ : Ctx)
    (self : nbe.Engine) (n : Nat) (out : core.result.Result nbe.V nbe.Failure × nbe.Engine) : Prop :=
  ∃ G' Δ', GhostExtends G G' (Rd.ofEngine names self) ∧ FrameGrows Δ Δ' ∧
    Inv W G' Δ' names out.2 ∧ EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names out.2) ∧
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) ∧
    ∀ v, out.1 = .Ok v → ∃ a, ReadsVal (Rd.ofEngine names out.2) v a ∧
      a.Below Δ'.depth ∧ G'.UsableVal Δ' v ∧ a.LocalPrefix W n

/-- Unary semantic and footprint contracts give a ready-to-use prefix-bounded result. -/
theorem ValContract.prefixRun {W names rel f} (semantic : ValContract W names rel f)
    (safe : ValFootprintContract W names f) {self v out G Δ a n}
    (call : f self v = ok out) (inv : Inv W G Δ names self)
    (read : ReadsVal (Rd.ofEngine names self) v a) (below : a.Below Δ.depth)
    (usable : G.UsableVal Δ v) (within : a.LocalPrefix W n) : PrefixRunPost W names G Δ self n out := by
  obtain ⟨G', Δ', ghost, frame, inv', growth, result⟩ := semantic self v out call G Δ a inv read below usable
  obtain ⟨foot, prefixes, bounded⟩ := safe self v out call G Δ a inv read below usable n inv.prefixes within
  refine ⟨G', Δ', ghost, frame, inv', growth, foot, prefixes, fun r hr => ?_⟩
  obtain ⟨b, hb, scope, origin, _⟩ := result r hr
  obtain ⟨b', hb', bound⟩ := bounded r hr
  cases Reads.functional hb' hb
  exact ⟨b, hb, scope _ (frame.depth ▸ below), origin _ (frame.allows usable), bound⟩

/-- Binary semantic and footprint contracts give a ready-to-use prefix-bounded result. -/
theorem Val2Contract.prefixRun {W names rel f} (semantic : Val2Contract W names rel f)
    (safe : Val2FootprintContract W names f) {self v w out G Δ a b n}
    (call : f self v w = ok out) (inv : Inv W G Δ names self)
    (readA : ReadsVal (Rd.ofEngine names self) v a) (readB : ReadsVal (Rd.ofEngine names self) w b)
    (belowA : a.Below Δ.depth) (belowB : b.Below Δ.depth)
    (usableA : G.UsableVal Δ v) (usableB : G.UsableVal Δ w)
    (withinA : a.LocalPrefix W n) (withinB : b.LocalPrefix W n) : PrefixRunPost W names G Δ self n out := by
  obtain ⟨G', Δ', ghost, frame, inv', growth, result⟩ := semantic self v w out call G Δ a b inv
    readA readB belowA belowB usableA usableB
  obtain ⟨foot, prefixes, bounded⟩ := safe self v w out call G Δ a b inv readA readB belowA belowB usableA usableB
    n inv.prefixes withinA withinB
  refine ⟨G', Δ', ghost, frame, inv', growth, foot, prefixes, fun r hr => ?_⟩
  obtain ⟨c, hc, scope, origin, _⟩ := result r hr
  obtain ⟨c', hc', bound⟩ := bounded r hr
  cases Reads.functional hc' hc
  exact ⟨c, hc, scope _ (frame.depth ▸ And.intro belowA belowB),
    origin _ (frame.allows (LocalOrigin.join_allows usableA usableB)), bound⟩

end Kernel.Proof.Nbe
