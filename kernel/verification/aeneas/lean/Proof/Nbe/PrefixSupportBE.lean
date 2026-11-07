import Proof.Nbe.EvalCacheBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Existing prefix-bounded readings persist under store growth. -/
theorem PrefixValReads.mono {W n R R' v} (h : PrefixValReads W n R v)
    (hx : StoreExtends R R') : PrefixValReads W n R' v :=
  ⟨h.choose, h.choose_spec.1.mono hx, h.choose_spec.2⟩

/-- Captured environments retain their prefix bound under store growth. -/
theorem PrefixEnvReads.mono {W n R R' env} (h : PrefixEnvReads W n R env)
    (hx : StoreExtends R R') : PrefixEnvReads W n R' env :=
  ⟨h.choose, h.choose_spec.1.mono hx, h.choose_spec.2⟩

/-- A mutation that leaves the local-id map intact creates no locals. -/
theorem LocalFootprint.of_eq {n : Nat} {self self' : nbe.Engine}
    (h : self'.s.local_ids.contents = self.s.local_ids.contents) : LocalFootprint n self self' :=
  fun _ _ _ _ _ => by rw [h]

/-- A local table unchanged above a prefix stays unchanged above any larger prefix. -/
theorem LocalFootprint.mono {n m self self'} (h : LocalFootprint n self self') (hn : n ≤ m) :
    LocalFootprint m self self' := fun c i ty value hi => h c i ty value (hn.trans hi)

end Kernel.Proof.Nbe
