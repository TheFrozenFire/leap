import Proof.Nbe.PrefixContracts
import Proof.Nbe.BinderFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Invariant preservation supplies the output memo certificates alongside a unary footprint. -/
theorem valuePrefix_of_footprint {W names f rel}
    (memos : ∀ G Δ en, Inv W G Δ names en → MemoPrefixes W (Rd.ofEngine names en))
    (semantic : ValContract W names rel f) (foot : ValFootprintContract W names f) :
    ValuePrefixContract W names f := by
  intro self v out call G Δ a inv read below usable _ n prefixes within
  obtain ⟨G1, Δ1, _, _, inv1, _, _⟩ := semantic self v out call G Δ a inv read below usable
  exact ⟨foot self v out call G Δ a inv read below usable n prefixes within, memos G1 Δ1 out.2 inv1⟩

/-- Invariant preservation supplies the output memo certificates alongside source inference bounds. -/
theorem inferPrefix_of_footprint {W names f}
    (memos : ∀ G Δ en, Inv W G Δ names en → MemoPrefixes W (Rd.ofEngine names en))
    (semantic : InferContract W names f) (foot : InferFootprintContract W names f) :
    InferPrefixContract W names f := by
  intro check self env e out call G Δ σ inv read below usable terms _ n prefixes term within
  obtain ⟨G1, Δ1, _, _, inv1, _, _⟩ := semantic self check env e out call G Δ σ inv read below usable terms
  exact ⟨foot check self env e out call G Δ σ inv read below usable terms n prefixes term within,
    memos G1 Δ1 out.2 inv1⟩

end Kernel.Proof.Nbe
