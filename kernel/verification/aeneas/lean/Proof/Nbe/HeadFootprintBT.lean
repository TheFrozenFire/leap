import Proof.Nbe.ConstantFootprintBT
import Proof.Nbe.CheckConstantBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Head typing preserves the prefix of the represented head, including its stored local type. -/
def HeadTypeFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.Head → Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self head out, f self head = ok out → ∀ G Δ code v,
    Inv W G Δ names self → Reads (Rd.ofEngine names self) .head head code →
    (CVal.neutral code []).Below Δ.depth → HeadOrigins G.handles (Rd.ofEngine names self) v head →
    G.UsableVal Δ v → ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
    code.LocalPrefix W n → PrefixPost W names n self out

/-- Infer-only head typing returns a component of a local or rigid head, or an independent constant type. -/
theorem head_type_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions)
    (constant : ConstTypeFootprintContract W names (Proof.Core.const_type fs)) :
    HeadTypeFootprintContract W names (Proof.Core.head_type (Proof.Core.body fs)) := by
  intro self head out call G Δ code v inv read below origins usable n prefixes bounded
  dsimp only [Proof.Core.head_type, Proof.Core.body] at call
  cases read with
  | rigid ty =>
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun r hr => by cases hr; exact ⟨_, ty, bounded⟩⟩
  | @loc id info T stored ty =>
    obtain ⟨i, cast, call⟩ := bind_eq_ok call
    simp only [lift] at cast
    cases Result.ok_injective cast
    obtain ⟨entry, indexed, call⟩ := bind_eq_ok call
    have eq := vec_index indexed
    rw [U32.cast_Usize_val_eq, stored] at eq
    cases Option.some.inj eq
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun r hr => by cases hr; exact ⟨T, ty, bounded.2.1⟩⟩
  | const structural levels => exact constant self _ _ out call G Δ _ inv levels n prefixes

/-- Checking a constant's declaration and universes is read-only before head typing. -/
theorem checked_head_type_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions)
    (head : HeadTypeFootprintContract W names (Proof.Core.head_type fs)) :
    HeadTypeFootprintContract W names (Proof.Core.checked_head_type (Proof.Core.body fs)) := by
  intro self raw out call G Δ code v inv read below origins usable n prefixes bounded
  dsimp only [Proof.Core.checked_head_type, Proof.Core.body] at call
  cases raw with
  | Var level ty => exact head self _ out call G Δ code v inv read below origins usable n prefixes bounded
  | Local id => exact head self _ out call G Δ code v inv read below origins usable n prefixes bounded
  | Const constant levels cls =>
    have read0 := read
    cases read with
    | const structural levelRead =>
      obtain ⟨⟨result, en⟩, checked, call⟩ := bind_eq_ok call
      have same := (checkConstant_of_invBT W names self constant levels _ checked G Δ _ inv levelRead).1
      change en = self at same
      subst en
      cases result with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨.refl _ _, prefixes, fun _ hr => by cases hr⟩
      | Ok _ => exact head self _ out call G Δ _ v inv read0 below origins usable n prefixes bounded

end Kernel.Proof.Nbe
