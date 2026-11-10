import Proof.Native.PinnedReading
import Proof.Native.ReferenceLookup

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native

/-- Complete structural reading of the loader's private group map, including
every group's full ordered member vector. -/
def GroupMapReads (e : env.Environment)
    (map : Model.FiniteMap U32 (alloc.vec.Vec U32))
    (groups : List (Name × List Name)) : Prop :=
  List.Forall₂ (fun raw named => Spec.CNameReads e raw.1 named.1 ∧
    List.Forall₂ (Spec.CNameReads e) raw.2.val named.2) map.entries groups

/-- A checked named group lookup supplies the exact raw private-map group
and every requested constructor member. Structural-name injectivity identifies
the key; the statement does not assume anything about display bytes. -/
theorem GroupMapReads.constructors {e map groups nm members id} {constructors : List Name}
    (h : GroupMapReads e map groups)
    (injective : ∀ a b n, Spec.CNameReads e a n → Spec.CNameReads e b n → a = b)
    (hn : Spec.CNameReads e id nm)
    (hf : groups.find? (fun p => p.1 == nm) = some (nm, members))
    (hc : ∀ name_ ∈ constructors, name_ ∈ members) :
    ∃ group, map.lookup id = some group ∧
      ∀ name_ ∈ constructors, ∃ k ∈ group.val, Spec.CNameReads e k name_ := by
  obtain ⟨⟨key, group⟩, he, hk, hm⟩ := Spec.forall₂_mem_right h (List.mem_of_find?_eq_some hf)
  obtain rfl := injective key id nm hk hn
  refine ⟨group, finite_mem_lookup he, ?_⟩
  intro name_ hn
  exact Spec.forall₂_mem_right hm (hc name_ hn)

end Kernel.Proof.Native
