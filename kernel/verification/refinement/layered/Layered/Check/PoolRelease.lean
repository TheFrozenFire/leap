import Layered.Check.StorePool
import Layered.Session.CoreCalls

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Each output slot contains the result of releasing the input store at that index. -/
def PoolReleased (before after : alloc.vec.Vec nbe.Store) : Prop :=
  after.val.length = before.val.length ∧
  ∀ (k : Nat) s, after.val[k]? = some s → ∃ old, before.val[k]? = some old ∧ nbe.Store.release_values old = Result.ok s

private theorem release_loop_slots : ∀ (i : parse.Input) (j : Usize) (out : parse.Input),
    parse.Input.release_checking_memory_loop i j = Result.ok out →
    out.stores.val.length = i.stores.val.length ∧
    ∀ (k : Nat) s, out.stores.val[k]? = some s → ∃ old, i.stores.val[k]? = some old ∧
      (if k < j.val then old = s else nbe.Store.release_values old = Result.ok s) := by
  partial_induct parse.Input.release_checking_memory_loop
  intro loop ih i j out run
  dsimp only at run
  split at run
  next inside =>
    obtain ⟨⟨old, back⟩, atSlot, run⟩ := bind_eq_ok run
    obtain ⟨released, rel, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    obtain ⟨len, point⟩ := ih _ _ _ run
    obtain ⟨read, set⟩ := vec_index_mut_val atSlot
    dsimp only at len point
    have bound := (List.getElem?_eq_some_iff.mp read).1
    have succ := usize_wrapping_succ_val j bound i.stores.property
    rw [set, List.length_set] at len
    refine ⟨len, ?_⟩
    intro k s hs
    obtain ⟨mid, hm, step⟩ := point k s hs
    rw [set] at hm
    rw [succ] at step
    by_cases atJ : j.val = k
    · subst k
      rw [List.getElem?_set_self bound] at hm
      cases Option.some.inj hm
      simp only [Nat.lt_succ_self, ite_true] at step
      exact ⟨old, read, by simpa [← step] using rel⟩
    · rw [List.getElem?_set_ne atJ] at hm
      refine ⟨mid, hm, ?_⟩
      by_cases lt : k < j.val
      · simpa [lt, show k < j.val + 1 by omega] using step
      · simpa [lt, show ¬ k < j.val + 1 by omega] using step
  next outside =>
    cases Result.ok_injective run
    refine ⟨rfl, fun k s hs => ⟨s, hs, ?_⟩⟩
    have bound := (List.getElem?_eq_some_iff.mp hs).1
    have stop : i.stores.val.length ≤ j.val := by simpa using outside
    simp [show k < j.val by omega]

theorem release_loop_pool {i out : parse.Input}
    (run : parse.Input.release_checking_memory_loop i 0#usize = Result.ok out) :
    PoolReleased i.stores out.stores := by
  simpa [PoolReleased] using release_loop_slots i 0#usize out run

theorem StorePoolEntryOK.release {i rows s s'} (entry : StorePoolEntryOK i rows s)
    (rel : nbe.Store.release_values s = Result.ok s') : StorePoolEntryOK i rows s' := by
  rcases entry with ⟨gen, clear⟩ | ⟨ctx, G, gen, dead, le, same, jobs, known, env, inv, _, named⟩
  · have eq := (store_release_values_inv (clear (staticWorld i.t i.env i.context i.context.known) i.env).1 rel).2.2.2.2
    exact .inl ⟨eq.trans gen, fun W ev => ⟨(store_release_values_inv (clear W ev).1 rel).1, fun _ => rfl⟩⟩
  · obtain ⟨inv', _, _, nat, eq⟩ := store_release_values_inv inv rel
    exact .inr ⟨ctx, Ghost.init, eq.trans gen, dead, le, same, jobs, known, env, inv', fun _ => rfl,
      fun n hn => named n (nat ▸ hn)⟩

theorem PoolReleased.entries {i rows before after} (rel : PoolReleased before after)
    (valid : ∀ s ∈ before.val, StorePoolEntryOK i rows s) :
    ∀ s ∈ after.val, StorePoolEntryOK i rows s := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨old, read, run⟩ := rel.2 k _ (List.getElem?_eq_getElem hk)
  exact (valid _ (List.mem_of_getElem? read)).release run

end Layered.Check
