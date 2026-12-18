import Layered.Nbe.TableHas
import LeapRefinement.Models.Host

/-! # References in the reduction copy plan

A plan reference either retains a prefix handle or names a particular earlier
plan item. The order and multiplicity of the input handles are preserved. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

abbrev Index := std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global

theorem plan_index_mem {index : Index} {v : U32} {i : Usize}
    (call : nbe.region.plan_index index v = ok i) : (v, i) ∈ index.contents.entries := by
  unfold nbe.region.plan_index at call
  obtain ⟨entry, get, call⟩ := bind_eq_ok call
  cases entry with
  | none => simp [core.option.Option.expect, ofOption] at call
  | some j =>
    cases Result.ok_injective call
    have borrow : KernelModel.BorrowSpec (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 id :=
      ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩
    have spec := KernelModel.map_get_spec core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 id borrow index v
    rw [get, WP.spec_ok] at spec
    obtain ⟨⟨k, _⟩, found, rfl⟩ := Option.map_eq_some_iff.mp spec.symm
    have key : k = v := by simpa using List.find?_some found
    exact key ▸ List.mem_of_find?_eq_some found

/-- Only references issued for a given input slot can stand for that slot. -/
def Planned (mark : Usize) (atIndex : nbe.V → Usize → Prop) (v : nbe.V) : nbe.region.ValRef → Prop
  | .Pre w => UScalar.cast .Usize v < mark ∧ v = w
  | .Plan i => atIndex v i

private theorem plan_values_loop {index : Index} {mark : Usize} {atIndex : nbe.V → Usize → Prop}
    (known : ∀ v i, (v, i) ∈ index.contents.entries → atIndex v i) :
    ∀ iter refs out, nbe.region.plan_values_loop index iter mark refs = ok out →
      ∃ rest, out.val = refs.val ++ rest ∧
        List.Forall₂ (Planned mark atIndex) (iter.slice.val.drop iter.i) rest := by
  partial_induct nbe.region.plan_values_loop
  intro loop ih iter refs out call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold core.slice.iter.IteratorSliceIter.next at step
  split at step
  · rename_i bound
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨ref, planned, call⟩ := bind_eq_ok call
    obtain ⟨more, pushed, call⟩ := bind_eq_ok call
    obtain ⟨rest, eq, tail⟩ := ih _ _ _ call
    have lt : iter.i < iter.slice.val.length := by simpa [Slice.len] using bound
    rw [List.drop_eq_getElem_cons lt]
    refine ⟨ref :: rest, by rw [eq, vec_push pushed, List.append_assoc]; rfl, .cons ?_ tail⟩
    split at planned
    · cases Result.ok_injective planned
      exact ⟨by assumption, rfl⟩
    · obtain ⟨i, hit, planned⟩ := bind_eq_ok planned
      cases Result.ok_injective planned
      exact known _ _ (plan_index_mem hit)
  · rename_i done
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    have endOfInput : iter.slice.val.length ≤ iter.i := by simpa [Slice.len] using done
    rw [List.drop_eq_nil_of_le endOfInput]
    exact ⟨[], (List.append_nil _).symm, .nil⟩

theorem plan_values {index : Index} {mark : Usize} {atIndex : nbe.V → Usize → Prop}
    {values : Slice nbe.V} {out : alloc.vec.Vec nbe.region.ValRef}
    (known : ∀ v i, (v, i) ∈ index.contents.entries → atIndex v i)
    (call : nbe.region.plan_values values mark index = ok out) :
    List.Forall₂ (Planned mark atIndex) values.val out.val := by
  unfold nbe.region.plan_values at call
  obtain ⟨iter, start, call⟩ := bind_eq_ok call
  cases Result.ok_injective start
  obtain ⟨_, eq, matches'⟩ := plan_values_loop known _ _ _ call
  rw [eq]
  exact matches'

def Resolved (installed : Slice nbe.V) : nbe.region.ValRef → nbe.V → Prop
  | .Pre v, w => v = w
  | .Plan i, w => installed.val[i.val]? = some w

theorem planned_resolved {mark : Usize} {atIndex : nbe.V → Usize → Prop} {installed : Slice nbe.V}
    {copy : nbe.V → nbe.V → Prop} {v w : nbe.V} {ref : nbe.region.ValRef}
    (kept : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (moved : ∀ x i y, atIndex x i → installed.val[i.val]? = some y → copy x y)
    (plan : Planned mark atIndex v ref) (read : Resolved installed ref w) : copy v w := by
  cases ref with
  | Pre x =>
    obtain ⟨lt, rfl⟩ := plan
    exact (show v = w from read) ▸ kept v lt
  | Plan i => exact moved v i w plan read

private theorem resolve_loop (installed : Slice nbe.V) :
    ∀ iter values out, nbe.region.resolve_values_loop installed iter values = ok out →
      ∃ rest, out.val = values.val ++ rest ∧ List.Forall₂ (Resolved installed) iter.val rest := by
  partial_induct nbe.region.resolve_values_loop
  intro loop ih iter values out call
  dsimp only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · rename_i empty
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    rw [empty]
    exact ⟨[], (List.append_nil _).symm, .nil⟩
  · rename_i ref tail cons
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨w, read, call⟩ := bind_eq_ok call
    obtain ⟨more, pushed, call⟩ := bind_eq_ok call
    obtain ⟨rest, eq, matches'⟩ := ih _ _ _ call
    rw [cons]
    refine ⟨w :: rest, by rw [eq, vec_push pushed, List.append_assoc]; rfl, .cons ?_ ?_⟩
    · cases ref with
      | Pre v => exact Result.ok_injective read
      | Plan i =>
        change Slice.index_usize installed i = ok w at read
        unfold Slice.index_usize at read
        cases hit : installed[i]? with
        | none => rw [hit] at read; exact absurd read (by simp)
        | some y =>
          rw [hit] at read
          cases Result.ok_injective read
          exact hit
    · simpa only [alloc.vec.Vec.from_val] using matches'

theorem resolve_values {installed : Slice nbe.V} {refs : alloc.vec.Vec nbe.region.ValRef}
    {out : alloc.vec.Vec nbe.V} (call : nbe.region.resolve_values refs installed = ok out) :
    List.Forall₂ (Resolved installed) refs.val out.val := by
  unfold nbe.region.resolve_values at call
  obtain ⟨iter, start, call⟩ := bind_eq_ok call
  cases Result.ok_injective start
  obtain ⟨_, eq, matches'⟩ := resolve_loop _ _ _ _ call
  rw [eq]
  exact matches'

/-- A successful resolution preserves the pointwise copy relation on the whole
vector, including duplicated references and mixed prefix/suffix dependencies. -/
theorem resolve_copies {mark : Usize} {atIndex : nbe.V → Usize → Prop} {installed : Slice nbe.V}
    {copy : nbe.V → nbe.V → Prop} {xs : List nbe.V} {refs : alloc.vec.Vec nbe.region.ValRef}
    {out : alloc.vec.Vec nbe.V}
    (kept : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (moved : ∀ x i y, atIndex x i → installed.val[i.val]? = some y → copy x y)
    (plan : List.Forall₂ (Planned mark atIndex) xs refs.val)
    (call : nbe.region.resolve_values refs installed = ok out) : List.Forall₂ copy xs out.val := by
  have resolved := resolve_values call
  suffices ∀ vs rs ws, List.Forall₂ (Planned mark atIndex) vs rs →
      List.Forall₂ (Resolved installed) rs ws → List.Forall₂ copy vs ws from
    this xs refs.val out.val plan resolved
  intro vs rs ws left
  induction left generalizing ws with
  | nil => intro right; cases right; exact .nil
  | cons h _ ih =>
    intro right
    cases right with
    | cons h' tail => exact .cons (planned_resolved kept moved h h') (ih _ tail)

/-- Only the owner's live roots are returned to its caller. The remainder is
reserved for the retention hints and scratch entries. -/
theorem live_prefix {copy : nbe.V → nbe.V → Prop} {live extra output : List nbe.V}
    (h : List.Forall₂ copy (live ++ extra) output) :
    List.Forall₂ copy live (output.take live.length) ∧ List.Forall₂ copy extra (output.drop live.length) := by
  induction live generalizing output with
  | nil => exact ⟨.nil, h⟩
  | cons x xs ih =>
    cases h with
    | cons head tail =>
      obtain ⟨first, last⟩ := ih tail
      exact ⟨.cons head first, last⟩

end Layered.Nbe.Physical.Region
