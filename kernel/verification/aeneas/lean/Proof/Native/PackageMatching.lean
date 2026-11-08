import Proof.Native.PackageClosure
import Proof.Native.PinnedReading
import Proof.Reader.NameCoherence

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Successful matching selects a root through the two display-name tables,
then checks a package closed under all generated dependencies and groups.
The separate structural name comparison is retained in every member check. -/
theorem matches_checked_package {r : native.Reference} {t : term.Terms}
    {e : env.Environment} {handle : U32} (h : native.matches r t e handle = ok true) :
    ∃ text root members,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.names
        (UScalar.cast .Usize handle) = ok text ∧
      r.input.env.name_map.contents.lookup text = some root ∧
      root ∈ members ∧ CheckedPackage t e r members := by
  unfold native.matches at h
  simp only [lift, bind_ok] at h
  obtain ⟨text, htext, h⟩ := bind_eq_ok h
  obtain ⟨found, hroot, h⟩ := bind_eq_ok h
  cases found with
  | none => simp at h
  | some root =>
    dsimp! only at h
    try simp only [lift, bind_ok] at h
    obtain ⟨seen, hs, h⟩ := bind_eq_ok h
    obtain ⟨result, ht, h⟩ := bind_eq_ok h
    cases result with
    | inr _ => simp at h
    | inl unit =>
      cases unit
      have trace := matches_loop_trace _ _ _ _ _ _ _ ht
      obtain ⟨members, hm, hc⟩ := trace.closed (default_cache_empty hs)
      refine ⟨text, root, members, htext, ?_, hm root ?_, hc⟩
      · exact Result.ok_injective
          ((Terms.map_get_lookup Reader.display_eq_spec _ _).symm.trans hroot)
      · simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make, alloc.vec.Vec.val]

end Kernel.Proof.Native
