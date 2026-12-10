import Layered.Check.StageTrack
import Layered.Check.TypeFormers

/-!
# The flag of the rows an inductive block writes

`inductive::generate_inner` writes the block's families (`declare_checked_inductives`), constructors
(`declare_constructors`), recursors (`declare`, `inductive.rs:3014-3019`) and their rules (`install_rules`). Each row
copies the safety flag of a member: the families and constructors their own, the recursors their family's
(`Recursors::declarations`, `inductive.rs:1627-1666`). So when the members share one flag, every row the run writes
carries it (`WritesU`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- Every row of `ev'` is a row of `ev` or has flag `U`. -/
def WritesU (U : Bool) (ev ev' : env.Environment) : Prop :=
  ∀ n d, lookupDeclInMap ev'.decls n = Result.ok (some d) → lookupDeclInMap ev.decls n = Result.ok (some d) ∨ d.unsafe_ = U

theorem WritesU.refl (U : Bool) (ev : env.Environment) : WritesU U ev ev := fun _ _ h => .inl h

theorem WritesU.trans {U : Bool} {a b c : env.Environment} (h1 : WritesU U a b) (h2 : WritesU U b c) :
    WritesU U a c := fun n d h => by
  rcases h2 n d h with h | h
  · exact h1 n d h
  · exact .inr h

/-- A row update at `d.name` with flag `U` writes flag `U`. -/
theorem WritesU.update {U : Bool} {ev ev' : env.Environment} {R : U32 → Option env.Decl} {d : env.Decl}
    (hR : EnvRows ev R) (hR' : EnvRows ev' (Function.update R d.name (some d))) (hd : d.unsafe_ = U) :
    WritesU U ev ev' := fun n x hx => by
  have e := Result.ok_injective (hx.symm.trans (hR'.map n))
  by_cases hn : n = d.name
  · subst hn
    rw [Function.update_self] at e
    cases e
    exact .inr hd
  · rw [Function.update_of_ne hn] at e
    exact .inl (by rw [hR.map, e])

theorem WritesU.insert {U : Bool} {ev ev' : env.Environment} {R : U32 → Option env.Decl} {d : env.Decl}
    (hR : EnvRows ev R) (hi : env.Environment.insert ev d = Result.ok (.Ok (), ev')) (hd : d.unsafe_ = U) :
    WritesU U ev ev' ∧ EnvRows ev' (Function.update R d.name (some d)) ∧ ev'.names = ev.names := by
  obtain ⟨-, hR', hn, -⟩ := env_insert_rows hR hi
  exact ⟨WritesU.update hR hR' hd, hR', hn⟩

theorem WritesU.replace {U : Bool} {inp out : parse.Input} {R : U32 → Option env.Decl} {d : env.Decl}
    (hR : EnvRows inp.env R) (h : inductive.replace inp d = Result.ok out) (hd : d.unsafe_ = U) :
    WritesU U inp.env out.env ∧ EnvRows out.env (Function.update R d.name (some d)) ∧
      out.env.names = inp.env.names := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hpu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hR', hn, -⟩ := env_put_rows hR hpu rfl rfl rfl rfl rfl
  exact ⟨WritesU.update hR hR' hd, hR', hn⟩

/-- `install_inductive_metadata`'s loop writes each family's row with its own flag. -/
theorem install_inductive_metadata_loop_flags (recursive reflexive : Bool) (nested : Usize) (result : U32) (U : Bool) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok res →
      (∀ i ∈ sliceRest iter.fst, i.d.unsafe_ = U) → ∀ R, EnvRows inp.env R →
      (∃ R', EnvRows res.env R') ∧ WritesU U inp.env res.env ∧ res.env.names = inp.env.names := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h hU R hR
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, hfst, -⟩
  · simp only at h1
    cases Result.ok_injective h1
    exact ⟨⟨R, hR⟩, WritesU.refl _ _, rfl⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    iterate 5 obtain ⟨_, -, h2⟩ := bind_eq_ok h2
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h2
    have hdd := decl_clone_eq hd
    subst hdd
    obtain ⟨hw, hR', hn⟩ := WritesU.replace hR hrep (hU i1 (by rw [hfst]; exact List.mem_cons_self))
    obtain ⟨hr, hw', hn'⟩ :=
      ih _ _ _ h6 (fun i hi => hU i (by rw [hfst]; exact List.mem_cons_of_mem _ hi)) _ hR'
    exact ⟨hr, hw.trans hw', hn'.trans hn⟩

theorem install_inductive_metadata_flags {inp out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32} {U : Bool}
    {R : U32 → Option env.Decl} (hU : ∀ i ∈ inds.val, i.d.unsafe_ = U) (hR : EnvRows inp.env R)
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = Result.ok out) :
    (∃ R', EnvRows out.env R') ∧ WritesU U inp.env out.env ∧ out.env.names = inp.env.names := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  exact install_inductive_metadata_loop_flags recursive reflexive nested result U _ _ _ h2
    (fun i hi => hU i (by simpa [sliceRest] using hi)) R hR

end Layered.Check
