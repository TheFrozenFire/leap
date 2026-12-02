import Layered.Check.AddTyped

/-!
# Generating a Nested Inductive Block

The steps of `inductive.rs:generate_nested` on a block with nested occurrences: after the auxiliary
block is generated and its recursors restored, the original types are declared with the generated
metadata, their constructors are checked and declared, and the restored recursors are declared,
checked and given their rules.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The row `declare_inductives` installs for the family `ik.1` with index level `ik.2`, in a block whose
first type is `i0` and whose types are named `names`. -/
def NestedIndRow (i0 : inductive.Ind) (recursive : Bool) (names : List U32) (result : U32)
    (ik : inductive.Ind × U32) (d : env.Decl) : Prop :=
  ∃ (nv : alloc.vec.Vec U32) (ident : alloc.sync.Arc env.Identity), nv.val = names ∧
    d = { ik.1.d with
      kind := (env.Kind.Inductive i0.params ik.1.indices ik.1.ctors recursive ik.1.reflexive ik.1.nested nv result
        ik.2),
      identity := some ident }

theorem RowOK.nestedIndRow {t : term.Terms} {ev : env.Environment} {i0 : inductive.Ind} {recursive : Bool}
    {names : List U32} {result : U32} {ik : inductive.Ind × U32} {d : env.Decl}
    (hd : NestedIndRow i0 recursive names result ik d) (hf : DeclFacts t ev ik.1.d)
    (hres : result.val < arenaLen t.u.levels) : RowOK t ev d := by
  obtain ⟨nv, ident, -, rfl⟩ := hd
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk; exact hres
  · intro _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- `inductive::declare_inductives` loop (`inductive.rs:2973-3001`): each type's row is installed with
the generated metadata, keeping the environment invariant and the name tables. -/
theorem declare_inductives_loop_ok (inds : Slice inductive.Ind) (recursive : Bool) (result : U32)
    (names : alloc.vec.Vec U32) {t : term.Terms} {ctx : synthetic.Context} {i0 : inductive.Ind}
    (hi0 : inds.val[0]? = some i0) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp inp' : parse.Input),
      inductive.declare_inductives_loop inds iter inp recursive result names = ok (.Ok (), inp') →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      inp'.env.name_intern = inp.env.name_intern ∧
      ∃ ds, List.Forall₂ (NestedIndRow i0 recursive names.val result)
          ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n
            = some d0) ∧
        EnvOK t inp'.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.declare_inductives_loop
  intro loop ih iter inp inp' h rows hE hres hfs
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h1
    cases Result.ok_injective h1
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, [], .nil, (fun _ _ h => h), hE⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨a, -, h5⟩ := bind_eq_ok h4
    obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h5
    obtain ⟨v2, hv2, h7⟩ := bind_eq_ok h6
    obtain ⟨⟨r, e⟩, hins, h8⟩ := bind_eq_ok h7
    try simp only [Aeneas.Std.uncurry_apply_pair] at h8
    have hdd := decl_clone_eq hd
    subst d
    rw [vec_clone_ok (fun _ => rfl)] at hv hv1 hv2
    have hvv := Result.ok_injective hv
    have hvv1 := Result.ok_injective hv1
    have hvv2 := Result.ok_injective hv2
    subst v v1 v2
    have hi2' : i2 = i0 := by
      have := Layered.Nbe.slice_index_usize_eq hi2
      rw [show (0#usize : Usize).val = 0 from rfl, hi0] at this
      exact (Option.some.inj this).symm
    subst i2
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h8)).1
    | Ok _ =>
    rw [hfst] at hfs
    have hrowd : NestedIndRow i0 recursive names.val result (i1, index)
        { i1.d with
          kind := (env.Kind.Inductive i0.params i1.indices i1.ctors recursive i1.reflexive i1.nested names result
            index),
          identity := some a } := ⟨names, a, rfl, rfl⟩
    have hrow := RowOK.nestedIndRow hrowd (hfs i1 List.mem_cons_self) hres
    have hE' := hE.insert hins hrow
    obtain ⟨hnone, -, hnames, hmap, hkeys, hint⟩ := env_insert_rows hE.table hins
    obtain ⟨hinp, hn2, hm2, hk2, hi3, ds, hds, hsub2, hE2⟩ := ih iter1 { inp with env := e } inp' h8 _ hE' hres
      (fun i hi => by
        obtain ⟨h1', h2', h3'⟩ := hfs i (List.mem_cons_of_mem _ hi)
        exact ⟨h1', fun text hc ht => h2' text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3'⟩)
    refine ⟨by rw [hinp], by rw [hn2]; exact hnames, by rw [hm2]; exact hmap, by rw [hk2]; exact hkeys,
      by rw [hi3]; exact hint, _ :: ds, by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds,
      fun n d hn => ?_, by simpa using hE2⟩
    simp only [List.foldl_cons]
    refine hsub2 n d ?_
    have hne : n ≠ i1.d.name := fun he => by rw [he] at hn; rw [hn] at hnone; cases hnone
    rw [Function.update_of_ne hne]; exact hn

/-- `inductive::declare_inductives` (`inductive.rs:2973-3001`): the block's types are declared with the
generated metadata over their names, keeping the environment invariant and the name tables; only the
environment changes. -/
theorem declare_inductives_ok {ctx : synthetic.Context} {t : term.Terms} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {index_levels : Slice U32}
    {rows : U32 → Option env.Decl} {i0 : inductive.Ind}
    (h : inductive.declare_inductives inp inds recursive result index_levels = ok (.Ok (), inp'))
    (hE : EnvOK t inp.env ctx rows) (hres : result.val < arenaLen t.u.levels) (hi0 : inds.val[0]? = some i0)
    (hfs : ∀ i ∈ inds.val, DeclFacts t inp.env i.d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      inp'.env.name_intern = inp.env.name_intern ∧
      ∃ ds, List.Forall₂ (NestedIndRow i0 recursive (inds.val.map (·.d.name)) result)
          (inds.val.zip index_levels.val) ds ∧
        (∀ (n : U32) (d0 : env.Decl), rows n = some d0 →
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n
            = some d0) ∧
        EnvOK t inp'.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  unfold inductive.declare_inductives at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm
  cases Result.ok_injective hm
  obtain ⟨names, hnames, h3⟩ := bind_eq_ok h2
  have hnv : names.val = inds.val.map (·.d.name) := by
    have := collect_map_slice (g := fun i : inductive.Ind => i.d.name) (fun _ x => ⟨(), rfl⟩) hnames
    simpa [sliceRest] using this
  obtain ⟨iter, hiter, h4⟩ := bind_eq_ok h3
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨hinp, hn, hm', hk, hint, ds, hds, hsub, hE2⟩ :=
    declare_inductives_loop_ok inds recursive result names hi0 _ inp inp' h4 rows hE hres
      (by simpa [sliceRest] using hfs)
  rw [hnv] at hds
  exact ⟨hinp, hn, hm', hk, hint, ds, by simpa [sliceRest] using hds, hsub, hE2⟩

#print axioms declare_inductives_ok

end Layered.Check
