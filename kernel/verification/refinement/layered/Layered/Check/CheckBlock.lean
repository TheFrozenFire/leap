import Layered.Check.GenerateInnerOk

/-!
# Checking an Inductive Block

The steps of `inductive.rs:check_block` around the block's generation: the recursor names reserved
for the block's types, and the inductive metadata rows that replace the formers' rows once the block
is generated.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The metadata row `install_inductive_metadata` installs for the family `ik.1` with index level `ik.2`. -/
def MetaRow (recursive reflexive : Bool) (nested : Usize) (result : U32) (ik : inductive.Ind × U32)
    (d : env.Decl) : Prop :=
  ∃ ident : alloc.sync.Arc env.Identity, d = { ik.1.d with
    kind := (env.Kind.Inductive ik.1.params ik.1.indices ik.1.ctors recursive reflexive nested ik.1.all result ik.2),
    identity := some ident }

theorem RowOK.metaRow {t : term.Terms} {ev : env.Environment} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {ik : inductive.Ind × U32} {d : env.Decl} (hd : MetaRow recursive reflexive nested result ik d)
    (hf : DeclFacts t ev ik.1.d) (hres : result.val < arenaLen t.u.levels) : RowOK t ev d := by
  obtain ⟨ident, rfl⟩ := hd
  obtain ⟨hty, hsafe, hname⟩ := hf
  refine ⟨hty, ?_, ?_, ?_, ?_, hsafe, hname, ?_⟩
  · intro _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; cases hk; exact hres
  · intro _ _ _ hk; cases hk
  · intro _ hk; cases hk

/-- `inductive::install_inductive_metadata` loop (`inductive.rs:2925-2955`): each family's row is
replaced by its metadata row, keeping the environment invariant. -/
theorem install_inductive_metadata_loop_ok (recursive reflexive : Bool) (nested : Usize) (result : U32)
    {t : term.Terms} {ctx : synthetic.Context} :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp res : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = ok res →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
      res.env.name_keys = inp.env.name_keys ∧
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        EnvOK t res.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h rows hE hres hfs
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h1
    cases Result.ok_injective h1
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, rfl, rfl, rfl, [], .nil, hE⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨a, -, h5⟩ := bind_eq_ok h4
    obtain ⟨inp1, hrep, h6⟩ := bind_eq_ok h5
    have hdd := decl_clone_eq hd
    subst d
    rw [vec_clone_ok (fun _ => rfl)] at hv hv1
    have hvv := Result.ok_injective hv
    have hvv1 := Result.ok_injective hv1
    subst v v1
    rw [hfst] at hfs
    have hrowd : MetaRow recursive reflexive nested result (i1, index)
        { i1.d with
          kind := (env.Kind.Inductive i1.params i1.indices i1.ctors recursive reflexive nested i1.all result index),
          identity := some a } := ⟨a, rfl⟩
    have hrow := RowOK.metaRow hrowd (hfs i1 List.mem_cons_self) hres
    obtain ⟨hE1, hinp1⟩ := EnvOK.replace hE hrep hrow
    obtain ⟨-, hnames, hmap, hkeys, -⟩ := replace_rows hE.table hrep
    obtain ⟨hres', hn2, hm2, hk2, ds, hds, hE2⟩ := ih iter1 inp1 res h6 _ hE1 hres (fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hfs i (List.mem_cons_of_mem _ hi)
      exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
    refine ⟨by rw [hres', hinp1], by rw [hn2, hnames], by rw [hm2, hmap], by rw [hk2, hkeys], _ :: ds,
      by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds, by simpa using hE2⟩

/-- `inductive::install_inductive_metadata` (`inductive.rs:2925-2955`): the formers' rows are replaced by
their metadata rows, keeping the environment invariant, and only the environment changes. -/
theorem install_inductive_metadata_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {index_levels : Slice U32} {rows : U32 → Option env.Decl}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = ok inp')
    (hE : EnvOK t inp.env ctx rows) (hres : result.val < arenaLen t.u.levels)
    (hfs : ∀ i ∈ inds.val, DeclFacts t inp.env i.d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) (inds.val.zip index_levels.val) ds ∧
        EnvOK t inp'.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  obtain ⟨hinp, hn, hm, hk, ds, hds, hE2⟩ :=
    install_inductive_metadata_loop_ok recursive reflexive nested result _ inp inp' h2 rows hE hres
      (by simpa [sliceRest] using hfs)
  exact ⟨hinp, hn, hm, hk, ds, by simpa [sliceRest] using hds, hE2⟩

#print axioms install_inductive_metadata_ok

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`): each type gets a recursor name,
interned into the environment, and only the environment changes. -/
theorem reserved_recursor_names_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = ok out →
      out.1.val.length = recnames.val.length + (sliceRest iter).length ∧ out.2 = { inp with env := out.2.env } ∧
      DeclsKept inp.env out.2.env ∧ NamesGrow inp.env out.2.env ∧ NamesKeep inp.env out.2.env ∧
      NewCells inp.env out.2.env := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, DeclsKept.refl _, NamesGrow.refl _, NamesKeep.refl _, NewCells.refl _⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hsn
    obtain ⟨hlen, hout, hk2, hg2, hkeep2, hc2⟩ := ih iter1 { inp with env := e } recnames1 out h3
    refine ⟨?_, by rw [hout], hk.trans hk2, hg.trans hg2, hkeep.trans hkeep2, hc.trans hkeep hc2 hkeep2⟩
    rw [hlen, Layered.Nbe.vec_push hpush, hcons]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`): one recursor name per type, interned
into the environment, which keeps the environment invariant; only the environment changes. -/
theorem reserved_recursor_names_ok {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = ok (recnames, inp')) (hE : EnvOK t inp.env ctx rows) :
    recnames.val.length = names.val.length ∧ inp' = { inp with env := inp'.env } ∧
      ArenaExtends inp.env.names inp'.env.names ∧ EnvOK t inp'.env ctx rows := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hlen, hout, hk, hg, hkeep, hc⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  exact ⟨by simpa [sliceRest, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hlen, hout,
    (hkeep hE.namesWF).2, hE.intern hk hg hkeep hc⟩

#print axioms reserved_recursor_names_ok

end Layered.Check
