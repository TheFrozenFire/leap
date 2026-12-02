import Layered.Check.GenerateInnerOk

/-!
# Checking an Inductive Block

The steps of `inductive.rs:check_block` around the block's generation: the string literal checks,
which keep the environment, the terms and the checking store; the recursor names reserved for the
block's types; and the inductive metadata rows that replace the formers' rows once the block is
generated.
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

/-- The input an early-exit loop over an input ends with. -/
def litOut : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) →
    parse.Input
  | .inl i => i
  | .inr p => p.2

/-- An input step keeps the environment, the terms and the checking store. -/
def InputFrame (i i' : parse.Input) : Prop := i'.env = i.env ∧ i'.t = i.t ∧ i'.checks = i.checks

theorem InputFrame.refl (i : parse.Input) : InputFrame i i := ⟨rfl, rfl, rfl⟩

theorem InputFrame.trans {a b c : parse.Input} (h1 : InputFrame a b) (h2 : InputFrame b c) : InputFrame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem string_literal_support_input {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputFrame.refl _)

theorem check_string_literals_loop_input (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = ok s → InputFrame i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact InputFrame.refl _ | exact string_literal_support_input ‹_›)
    | exact ih _ _ _ h

/-- `Input::check_string_literals` keeps the environment, the terms and the checking store. -/
theorem check_string_literals_input {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact InputFrame.refl _
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨_, -, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_input _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_input :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_input (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = ok s → InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputFrame.refl _)
    | exact (check_string_literals_input ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_input ‹_›)

theorem check_block_literals_loop1_input :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = ok s →
      InputFrame input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputFrame.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_input hcs
    obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h3
      exact hf
    | Ok _ =>
      simp only at hs1
      split at hs1
      · obtain ⟨_, -, hs2⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2', hs3⟩ := bind_eq_ok hs2
        have hf2 := check_block_literals_rules_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s2 hs2'
        cases s2 with
        | inl input2 =>
          cases Result.ok_injective hs3
          exact hf.trans (hf2.trans (ih _ _ _ s h3))
        | inr p =>
          cases Result.ok_injective hs3
          cases Result.ok_injective h3
          exact hf.trans hf2
      · cases Result.ok_injective hs1
        exact hf.trans (ih _ _ _ s h3)

/-- `inductive::check_block_literals` (`inductive.rs:640-655`) keeps the environment, the terms and the
checking store. -/
theorem check_block_literals_input {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = ok (r, input')) : InputFrame input input' := by
  unfold inductive.check_block_literals at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hf := check_block_literals_loop0_input _ _ s hs
  cases s with
  | inr p => cases Result.ok_injective h1; exact hf
  | inl input1 =>
    simp only at h1
    cases recursors with
    | Generated => cases Result.ok_injective h1; exact hf
    | Export recs =>
      simp only at h1
      obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hf1 := check_block_literals_loop1_input _ _ _ s1 hs1
      cases s1 with
      | inl input2 => cases Result.ok_injective h3; exact hf.trans hf1
      | inr p => cases Result.ok_injective h3; exact hf.trans hf1

#print axioms check_block_literals_input

end Layered.Check
