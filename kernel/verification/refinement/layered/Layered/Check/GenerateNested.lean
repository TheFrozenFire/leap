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

/-- `Nested::check_original_ctors` (`inductive.rs:2560-2590`) checks the original constructors on a fresh
checker over the input: only the terms, which grow and keep their invariants, and the checking store
change. -/
def OriginalCtorsFrame : Prop :=
  ∀ (nst : inductive.Nested) (inp inp' : parse.Input) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (result : U32),
    inductive.Nested.check_original_ctors nst inp inds ctors result = ok (.Ok (), inp') →
    inp' = { inp with t := inp'.t, checks := inp'.checks } ∧ TermsGrow inp.t inp'.t

/-- `Nested::check_occurrences` (`inductive.rs:2592-2640`) checks the nested occurrences on a checker
continuing from the nested pass's locals: only the terms, which grow and keep their invariants, and the
checking store change. -/
def OccurrencesFrame : Prop :=
  ∀ (nst : inductive.Nested) (inp inp' : parse.Input),
    inductive.Nested.check_occurrences nst inp = ok (.Ok (), inp') →
    inp' = { inp with t := inp'.t, checks := inp'.checks } ∧ TermsGrow inp.t inp'.t

/-- `inductive::check_all_restored` (`inductive.rs:2845-2860`) checks the restored recursors' types and
rule right-hand sides on fresh checkers: only the terms, which grow and keep their invariants, and the
checking store change. -/
def RestoredFrame : Prop :=
  ∀ (inp inp' : parse.Input) (restored : Slice env.Decl),
    inductive.check_all_restored inp restored = ok (.Ok (), inp') →
    inp' = { inp with t := inp'.t, checks := inp'.checks } ∧ TermsGrow inp.t inp'.t

/-- The tail of `inductive::generate_nested` on a nested block (`inductive.rs:2885-2917`): on the input
the auxiliary generation leaves, with a fresh checking store, the original types are declared with the
generated metadata, their constructors are checked and declared, and the restored recursors are
declared without rules, checked, and given their rules. The output's environment holds exactly the
input's rows, the metadata rows, the constructors' rows and the restored recursors. -/
theorem generate_nested_tail_ok (hOC : OriginalCtorsFrame) (hOcc : OccurrencesFrame) (hRS : RestoredFrame)
    (hccr : ComputationRulesFrame) {rows : U32 → Option env.Decl} {input4 input5 input6 input7 input8 input9
      input10 input11 input12 : parse.Input} {nst : inductive.Nested} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursive : Bool} {result : U32} {ils : alloc.vec.Vec U32}
    {restored v : alloc.vec.Vec env.Decl} {s1 : nbe.Store} {i0 : inductive.Ind}
    (hok4 : StoreOK input4.t.u.levels input4.t.scope) (hlw4 : LevelArenaWF input4.t.u.levels)
    (hinst4 : InstOK input4.t) (hE4 : EnvOK input4.t input4.env synthetic.Context.LIVE rows)
    (hres : result.val < arenaLen input4.t.u.levels) (hi0 : inds.val[0]? = some i0)
    (hfs : ∀ i ∈ inds.val, DeclFacts input4.t input4.env i.d)
    (hcfs : ∀ c ∈ ctors.val, DeclFacts input4.t input4.env c.d ∧ c.fields.val ≤ 2 ^ 32)
    (hdi : inductive.declare_inductives { input4 with checks := s1 } inds recursive result
      (alloc.vec.Vec.deref ils) = ok (.Ok (), input5))
    (hoc : inductive.Nested.check_original_ctors nst input5 inds ctors result = ok (.Ok (), input6))
    (hocc : inductive.Nested.check_occurrences nst input6 = ok (.Ok (), input7))
    (hdc : inductive.declare_constructors input7 ctors i0.params = ok (.Ok (), input8))
    (hwr : inductive.without_rules (alloc.vec.Vec.deref restored) = ok v)
    (hdcl : inductive.declare input8 (alloc.vec.Vec.deref v) = ok (.Ok (), input9))
    (hcar : inductive.check_all_restored input9 (alloc.vec.Vec.deref restored) = ok (.Ok (), input10))
    (hcr : inductive.check_computation_rules input10 (alloc.vec.Vec.deref restored) = ok (.Ok (), input11))
    (hir : inductive.install_rules input11 (alloc.vec.Vec.deref restored) = ok input12)
    (hrows : ∀ d ∈ restored.val, RowOK input8.t input8.env d) :
    ∃ ds, List.Forall₂ (NestedIndRow i0 recursive (inds.val.map (·.d.name)) result) (inds.val.zip ils.val) ds ∧
      TermsGrow input4.t input12.t ∧ input12.env.names = input4.env.names ∧
      input12.env.name_map = input4.env.name_map ∧ input12.env.name_keys = input4.env.name_keys ∧
      input12.env.name_intern = input4.env.name_intern ∧
      (∀ W, StoreInv W Ghost.init input12.checks input12.env) ∧
      (∀ (n : U32) (d0 : env.Decl), rows n = some d0 → (restored.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) n
          = some d0) ∧
      EnvOK input12.t input12.env synthetic.Context.LIVE (restored.val.foldl
        (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) := by
  -- the types
  obtain ⟨hinp5, hn5, hm5, hk5, hi5, ds, hds, hsub5, hE5⟩ := declare_inductives_ok hdi hE4 hres hi0 hfs
  rw [vec_deref_val] at hds
  have ht5 : input5.t = input4.t := by rw [hinp5]
  -- the original constructors and the nested occurrences
  obtain ⟨hinp6, hg6⟩ := hOC _ _ _ _ _ _ hoc
  obtain ⟨hinp7, hg7⟩ := hOcc _ _ _ hocc
  have hg47 : TermsGrow input4.t input7.t := by rw [← ht5]; exact hg6.trans hg7
  obtain ⟨hok7, hlw7, hinst7, hxN7, hxL7⟩ := hg47 hok4 hlw4 hinst4
  have hev7 : input7.env = input5.env := by rw [hinp7, hinp6]
  have hE7 : EnvOK input7.t input7.env synthetic.Context.LIVE
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
    rw [hev7]; exact hE5.grow hxN7 hlw4.mem hlw7.mem hxL7
  have hnm7 : input7.env.names = input4.env.names := by rw [hev7, hn5]
  -- the constructors
  obtain ⟨hinp8, hn8, hm8, hk8, hi8, hsub8, hE8⟩ := declare_constructors_ok hdc hE7 (fun c hc => by
    obtain ⟨⟨⟨raw, hr, h0⟩, h2, h3⟩, h4⟩ := hcfs c hc
    exact ⟨⟨⟨raw, hr.mono hxN7, h0⟩, fun text hc' ht => h2 text (by rw [← hnm7]; exact hc') ht,
      by rw [hnm7]; exact h3⟩, h4⟩)
  have ht8 : input8.t = input7.t := by rw [hinp8]
  -- the restored recursors
  have hv : (alloc.vec.Vec.deref v).val = restored.val.map clearRules := by
    rw [vec_deref_val, without_rules_val hwr, vec_deref_val]
  rw [← ht8] at hE8
  obtain ⟨hinp9, hn9, hm9, hk9, hi9, hnot9, hE9⟩ := declare_ok hdcl hE8 (fun d hd => by
    rw [hv] at hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
    exact (hrows d0 (by simpa [vec_deref_val] using hd0)).clear_rules)
  have ht9 : input9.t = input8.t := by rw [hinp9]
  obtain ⟨hinp10, hg10⟩ := hRS _ _ _ hcar
  have hok9 : StoreOK input9.t.u.levels input9.t.scope := by rw [ht9, ht8]; exact hok7
  have hlw9 : LevelArenaWF input9.t.u.levels := by rw [ht9, ht8]; exact hlw7
  have hinst9 : InstOK input9.t := by rw [ht9, ht8]; exact hinst7
  obtain ⟨hok10, hlw10, hinst10, hxN10, hxL10⟩ := hg10 hok9 hlw9 hinst9
  obtain ⟨hinp11, hok11, hlw11, hinst11, hxN11, hxL11⟩ := hccr _ _ _ hcr hok10 hlw10 hinst10
  have hev11 : input11.env = input9.env := by rw [hinp11, hinp10]
  have hxN811 : ArenaExtends input8.t.scope.nodes input11.t.scope.nodes := by
    rw [← ht9]; exact hxN10.trans hxN11
  have hxL811 : ArenaExtends input8.t.u.levels input11.t.u.levels := by
    rw [← ht9]; exact hxL10.trans hxL11
  have hlw8 : LevelArenaWF input8.t.u.levels := by rw [ht8]; exact hlw7
  have hE11 : EnvOK input11.t input11.env synthetic.Context.LIVE
      ((alloc.vec.Vec.deref v).val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
        Function.update r d.name (some d))
        (ctors.val.foldl
          (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) => Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))) := by
    rw [hev11]
    exact hE9.grow hxN811 hlw8.mem hlw11.mem hxL811
  have hnm11 : input11.env.names = input8.env.names := by rw [hev11, hn9]
  obtain ⟨ht12, hn12, hm12, hk12, hi12, hst12, hE12⟩ := install_rules_ok hir hE11 (fun d hd =>
    (hrows d (by simpa [vec_deref_val] using hd)).mono hxN811 hlw8.mem hlw11.mem hxL811 hnm11)
  rw [hv, vec_deref_val, foldl_update_clearRules] at hE12
  have hgout : TermsGrow input4.t input12.t := by
    rw [ht12]
    refine hg47.trans ?_
    rw [← ht8, ← ht9]
    exact hg10.trans fun hok hlw hinst => (let ⟨_, a, b, c, d, e⟩ := hccr _ _ _ hcr hok hlw hinst; ⟨a, b, c, d, e⟩)
  refine ⟨ds, hds, hgout, by rw [hn12, hev11, hn9, hn8, hev7, hn5], by rw [hm12, hev11, hm9, hm8, hev7, hm5],
    by rw [hk12, hev11, hk9, hk8, hev7, hk5], by rw [hi12, hev11, hi9, hi8, hev7, hi5],
    fun W => (store_default_inv hst12).1, fun n d0 hd0 => ?_, by rw [ht12]; exact hE12⟩
  have hnm := hnot9 n d0 (hsub8 n d0 (hsub5 n d0 hd0))
  rw [hv, List.map_map] at hnm
  simp only [Function.comp_def, clearRules_name] at hnm
  rw [foldl_update_not_mem restored.val _ hnm]
  exact hsub8 n d0 (hsub5 n d0 hd0)

#print axioms generate_nested_tail_ok

end Layered.Check
