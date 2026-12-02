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

private theorem map_err_eq {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {r : core.result.Result T E} {op : O} {r' : core.result.Result T F}
    (h : core.result.Result.map_err inst r op = ok r') (v : T) (hv : r' = .Ok v) : r = .Ok v := by
  unfold core.result.Result.map_err at h
  cases r with
  | Ok w => rw [hv] at h; cases Result.ok_injective h; rfl
  | Err e =>
    obtain ⟨f, _, h⟩ := bind_eq_ok h
    rw [hv] at h; cases Result.ok_injective h

/-- `inductive::generate_auxiliary` (`inductive.rs:2869-2885`): the auxiliary block is generated by
`generate_inner`, its container levels are checked, and the generated recursors are restored; the index
levels returned are the original types'. -/
theorem generate_auxiliary_split {inp out : parse.Input} {nst : inductive.Nested} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)}
    {recursive reflexive : Bool} {res : U32} {ils : alloc.vec.Vec U32} {restored : alloc.vec.Vec env.Decl}
    (h : inductive.generate_auxiliary inp nst inds ctors auxrecnames recmap =
      ok (.Ok (recursive, reflexive, res, ils, restored), out)) :
    ∃ (inpA inpB : parse.Input) (generated : alloc.vec.Vec env.Decl) (ilsA : alloc.vec.Vec U32),
      inductive.generate_inner inp (alloc.vec.Vec.deref nst.inds) (alloc.vec.Vec.deref nst.ctors) auxrecnames
        = ok (.Ok (generated, recursive, reflexive, res, ilsA), inpA) ∧
      inductive.Nested.check_container_levels nst inpA res (alloc.vec.Vec.deref ilsA) = ok (.Ok (), inpB) ∧
      ils.val = ilsA.val.take inds.val.length ∧
      inductive.Nested.restore_recursors nst inpB generated recmap = ok (.Ok restored, out) := by
  unfold inductive.generate_auxiliary at h
  obtain ⟨⟨ra, inpA⟩, hgen, g1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at g1
  obtain ⟨ra1, hmeA, g2⟩ := bind_eq_ok g1
  cases ra1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective g2)).1
  | Ok valA =>
  obtain ⟨generated, rec1, refl1, res1, ilsA⟩ := valA
  have hra := map_err_eq hmeA _ rfl
  subst hra
  try simp only at g2
  obtain ⟨⟨rb, inpB⟩, hccl, g3⟩ := bind_eq_ok g2
  try simp only [Aeneas.Std.uncurry_apply_pair] at g3
  cases rb with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective g3)).1
  | Ok ub =>
  cases ub
  try simp only at g3
  obtain ⟨s3, hs3, g4⟩ := bind_eq_ok g3
  obtain ⟨ils1, hils1, g5⟩ := bind_eq_ok g4
  obtain ⟨⟨rc, inpC⟩, hrr, g6⟩ := bind_eq_ok g5
  try simp only [Aeneas.Std.uncurry_apply_pair] at g6
  obtain ⟨rc1, hmeC, g7⟩ := bind_eq_ok g6
  cases rc1 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective g7)).1
  | Ok val1 =>
  have hrc := map_err_eq hmeC _ rfl
  subst hrc
  try simp only at g7
  have g8 := Result.ok_injective g7
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at g8
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := g8
  have hs3v : s3.val = ilsA.val.take inds.val.length := by
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hs3
    split at hs3
    · cases Result.ok_injective hs3; simp [List.slice, Slice.len]; rfl
    · simp at hs3
  have hilsv : ils1.val = s3.val := by
    have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s3 (fun _ _ => rfl)
    rw [hils1, WP.spec_ok] at hsp
    rw [hsp]; rfl
  exact ⟨inpA, inpB, generated, ilsA, generate_ok hgen, hccl, by rw [hilsv, hs3v], hrr⟩

#print axioms generate_auxiliary_split

/-- `inductive::generate_nested` (`inductive.rs:2886-2935`) on a block of generated recursors in which the
nested pass finds nested occurrences: the auxiliary types record their count, the auxiliary recursor
names are chosen, and the auxiliary block is generated under saved declarations, after which the
declarations are the saved ones while the names and terms are the auxiliary run's; then the original
block is declared by the steps of `generate_nested_tail_ok`, with the restored recursors as its
recursors. -/
theorem generate_nested_split {input out inp1 inp2 : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recnames : Slice U32} {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {nested : Usize} {res : U32} {ils : alloc.vec.Vec U32}
    {nst nst1 : inductive.Nested}
    (h : inductive.generate_nested input inds ctors recnames .Generated =
      ok (.Ok (decls, recursive, reflexive, nested, res, ils), out))
    (hnew : inductive.Nested.new input inds ctors = ok (.Ok nst, inp1))
    (hrc : inductive.Nested.replace_ctors nst inp1 = ok (.Ok (), nst1, inp2)) (hmap : nst1.mapping.val ≠ []) :
    ∃ (nst2 : inductive.Nested) (auxrecnames : alloc.vec.Vec U32) (recmap : alloc.vec.Vec (U32 × U32))
      (input3 inp0 inpA inpB inpC input4 input5 input6 input7 input8 input9 input10 input11 : parse.Input)
      (generated : alloc.vec.Vec env.Decl) (ilsA : alloc.vec.Vec U32) (s1 : nbe.Store) (v : alloc.vec.Vec env.Decl)
      (i0 : inductive.Ind),
      nested.val = nst1.mapping.val.length ∧
      inductive.Nested.set_nested_count nst1 nested = ok nst2 ∧
      inductive.Nested.recursor_names nst2 inp2 inds recnames = ok (.Ok (auxrecnames, recmap), input3) ∧
      inp0.env.decls = input3.env.decls ∧ inp0.env.checking_cache = input3.env.checking_cache ∧
      inp0.env.names = input3.env.names ∧ inp0.env.name_map = input3.env.name_map ∧
      inp0.env.name_keys = input3.env.name_keys ∧ inp0.env.name_intern = input3.env.name_intern ∧
      inp0.t = input3.t ∧ inp0.checks = input3.checks ∧
      inductive.generate_inner inp0 (alloc.vec.Vec.deref nst2.inds) (alloc.vec.Vec.deref nst2.ctors)
        (alloc.vec.Vec.deref auxrecnames) = ok (.Ok (generated, recursive, reflexive, res, ilsA), inpA) ∧
      inductive.Nested.check_container_levels nst2 inpA res (alloc.vec.Vec.deref ilsA) = ok (.Ok (), inpB) ∧
      ils.val = ilsA.val.take inds.val.length ∧
      inductive.Nested.restore_recursors nst2 inpB generated (alloc.vec.Vec.deref recmap) = ok (.Ok decls, inpC) ∧
      input4.env.decls = input3.env.decls ∧ input4.env.checking_cache = none ∧
      input4.env.names = inpC.env.names ∧ input4.env.name_map = inpC.env.name_map ∧
      input4.env.name_keys = inpC.env.name_keys ∧ input4.env.name_intern = inpC.env.name_intern ∧
      input4.t = inpC.t ∧ input4.checks = inpC.checks ∧
      nbe.Store.Insts.CoreDefaultDefault.default = ok s1 ∧ inds.val[0]? = some i0 ∧
      inductive.declare_inductives { input4 with checks := s1 } inds recursive res
        (alloc.vec.Vec.deref ils) = ok (.Ok (), input5) ∧
      inductive.Nested.check_original_ctors nst2 input5 inds ctors res = ok (.Ok (), input6) ∧
      inductive.Nested.check_occurrences nst2 input6 = ok (.Ok (), input7) ∧
      inductive.declare_constructors input7 ctors i0.params = ok (.Ok (), input8) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = ok v ∧
      inductive.declare input8 (alloc.vec.Vec.deref v) = ok (.Ok (), input9) ∧
      inductive.check_all_restored input9 (alloc.vec.Vec.deref decls) = ok (.Ok (), input10) ∧
      inductive.check_computation_rules input10 (alloc.vec.Vec.deref decls) = ok (.Ok (), input11) ∧
      inductive.install_rules input11 (alloc.vec.Vec.deref decls) = ok out := by
  unfold inductive.generate_nested at h
  obtain ⟨⟨r, inp1'⟩, hnew', h1⟩ := bind_eq_ok h
  rw [hnew] at hnew'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnew')
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  obtain ⟨⟨r1, nst1', inp2'⟩, hrc', h2⟩ := bind_eq_ok h1
  rw [hrc] at hrc'
  obtain ⟨rfl, hrc2⟩ := Prod.mk.inj (Result.ok_injective hrc')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrc2
  try simp only [Aeneas.Std.uncurry_apply_pair] at h2
  obtain ⟨r2, -, h3⟩ := bind_eq_ok h2
  cases r2 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h3)).1
  | Ok _ =>
  simp only at h3
  obtain ⟨s, hs, h4⟩ := bind_eq_ok h3
  cases Result.ok_injective hs
  simp only at h4
  have hne : ¬ alloc.vec.Vec.len nst1.mapping = 0#usize := fun he => hmap (List.eq_nil_of_length_eq_zero (by
    have := congrArg UScalar.val he
    change nst1.mapping.val.length = (0#usize).val at this
    exact this))
  simp only [hne, ↓reduceIte] at h4
  obtain ⟨nst2, hsnc, h5⟩ := bind_eq_ok h4
  obtain ⟨⟨r3, input3⟩, hrn, h6⟩ := bind_eq_ok h5
  try simp only [Aeneas.Std.uncurry_apply_pair] at h6
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h6)).1
  | Ok val2 =>
  obtain ⟨auxrecnames, recmap⟩ := val2
  try simp only at h6
  obtain ⟨⟨r4, input4⟩, hws, h7⟩ := bind_eq_ok h6
  try simp only [Aeneas.Std.uncurry_apply_pair] at h7
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h7)).1
  | Ok val3 =>
  obtain ⟨rec4, refl4, res4, ils4, restored⟩ := val3
  try simp only at h7
  obtain ⟨s1, hs1, h8⟩ := bind_eq_ok h7
  obtain ⟨⟨r5, input5⟩, hdi, h9⟩ := bind_eq_ok h8
  try simp only [Aeneas.Std.uncurry_apply_pair] at h9
  obtain ⟨r6, hme6, h10⟩ := bind_eq_ok h9
  cases r6 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h10)).1
  | Ok u6 =>
  cases u6
  have e5 := map_err_eq hme6 () rfl
  subst e5
  try simp only at h10
  obtain ⟨⟨r7, input6⟩, hoc, h11⟩ := bind_eq_ok h10
  try simp only [Aeneas.Std.uncurry_apply_pair] at h11
  obtain ⟨r8, hme8, h12⟩ := bind_eq_ok h11
  cases r8 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h12)).1
  | Ok u8 =>
  cases u8
  have e7 := map_err_eq hme8 () rfl
  subst e7
  try simp only at h12
  obtain ⟨⟨r9, input7⟩, hocc, h13⟩ := bind_eq_ok h12
  try simp only [Aeneas.Std.uncurry_apply_pair] at h13
  obtain ⟨r10, hme10, h14⟩ := bind_eq_ok h13
  cases r10 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h14)).1
  | Ok u10 =>
  cases u10
  have e9 := map_err_eq hme10 () rfl
  subst e9
  try simp only at h14
  obtain ⟨i0, hi0, h15⟩ := bind_eq_ok h14
  obtain ⟨⟨r11, input8⟩, hdc, h16⟩ := bind_eq_ok h15
  try simp only [Aeneas.Std.uncurry_apply_pair] at h16
  obtain ⟨r12, hme12, h17⟩ := bind_eq_ok h16
  cases r12 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h17)).1
  | Ok u12 =>
  cases u12
  have e11 := map_err_eq hme12 () rfl
  subst e11
  try simp only at h17
  obtain ⟨r13, -, h18⟩ := bind_eq_ok h17
  obtain ⟨r14, -, h19⟩ := bind_eq_ok h18
  cases r14 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h19)).1
  | Ok _ =>
  try simp only at h19
  obtain ⟨v, hwr, h20⟩ := bind_eq_ok h19
  obtain ⟨⟨r15, input9⟩, hdcl, h21⟩ := bind_eq_ok h20
  try simp only [Aeneas.Std.uncurry_apply_pair] at h21
  obtain ⟨r16, hme16, h22⟩ := bind_eq_ok h21
  cases r16 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h22)).1
  | Ok u16 =>
  cases u16
  have e15 := map_err_eq hme16 () rfl
  subst e15
  try simp only at h22
  obtain ⟨⟨r17, input10⟩, hcar, h23⟩ := bind_eq_ok h22
  try simp only [Aeneas.Std.uncurry_apply_pair] at h23
  obtain ⟨r18, hme18, h24⟩ := bind_eq_ok h23
  cases r18 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h24)).1
  | Ok u18 =>
  cases u18
  have e17 := map_err_eq hme18 () rfl
  subst e17
  try simp only at h24
  obtain ⟨⟨r19, input11⟩, hcr, h25⟩ := bind_eq_ok h24
  try simp only [Aeneas.Std.uncurry_apply_pair] at h25
  obtain ⟨r20, hme20, h26⟩ := bind_eq_ok h25
  cases r20 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h26)).1
  | Ok u20 =>
  cases u20
  have e19 := map_err_eq hme20 () rfl
  subst e19
  try simp only at h26
  obtain ⟨input12, hir, h27⟩ := bind_eq_ok h26
  have h28 := Result.ok_injective h27
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h28
  obtain ⟨⟨rfl, rfl, rfl, hnn, rfl, rfl⟩, rfl⟩ := h28
  obtain ⟨inp0, inp1a, hd0, hc0, hn0, hm0, hk0, hi0', ht0, hch0, hcall, hd4, hc4, hn4, hm4, hk4, hi4, ht4, hch4⟩ :=
    with_saved_decls_ok hws
  change inductive.generate_auxiliary inp0 nst2 inds ctors (alloc.vec.Vec.deref auxrecnames)
    (alloc.vec.Vec.deref recmap) = _ at hcall
  obtain ⟨inpA, inpB, generated, ilsA, hgi, hccl, hils, hrr⟩ := generate_auxiliary_split hcall
  exact ⟨nst2, auxrecnames, recmap, input3, inp0, inpA, inpB, inp1a, input4, input5, input6, input7, input8,
    input9, input10, input11, generated, ilsA, s1, v, i0, by rw [← hnn]; rfl, by rw [← hnn]; exact hsnc, hrn, hd0, hc0, hn0, hm0, hk0,
    hi0', ht0, hch0, hgi, hccl, hils, hrr, hd4, hc4, hn4, hm4, hk4, hi4, ht4, hch4, hs1,
    by simpa using slice_index_usize_eq hi0, hdi, hoc, hocc, hdc, hwr, hdcl, hcar, hcr, hir⟩

#print axioms generate_nested_split

end Layered.Check
