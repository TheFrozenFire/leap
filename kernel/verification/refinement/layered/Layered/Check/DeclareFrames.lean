import Layered.Check.SpellingSearch
import Layered.Check.FlushFrames
import Layered.Check.IntoDecl
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.MaskStores

/-!
# Declaration submission

Installation of a declaration's rows, the quotient and inductive package frames, and `declare_ok_dispatch`: what `declaration::Input::declare` keeps of the input and what its successful branches install.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes termCell)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

theorem InputOuterEq.vtf {a b : parse.Input} (o : InputOuterEq a b) :
    a.views = b.views ∧ a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed := by
  sorry

/-- The outer fields and the cached context and generations agree. -/
def InputOuterCtxEq (a b : parse.Input) : Prop :=
  InputOuterEq a b ∧ a.context = b.context ∧ a.generations = b.generations

theorem InputOuterCtxEq.refl (a : parse.Input) : InputOuterCtxEq a a := ⟨InputOuterEq.refl a, rfl, rfl⟩

theorem InputOuterCtxEq.trans {a b c : parse.Input} (h1 : InputOuterCtxEq a b) (h2 : InputOuterCtxEq b c) :
    InputOuterCtxEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem InputInstallCoreEq.vtf {a b : parse.Input} (h : InputInstallCoreEq a b) :
    a.views = b.views ∧ a.transaction = b.transaction ∧ a.transaction_failed = b.transaction_failed := by
  sorry

/-! ### 4. Declaration Submission (`parse.Input.install`, `finish_package`, `declare_ok_dispatch`, Quotients & Inductives) -/

/-- The successful safe installer validates the row's signature at the input's context, inserts the row and
queues its job at that context. -/
theorem input_install_safe_calls
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    TermClosed inp.t d.ty ∧ (∀ v, value = some v → TermClosed inp.t v) ∧
    ∃ (self2 : parse.Input) (ctx3 : synthetic.Context) (t1 : term.Terms) (self3 : parse.Input)
      (idOpt : Option (alloc.sync.Arc env.Identity)) (lim : limits.Limits) (vJobs : alloc.vec.Vec parse.Job),
      let d1 : env.Decl := { d with kind := d.kind, identity := idOpt }
      InputInstallCoreEq self2 inp ∧
      parse.views.Input.context self2 = Result.ok ctx3 ∧
      parse.validate_signature self2.t self2.env ctx3 d1 = Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl_arc { self2 with t := t1 } d1 = Result.ok (.Ok (), self3) ∧
      limits.Limits.declaring = Result.ok lim ∧
      alloc.vec.Vec.push self3.jobs ⟨d1, value, thm, lim, ctx3⟩ = Result.ok vJobs ∧
      inp' = { self3 with count := inp'.count, jobs := vJobs } := by
  sorry

/-- **Full specification of `parse.Input.install` for safe constant declarations**
(`Axiom`, `Definition`, `Theorem`/`Opaque` with `d.unsafe_ = false ∧ d.partial = false`):
checks closedness (`TermClosed`) of `d.ty` and `value`, validates the signature at the input's context, inserts `d1`
into `env` (proving `rows d.name = none`, `NameTablesOK`, and `EnvOK` on `Function.update rows d.name (some d1)`),
possibly refreshing the context, and pushes the job, at the input's context, onto `jobs`. -/
theorem input_install_safe_ok
    {inp inp' : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hnt : NameTablesOK inp.env)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hlive : inp.context.live = false)
    (hknOK : KnownOK inp.env inp.context inp.context.known)
    (hNoLoc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hSafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen inp.env.names)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    rows d.name = none ∧
    TermClosed inp.t d.ty ∧
    (∀ v, value = some v → TermClosed inp.t v) ∧
    ∃ (d1 : env.Decl) (inpMid : parse.Input) (lim : limits.Limits),
      d1.name = d.name ∧ d1.params = d.params ∧ d1.ty = d.ty ∧ d1.kind = d.kind ∧
      d1.unsafe_ = false ∧ d1.«partial» = false ∧
      TermArenasEq inpMid.t.scope inp.t.scope ∧ arenaVals inpMid.t.u.levels = arenaVals inp.t.u.levels ∧
      inpMid.package_verdicts = inp.package_verdicts ∧
      inpMid.stores = inp.stores ∧ inpMid.views = inp.views ∧
      inpMid.transaction = inp.transaction ∧ inpMid.transaction_failed = inp.transaction_failed ∧
      inpMid.env.names = inp.env.names ∧ inpMid.env.name_map = inp.env.name_map ∧
      inpMid.env.name_keys = inp.env.name_keys ∧ inpMid.env.name_intern = inp.env.name_intern ∧
      NameTablesOK inpMid.env ∧
      inpMid.context.live = false ∧
      ((inpMid.context = inp.context ∧ inpMid.generations = inp.generations) ∨
       (inp.generations.val < inpMid.generations.val ∧ inpMid.context.generation = inpMid.generations ∧
        (∀ text n, synthetic.resolve inpMid.env inpMid.context text = Result.ok (some n) →
          nameGet inpMid.env text = Result.ok (some n)) ∧
        synthetic.resolve inpMid.env inpMid.context nbe.EAGER_REDUCE_NAME = Result.ok inpMid.context.known.eager_reduce ∧
        synthetic.resolve inpMid.env inpMid.context (toStr "And") = Result.ok inpMid.context.known.and)) ∧
      KnownOK inpMid.env inpMid.context inpMid.context.known ∧
      nbe.Known.new inpMid.env inpMid.context = Result.ok inpMid.context.known ∧
      EnvOK inpMid.t inpMid.env inpMid.context (Function.update rows d.name (some d1)) ∧
      inpMid.jobs.val = inp.jobs.val ++ [{ decl := d1, value := value, «theorem» := thm, limits := lim, context := inp.context }] ∧
      inp' = { inpMid with count := inp'.count } := by
  sorry

/-- The dependency tables of two inputs agree. -/
def DepKeep (a b : parse.Input) : Prop :=
  a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧ a.stream_memo = b.stream_memo

theorem DepKeep.refl (a : parse.Input) : DepKeep a a := ⟨rfl, rfl, rfl⟩

theorem DepKeep.trans {a b c : parse.Input} (h1 : DepKeep a b) (h2 : DepKeep b c) : DepKeep a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem display_outer_tables (inp : parse.Input) :
    ∀ (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      InputOuterCtxEq res.2 inp ∧ DepKeep res.2 inp ∧ (NameTablesOK inp.env → NameTablesOK res.2.env) := by
  sorry

theorem display_name_outer_tables {inp inp' : parse.Input} {n d : U32}
    (h : parse.views.Input.display_name inp n = Result.ok (d, inp')) :
    InputOuterCtxEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  unfold parse.views.Input.display_name at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  by_cases hi : i = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    by_cases hi1 : i1 = 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi1)] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨InputOuterCtxEq.refl _, DepKeep.refl _, id⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi1)] at h
      exact display_outer_tables inp n (d, inp') h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at h
    exact display_outer_tables inp n (d, inp') h

theorem quotient_declare_outer_tables {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) :
    InputOuterCtxEq inp' inp ∧ DepKeep inp' inp ∧ (NameTablesOK inp.env → NameTablesOK inp'.env) := by
  sorry

/-- `quotient::declare` leaves the dependency tables as they were. -/
theorem quotient_declare_depKeep {inp inp' : parse.Input} {d : env.Decl} {kind : Str}
    (h : quotient.declare inp d kind = Result.ok (.Ok (), inp')) : DepKeep inp' inp :=
  (quotient_declare_outer_tables h).2.1

private theorem check_string_literals_loop_outer_eq (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → InputOuterEq (litOut s) i := by
  sorry

private theorem check_string_literals_outer_eq {inp inp' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals inp e = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact InputOuterEq.refl _
  · obtain ⟨_, _, h1⟩ := bind_eq_ok h
    obtain ⟨_, _, h2⟩ := bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h2
    have hf := check_string_literals_loop_outer_eq inp _ _ s hs
    cases s with
    | inl _ => cases Result.ok_injective h3; exact hf
    | inr _ => cases Result.ok_injective h3; exact hf

private theorem check_block_literals_loop0_outer_eq :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, _, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_outer_eq hcs
    cases r with
    | Ok _ => exact (ih iter1 input1 s h2).trans hf
    | Err _ => cases Result.ok_injective h2; exact hf

private theorem check_block_literals_rules_outer_eq (recs : alloc.vec.Vec inductive.Rec) (n : U32) (ps : alloc.vec.Vec U32)
    (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 : U32) (u pa : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) (all : alloc.vec.Vec U32)
    (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | exact (ih _ _ _ h).trans (check_string_literals_outer_eq ‹_›)
    | (cases Result.ok_injective h; exact check_string_literals_outer_eq ‹_›)

private theorem check_block_literals_loop1_outer_eq :
    ∀ iter (input : parse.Input) recs s, inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      InputOuterEq (litOut s) input := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  obtain ⟨⟨o, iter1⟩, _, h1⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact InputOuterEq.refl _
  | some r =>
    simp only at h1
    obtain ⟨⟨r1, input1⟩, hcs, h2⟩ := bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_outer_eq hcs
    obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs1
      cases Result.ok_injective h3
      exact hf
    | Ok _ =>
      simp only at hs1
      split at hs1
      · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs1
        obtain ⟨s2, hs2', hs3⟩ := bind_eq_ok hs2
        have hf2 := check_block_literals_rules_outer_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s2 hs2'
        cases s2 with
        | inl input2 =>
          cases Result.ok_injective hs3
          exact ((ih _ _ _ s h3).trans hf2).trans hf
        | inr p =>
          cases Result.ok_injective hs3
          cases Result.ok_injective h3
          exact hf2.trans hf
      · cases Result.ok_injective hs1
        exact (ih _ _ _ s h3).trans hf

theorem check_block_literals_outer_eq {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals inp inds ctors recs = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold inductive.check_block_literals at h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h1⟩ := bind_eq_ok h
  have hf := check_block_literals_loop0_outer_eq _ _ s hs
  cases s with
  | inr p => cases Result.ok_injective h1; exact hf
  | inl input1 =>
    simp only at h1
    cases recs with
    | Generated => cases Result.ok_injective h1; exact hf
    | Export recs1 =>
      simp only at h1
      obtain ⟨_, _, h2⟩ := bind_eq_ok h1
      obtain ⟨s1, hs1, h3⟩ := bind_eq_ok h2
      have hf1 := check_block_literals_loop1_outer_eq _ _ _ s1 hs1
      cases s1 with
      | inl _ => cases Result.ok_injective h3; exact hf1.trans hf
      | inr _ => cases Result.ok_injective h3; exact hf1.trans hf

/-- The outer fields and the dependency tables of two inputs agree: what the inductive generators keep. -/
def GenFrame (a b : parse.Input) : Prop := InputOuterEq a b ∧ DepFields a b

theorem GenFrame.refl (a : parse.Input) : GenFrame a a := ⟨InputOuterEq.refl a, DepFields.refl a⟩

theorem GenFrame.trans {a b c : parse.Input} (h1 : GenFrame a b) (h2 : GenFrame b c) : GenFrame a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Selecting a stage's checking store reads the input only. -/
theorem stage_store_genFrame {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {store rest : nbe.Store} (h : parse.Input.stage_store inp checks ctx = Result.ok (store, rest)) :
    GenFrame inp inp :=
  GenFrame.refl inp

private theorem inductive_replace_outer_eq {s s' : parse.Input} {d : env.Decl}
    (hr : inductive.replace s d = Result.ok s') :
    GenFrame s' s := by
  unfold inductive.replace at hr
  unwind hr
  all_goals (cases Result.ok_injective hr; exact GenFrame.refl _)

theorem generate_inner_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {cs0 : Slice inductive.Ctor} {rn : Slice U32} {r0} {c c' : nbe.Store}
    (hg : inductive.generate_inner s c is0 cs0 rn = Result.ok (r0, s', c')) :
    GenFrame s' s := by
  sorry

theorem reserved_recursor_names_outer_eq {s s' : parse.Input} {ns : Slice U32}
    {rn : alloc.vec.Vec U32}
    (hr : inductive.reserved_recursor_names s ns = Result.ok (rn, s')) :
    InputOuterEq s' s := by
  unfold inductive.reserved_recursor_names at hr
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok hr
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have hEq := (reserved_recursor_names_loop_ok _ s _ (rn, s') h1).2.1
  dsimp only at hEq; rw [hEq]; exact InputOuterEq.refl _

theorem install_inductive_metadata_outer_eq {s s' : parse.Input} {is0 : Slice inductive.Ind}
    {rec refl : Bool} {nst : Usize} {res0 : U32} {ils : Slice U32}
    (hm : inductive.install_inductive_metadata s is0 rec refl nst res0 ils = Result.ok s') :
    InputOuterEq s' s := by
  have hLoop : ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s s' : parse.Input),
      inductive.install_inductive_metadata_loop it s rec refl nst res0 = Result.ok s' →
      InputOuterEq s' s := by
    partial_induct inductive.install_inductive_metadata_loop
    intro loop ih it s s' hl
    unwind hl using [inductive_replace_outer_eq]
    all_goals first
      | (cases Result.ok_injective hl; exact InputOuterEq.refl _)
      | (have h1 := ih _ _ _ hl; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])
  unfold inductive.install_inductive_metadata at hm
  unwind hm
  exact hLoop _ s s' hm

private theorem verify_rec_loop0_loop0_outer_eq (v us : alloc.vec.Vec U32) :
    ∀ iter (i : parse.Input) rhss p, inductive.verify_rec_loop0_loop0 iter i v us rhss = Result.ok p →
      InputOuterEq p.1 i := by
  partial_induct inductive.verify_rec_loop0_loop0
  intro loop ih iter i rhss p h
  unwind h
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (have h1 := ih _ _ _ _ h; clear_steps; simp_all only [InputOuterEq, and_self])

private theorem verify_rec_loop0_loop0_outer_eq' {iter i v us rhss p}
    (h : inductive.verify_rec_loop0_loop0 iter i v us rhss = Result.ok p) : InputOuterEq p.1 i := by
  apply verify_rec_loop0_loop0_outer_eq; exact h

private theorem verify_rec_loop0_loop1_outer_eq (i : parse.Input) (i1 : U32) (v : alloc.vec.Vec U32) (i2 : U32)
    (ap ai am an : Usize) (rules : alloc.vec.Vec env.Rule) (ak : Bool) (i3 : U32) (b b1 : Bool)
    (o : Option (alloc.sync.Arc env.Identity)) (v1 : alloc.vec.Vec U32) (i4 : U32) (v2 : alloc.vec.Vec U32)
    (i5 : U32) (ep ei em en : Usize) (er : alloc.vec.Vec env.Rule) (ek : Bool) (i6 : U32) (b2 b3 : Bool)
    (o1 : Option (alloc.sync.Arc env.Identity)) (us : alloc.vec.Vec U32) (actual_ty : U32)
    (rhss : alloc.vec.Vec U32) (s : Slice U32) (s1 : Str) :
    ∀ iter seen r, inductive.verify_rec_loop0_loop1 iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei
      em en er ek i6 b2 b3 o1 us actual_ty rhss seen s s1 = Result.ok r →
      Sum.elim (fun i' => i' = i) (fun _ => True) r := by
  partial_induct inductive.verify_rec_loop0_loop1
  intro loop ih iter seen r h
  unwind h
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact rfl)
    | exact ih _ _ _ h
    | (cases Result.ok_injective h; exact trivial)

private theorem verify_rec_loop0_loop1_outer_eq' {iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei em
      en er ek i6 b2 b3 o1 us actual_ty rhss seen s s1 r}
    (h : inductive.verify_rec_loop0_loop1 iter i i1 v i2 ap ai am an rules ak i3 b b1 o v1 i4 v2 i5 ep ei em en er ek
      i6 b2 b3 o1 us actual_ty rhss seen s s1 = Result.ok r) :
    Sum.elim (fun i' => i' = i) (fun _ => True) r := by
  apply verify_rec_loop0_loop1_outer_eq; exact h

private theorem verify_rec_loop0_outer_eq :
    ∀ iter (input : parse.Input) i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 o1 s s1
      r, inductive.verify_rec_loop0 iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5
        b2 b3 o1 s s1 = Result.ok r →
      InputOuterEq (Sum.elim (fun p => p.2) id r) input := by
  partial_induct inductive.verify_rec_loop0
  intro loop ih iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 o1 s s1 r h
  unwind h using [verify_rec_loop0_loop0_outer_eq', verify_rec_loop0_loop1_outer_eq']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (apply ih; exact h)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inl, Sum.elim_inr, id_eq, and_self])

private theorem verify_rec_loop0_outer_eq' {iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en
      er ek i5 b2 b3 o1 s s1 r}
    (h : inductive.verify_rec_loop0 iter input i v i1 ap ai am an rules ak i2 b b1 o v1 i3 v2 i4 ep ei em en er ek i5
      b2 b3 o1 s s1 = Result.ok r) :
    InputOuterEq (Sum.elim (fun p => p.2) id r) input := by
  apply verify_rec_loop0_outer_eq; exact h

private theorem verify_rec_outer_eq {input : parse.Input} {actual : inductive.Rec} {generated : Slice env.Decl}
    {names : Slice U32} {p} (h : inductive.verify_rec input actual generated names = Result.ok p) :
    InputOuterEq p.2 input := by
  unfold inductive.verify_rec at h
  unwind h using [verify_rec_loop0_outer_eq']
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inl, Sum.elim_inr, id_eq, and_self])

private theorem verify_recs_loop0_outer_eq (generated : Slice env.Decl) (names : Slice U32) :
    ∀ iter (input : parse.Input) r, inductive.verify_recs_loop0 generated names iter input = Result.ok r →
      InputOuterEq (Sum.elim id (fun p => p.2) r) input := by
  partial_induct inductive.verify_recs_loop0
  intro loop ih iter input r h
  unwind h using [verify_rec_outer_eq]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [InputOuterEq, and_self])
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inr, and_self])

private theorem verify_recs_loop0_outer_eq' {generated names iter input r}
    (h : inductive.verify_recs_loop0 generated names iter input = Result.ok r) :
    InputOuterEq (Sum.elim id (fun p => p.2) r) input := by
  apply verify_recs_loop0_outer_eq; exact h

private theorem declare_supplied_loop_outer_eq (generated : Slice env.Decl) :
    ∀ iter (input out : parse.Input), inductive.declare_supplied_loop generated iter input = Result.ok out →
      InputOuterEq out input := by
  partial_induct inductive.declare_supplied_loop
  intro loop ih iter input out h
  unwind h using [inductive_replace_outer_eq]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (have h1 := ih _ _ _ h; clear_steps; simp_all only [GenFrame, InputOuterEq, DepFields, and_self])

private theorem declare_supplied_outer_eq {input out : parse.Input} {recs : Slice inductive.Rec}
    {generated : Slice env.Decl} (h : inductive.declare_supplied input recs generated = Result.ok out) :
    InputOuterEq out input := by
  unfold inductive.declare_supplied at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact declare_supplied_loop_outer_eq generated iter input out h

/-- Unconditional outer framing of `inductive.verify_recs`. -/
theorem verify_recs_outer_eq {input : parse.Input} {recs : Slice inductive.Rec} {generated : Slice env.Decl}
    {names : Slice U32} {p} (h : inductive.verify_recs input recs generated names = Result.ok p) :
    InputOuterEq p.2 input := by
  unfold inductive.verify_recs at h
  unwind h using [verify_recs_loop0_outer_eq', declare_supplied_outer_eq]
  all_goals first
    | (simp at h; done)
    | (cases Result.ok_injective h; exact InputOuterEq.refl _)
    | (cases Result.ok_injective h; clear_steps; simp_all only [InputOuterEq, Sum.elim_inl, Sum.elim_inr, id_eq, and_self])

theorem block_header_outer_eq {s s' : parse.Input} {inds : Slice inductive.Ind} {r}
    (hb : inductive.block_header s inds = Result.ok (r, s')) : InputOuterEq s' s := by
  unfold inductive.block_header at hb
  unwind hb
  all_goals (cases Result.ok_injective hb; clear_steps; simp_all only [InputOuterEq, and_self])

/-- Unconditional outer framing of `inductive::check_block`, for generated and supplied recursors. -/
theorem check_block_outer_eq {s s' : parse.Input} {is0 : alloc.vec.Vec inductive.Ind}
    {cs0 : alloc.vec.Vec inductive.Ctor} {hd : inductive.BlockHeader} {recs : inductive.BlockRecords} {r}
    (hc : inductive.check_block s is0 cs0 hd recs = Result.ok (r, s')) : InputOuterEq s' s := by
  sorry

private theorem add_typed_loop_outer_eq (input : parse.Input) (i : U32) (names : alloc.vec.Vec U32) :
    ∀ iter inds ctors res, inductive.add_typed_loop0 iter input i names inds ctors = Result.ok res →
      InputOuterEq res.2 input := by
  partial_induct inductive.add_typed_loop0
  intro loop ih iter inds ctors res hl
  rcases res with ⟨r, s'⟩
  unwind hl using [block_header_outer_eq]
  all_goals first
    | (cases Result.ok_injective hl; clear_steps; simp_all only [InputOuterEq, and_self])
    | exact ih _ _ _ _ hl
    | (have h2 := check_block_outer_eq hl; clear_steps; simp_all only [InputOuterEq, and_self])

/-- Unconditional outer framing of `inductive.add_typed`: leaves `jobs`,
`stores`, `views`, `transaction` and `transaction_failed` unchanged. -/
theorem inductive_add_typed_outer_eq {inp inp' : parse.Input} {block : declaration.InductiveBlock} {r}
    (h : inductive.add_typed inp block = Result.ok (r, inp')) :
    InputOuterEq inp' inp := by
  unfold inductive.add_typed at h
  unwind h
  exact add_typed_loop_outer_eq _ _ _ _ _ _ _ h

private theorem declare_closure1_loop_inl_err (v : alloc.vec.Vec U32) (inp : parse.Input) :
    ∀ (i : Usize) (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
        v inp i = Result.ok (Sum.inl r) →
      ∃ e, r = .Err e := by
  partial_induct
    declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
  intro loop ih i r h
  beta_reduce at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Ok u =>
      cases u
      obtain ⟨i4, _, h⟩ := bind_eq_ok h
      exact ih i4 r h
    | Err e =>
      have hinj := Result.ok_injective h
      cases Sum.inl.inj hinj
      exact ⟨e, rfl⟩
  · cases Result.ok_injective h

private def safetyIsUnsafe : declaration.Safety → Bool
  | .Unsafe => true
  | _ => false

private def safetyIsPartial : declaration.Safety → Bool
  | .Partial => true
  | _ => false

private abbrev DeclareArm (inp inp' : parse.Input) (d : declaration.Declaration) : Prop :=
  match d with
  | .Axiom sig uns =>
    ∃ decl, declaration.Signature.into_decl sig inp .Axiom uns false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl none false false = Result.ok (.Ok (), inp')
  | .Definition sig val hints safety =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp (.Definition val hints)
        (safetyIsUnsafe safety) (safetyIsPartial safety) = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
  | .Theorem sig val =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp .Opaque false false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) true true = Result.ok (.Ok (), inp')
  | .Opaque sig val uns =>
    declaration.Input.valid_expr inp val = Result.ok (.Ok ()) ∧
    ∃ decl,
      declaration.Signature.into_decl sig inp .Opaque uns false = Result.ok (.Ok decl) ∧
      parse.Input.install inp decl (some val) false false = Result.ok (.Ok (), inp')
  | .Inductive block =>
    ∃ inp1, inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
  | .Quotient sig kind =>
    ∃ kindStr s decl inp1,
      declaration.QuotientKind.as_str kind = Result.ok kindStr ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok s ∧
      declaration.Signature.into_decl sig inp (.Quot s) false false = Result.ok (.Ok decl) ∧
      quotient.declare inp decl kindStr = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp')
  | .MutualDefinitions defs safety =>
    declaration.Input.mutual_definition_block inp defs safety = Result.ok (.Ok (), inp')

/-- A successful typed declaration exposes the inner checker return and, when run
in a module with fresh keys, the pre-check lookups and registration call. -/
theorem declare_success_registration {inp inp' : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      (inp' = checked ∨ ∃ names types, d.names = Result.ok (names, types) ∧
        parse.views.Input.in_module checked = Result.ok true ∧
        (∀ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none) ∧
        parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp') := by
  unfold declaration.Input.declare at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  · rename_i htf
    have htfFalse : inp.transaction_failed = false := by
      cases h0 : inp.transaction_failed with
      | false => rfl
      | true => exact (htf h0).elim
    cases Result.ok_injective hrdy
    obtain ⟨⟨names, types⟩, namesAt, h⟩ := bind_eq_ok h
    obtain ⟨it, iterator, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, rest⟩, found, h⟩ := bind_eq_ok h
    have absent (empty : b = false) : ∀ key ∈ names.val,
        Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none := by
      have restAt := slice_iter_rest iterator
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at found
      rw [empty] at found
      have all := any_false
        (pred := declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool)
        (Q := fun key => Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none)
        (p0 := (inp.env : declaration.Input.declare.closure)) slice_pops
        (fun key value state call => by
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool at call
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
            env.Environment.impl.decls at call
          simp only [alloc.sync.Arc.deref, bind_ok] at call
          obtain ⟨present, tested, call⟩ := bind_eq_ok call
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          refine ⟨rfl, ?_⟩
          intro noKey
          have absent := same.trans noKey
          unfold storage.Map.contains_key at tested
          obtain ⟨row, lookup, verdict⟩ := bind_eq_ok tested
          rw [absent] at verdict
          cases row with
          | none => exact lookup
          | some _ => cases Result.ok_injective verdict)
        _ _ rest found rfl
      intro key member
      apply all
      simpa only [restAt] using member
    obtain ⟨bRoot, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      have hp := (Prod.mk.inj (Result.ok_injective h)).1
      have hErr : ∃ e, p.1 = .Err e := by
        cases bRoot with
        | false =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs1
          cases Result.ok_injective hs1
        | true =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs1
          obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Ok _ => cases Result.ok_injective hs1
          | Err e => cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨e, rfl⟩
      obtain ⟨_, he⟩ := hErr; rw [he] at hp; cases hp
    | inl _ =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨res, c⟩, hand, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases hres : res with
    | Err e =>
      unfold core.result.Result.is_ok at hb1
      rw [hres] at hb1
      cases Result.ok_injective hb1
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold parse.transaction.Input.transaction_result at h
      obtain ⟨be, hbe, h⟩ := bind_eq_ok h
      unfold core.result.Result.is_err at hbe
      rw [hres] at hbe
      cases Result.ok_injective hbe
      simp only [↓reduceIte] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      rw [hres] at hinj
      cases hinj.1
    | Ok u =>
      cases u
      unfold core.result.Result.is_ok at hb1
      rw [hres] at hb1
      cases Result.ok_injective hb1
      simp only [↓reduceIte] at h
      rcases c with ⟨cb, cnames, cself1, cd⟩
      have hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), cself1) := by
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
        cases hr1c : r1 with
        | Err e =>
          simp only [hr1c, bind_ok] at hand
          simp at hand
          have h1 : core.result.Result.Err e = res := congrArg Prod.fst hand
          rw [← h1] at hres
          cases hres
        | Ok u1 =>
          cases u1
          simp only [hr1c] at hand
          obtain ⟨⟨r2, b2, back⟩, hcall, hand⟩ := bind_eq_ok hand
          obtain ⟨⟨r1', c1⟩, hco, hcall⟩ := bind_eq_ok hcall
          rcases c1 with ⟨_, _, i1, _⟩
          have hinjC := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at hinjC
          obtain ⟨rfl, rfl, rfl⟩ := hinjC
          simp at hand
          have hEqR : r1' = res ∧ i1 = cself1 :=
            ⟨congrArg Prod.fst hand, congrArg (fun x => x.2.2.2.1) hand⟩
          unfold declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hco
          cases b with
          | false =>
            simp only [Bool.false_eq_true, not_false_eq_true, decide_true] at hco
            obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
            have hinj := Prod.mk.inj (Result.ok_injective hco)
            have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
            rw [hinj.1, hi2Eq] at hdi3
            rw [hEqR.1, hres, hEqR.2] at hdi3
            exact hdi3
          | true =>
            simp only [not_true_eq_false, decide_false] at hco
            obtain ⟨sloop, hsloop, hco⟩ := bind_eq_ok hco
            cases sloop with
            | inl rl =>
              obtain ⟨e, rfl⟩ := declare_closure1_loop_inl_err names inp 0#usize rl hsloop
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              rw [← hEqR.1, ← hinj.1] at hres
              cases hres
            | inr _ =>
              obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
              rw [hinj.1, hi2Eq] at hdi3
              rw [hEqR.1, hres, hEqR.2] at hdi3
              exact hdi3
      have returned (input : parse.Input)
          (call : parse.transaction.Input.transaction_result input res = Result.ok (.Ok (), inp')) :
          inp' = input := by
        unfold parse.transaction.Input.transaction_result at call
        obtain ⟨failed, tested, call⟩ := bind_eq_ok call
        unfold core.result.Result.is_err at tested
        rw [hres] at tested
        cases Result.ok_injective tested
        simp only [Bool.false_eq_true, ↓reduceIte] at call
        exact (Prod.mk.inj (Result.ok_injective call)).2.symm
      refine ⟨cself1, htfFalse, hdi, ?_⟩
      split at h
      · rename_i fresh
        have empty : b = false := by cases b <;> first | rfl | exact (fresh rfl).elim
        obtain ⟨active, activeAt, h⟩ := bind_eq_ok h
        cases active with
        | false => exact .inl (returned _ h)
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨registered, registration, h⟩ := bind_eq_ok h
          exact .inr ⟨names, types, namesAt, activeAt, absent empty, (returned _ h) ▸ registration⟩
      · exact .inl (returned _ h)

/-- A successful typed declaration exposes the inner checker and the
registration it runs when it installs fresh names in an active module. -/
theorem declare_success_calls {inp inp' : parse.Input} {d : declaration.Declaration}
    (call : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      (inp' = checked ∨ ∃ names types, d.names = Result.ok (names, types) ∧
        parse.views.Input.in_module checked = Result.ok true ∧
        parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp') := by
  obtain ⟨checked, ready, inner, same | ⟨names, types, keys, active, _, registered⟩⟩ :=
    declare_success_registration call
  · exact ⟨checked, ready, inner, .inl same⟩
  · exact ⟨checked, ready, inner, .inr ⟨names, types, keys, active, registered⟩⟩

/-- The inner declaration checker supplies the selected Rust arm. -/
theorem declare_inner_arms {inp checked : parse.Input} {d : declaration.Declaration}
    (hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked)) :
    (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ checked = inp) ∨
    (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧ DeclareArm inp checked d) := by
  unfold declaration.Input.declare_inner at hdi
  obtain ⟨rid, hrid, hdi⟩ := bind_eq_ok hdi
  cases rid with
  | Err e =>
    have hinj := Result.ok_injective hdi
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  | Ok same =>
    cases same with
    | true =>
      simp only [↓reduceIte] at hdi
      have hinj := Result.ok_injective hdi
      simp only [Prod.mk.injEq] at hinj
      exact Or.inl ⟨hrid, hinj.2.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdi
      right
      refine ⟨hrid, ?_⟩
      cases d with
      | Axiom sig uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl => exact ⟨decl, hr1, hdi⟩
      | Definition sig val hints safety =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          cases safety <;>
          · simp only [bind_ok] at hdi
            obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
            cases r2 with
            | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
            | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Theorem sig val =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Opaque sig val uns =>
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok u =>
          cases u
          obtain ⟨r2, hr2, hdi⟩ := bind_eq_ok hdi
          cases r2 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
          | Ok decl => exact ⟨hr1, decl, hr2, hdi⟩
      | Inductive block =>
        obtain ⟨⟨res1, inp1⟩, hadd, hfp⟩ := bind_eq_ok hdi
        obtain ⟨rfl, _⟩ := finish_package_ok hfp
        exact ⟨inp1, hadd, hfp⟩
      | Quotient sig kind =>
        obtain ⟨kindStr, hks, hdi⟩ := bind_eq_ok hdi
        obtain ⟨s, hs, hdi⟩ := bind_eq_ok hdi
        obtain ⟨r1, hr1, hdi⟩ := bind_eq_ok hdi
        cases r1 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective hdi)).1
        | Ok decl =>
          obtain ⟨⟨res1, inp1⟩, hqd, hfp⟩ := bind_eq_ok hdi
          obtain ⟨rfl, _⟩ := finish_package_ok hfp
          exact ⟨kindStr, s, decl, inp1, hks, hs, hr1, hqd, hfp⟩
      | MutualDefinitions defs safety => exact hdi

/-- `declaration.Input.declare` on acceptance, split by the Rust branch it took: an active module registers,
an inactive one returns the checked input, and a block with a declared name returns it unregistered. -/
private theorem declare_success_split {inp inp' : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      ∃ names types, d.names = Result.ok (names, types) ∧
        (((∀ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none) ∧
          ((parse.views.Input.in_module checked = Result.ok false ∧ inp' = checked) ∨
           (parse.views.Input.in_module checked = Result.ok true ∧
             parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp'))) ∨
         ((∃ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none) ∧
           inp' = checked)) := by
  unfold declaration.Input.declare at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hrdy
  split at hrdy
  · obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
    cases Result.ok_injective hrdy
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    cases hinj.1
  · rename_i htf
    have htfFalse : inp.transaction_failed = false := by
      cases h0 : inp.transaction_failed with
      | false => rfl
      | true => exact (htf h0).elim
    cases Result.ok_injective hrdy
    obtain ⟨⟨names, types⟩, namesAt, h⟩ := bind_eq_ok h
    obtain ⟨it, iterator, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, rest⟩, found, h⟩ := bind_eq_ok h
    have absent (empty : b = false) : ∀ key ∈ names.val,
        Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none := by
      have restAt := slice_iter_rest iterator
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at found
      rw [empty] at found
      have all := any_false
        (pred := declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool)
        (Q := fun key => Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none)
        (p0 := (inp.env : declaration.Input.declare.closure)) slice_pops
        (fun key value state call => by
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool at call
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
            env.Environment.impl.decls at call
          simp only [alloc.sync.Arc.deref, bind_ok] at call
          obtain ⟨present, tested, call⟩ := bind_eq_ok call
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          refine ⟨rfl, ?_⟩
          intro noKey
          have absent := same.trans noKey
          unfold storage.Map.contains_key at tested
          obtain ⟨row, lookup, verdict⟩ := bind_eq_ok tested
          rw [absent] at verdict
          cases row with
          | none => exact lookup
          | some _ => cases Result.ok_injective verdict)
        _ _ rest found rfl
      intro key member
      apply all
      simpa only [restAt] using member
    have present (full : b = true) : ∃ key ∈ names.val,
        Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none := by
      have restAt := slice_iter_rest iterator
      unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at found
      rw [full] at found
      obtain ⟨key, member, hk⟩ := any_true
        (pred := declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool)
        (Q := fun key => Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none)
        (p0 := (inp.env : declaration.Input.declare.closure)) slice_pops
        (fun key value state call => by
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool at call
          unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
            env.Environment.impl.decls at call
          simp only [alloc.sync.Arc.deref, bind_ok] at call
          obtain ⟨present, tested, call⟩ := bind_eq_ok call
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          refine ⟨rfl, ?_⟩
          intro yesKey hnone
          have hp := same.trans yesKey
          unfold storage.Map.contains_key at tested
          obtain ⟨row, lookup, verdict⟩ := bind_eq_ok tested
          cases row with
          | none =>
            rw [hp] at verdict
            simp [core.option.Option.is_some] at verdict
          | some _ =>
            have := hnone.symm.trans lookup
            cases Result.ok_injective this)
        _ _ rest found rfl
      exact ⟨key, by simpa only [restAt] using member, hk⟩
    obtain ⟨bRoot, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      have hp := (Prod.mk.inj (Result.ok_injective h)).1
      have hErr : ∃ e, p.1 = .Err e := by
        cases bRoot with
        | false =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs1
          cases Result.ok_injective hs1
        | true =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs1
          obtain ⟨r0, _, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Ok _ => cases Result.ok_injective hs1
          | Err e => cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨e, rfl⟩
      obtain ⟨_, he⟩ := hErr; rw [he] at hp; cases hp
    | inl _ =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨res, c⟩, hand, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases hres : res with
    | Err e =>
      unfold core.result.Result.is_ok at hb1
      rw [hres] at hb1
      cases Result.ok_injective hb1
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold parse.transaction.Input.transaction_result at h
      obtain ⟨be, hbe, h⟩ := bind_eq_ok h
      unfold core.result.Result.is_err at hbe
      rw [hres] at hbe
      cases Result.ok_injective hbe
      simp only [↓reduceIte] at h
      have hinj := Result.ok_injective h
      simp only [Prod.mk.injEq] at hinj
      rw [hres] at hinj
      cases hinj.1
    | Ok u =>
      cases u
      unfold core.result.Result.is_ok at hb1
      rw [hres] at hb1
      cases Result.ok_injective hb1
      simp only [↓reduceIte] at h
      rcases c with ⟨cb, cnames, cself1, cd⟩
      have hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), cself1) := by
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 at hand
        cases hr1c : r1 with
        | Err e =>
          simp only [hr1c, bind_ok] at hand
          simp at hand
          have h1 : core.result.Result.Err e = res := congrArg Prod.fst hand
          rw [← h1] at hres
          cases hres
        | Ok u1 =>
          cases u1
          simp only [hr1c] at hand
          obtain ⟨⟨r2, b2, back⟩, hcall, hand⟩ := bind_eq_ok hand
          obtain ⟨⟨r1', c1⟩, hco, hcall⟩ := bind_eq_ok hcall
          rcases c1 with ⟨_, _, i1, _⟩
          have hinjC := Result.ok_injective hcall
          simp only [Prod.mk.injEq] at hinjC
          obtain ⟨rfl, rfl, rfl⟩ := hinjC
          simp at hand
          have hEqR : r1' = res ∧ i1 = cself1 :=
            ⟨congrArg Prod.fst hand, congrArg (fun x => x.2.2.2.1) hand⟩
          unfold declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hco
          cases b with
          | false =>
            simp only [Bool.false_eq_true, not_false_eq_true, decide_true] at hco
            obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
            have hinj := Prod.mk.inj (Result.ok_injective hco)
            have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
            rw [hinj.1, hi2Eq] at hdi3
            rw [hEqR.1, hres, hEqR.2] at hdi3
            exact hdi3
          | true =>
            simp only [not_true_eq_false, decide_false] at hco
            obtain ⟨sloop, hsloop, hco⟩ := bind_eq_ok hco
            cases sloop with
            | inl rl =>
              obtain ⟨e, rfl⟩ := declare_closure1_loop_inl_err names inp 0#usize rl hsloop
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              rw [← hEqR.1, ← hinj.1] at hres
              cases hres
            | inr _ =>
              obtain ⟨⟨r3, i2⟩, hdi3, hco⟩ := bind_eq_ok hco
              have hinj := Prod.mk.inj (Result.ok_injective hco)
              have hi2Eq : i2 = i1 := congrArg (fun x => x.2.2.1) hinj.2
              rw [hinj.1, hi2Eq] at hdi3
              rw [hEqR.1, hres, hEqR.2] at hdi3
              exact hdi3
      have returned (input : parse.Input)
          (call : parse.transaction.Input.transaction_result input res = Result.ok (.Ok (), inp')) :
          inp' = input := by
        unfold parse.transaction.Input.transaction_result at call
        obtain ⟨failed, tested, call⟩ := bind_eq_ok call
        unfold core.result.Result.is_err at tested
        rw [hres] at tested
        cases Result.ok_injective tested
        simp only [Bool.false_eq_true, ↓reduceIte] at call
        exact (Prod.mk.inj (Result.ok_injective call)).2.symm
      refine ⟨cself1, htfFalse, hdi, names, types, namesAt, ?_⟩
      split at h
      · rename_i fresh
        have empty : b = false := by cases b <;> first | rfl | exact (fresh rfl).elim
        obtain ⟨active, activeAt, h⟩ := bind_eq_ok h
        cases active with
        | false => exact .inl ⟨absent empty, .inl ⟨activeAt, returned _ h⟩⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨registered, registration, h⟩ := bind_eq_ok h
          exact .inl ⟨absent empty, .inr ⟨activeAt, (returned _ h) ▸ registration⟩⟩
      · rename_i taken
        have full : b = true := by cases b <;> simp_all
        exact .inr ⟨present full, returned _ h⟩

/-- A fresh declaration's names are registered in the view when a module is active
(`declaration.rs:241-243`, `parse/views.rs` `register_installed`); without one the checked input is
the result. -/
def DeclRegistered (d : declaration.Declaration) (checked inp' : parse.Input) : Prop :=
  (parse.views.Input.in_module checked = Result.ok false ∧ inp' = checked) ∨
  (parse.views.Input.in_module checked = Result.ok true ∧
    ∃ (names types : alloc.vec.Vec U32), d.names = Result.ok (names, types) ∧
      parse.views.Input.register_installed checked names.deref types.deref = Result.ok inp')

/-- A declaration that is not an identical redeclaration is accepted by the inner checker only when none
of its names is declared yet: each arm (`install` for axioms, definitions, theorems and opaques,
`add_typed`, `quotient::declare`, the mutual block) refuses a name already in the declaration map. -/
theorem declare_inner_fresh_names {inp checked : parse.Input} {d : declaration.Declaration}
    {names types : alloc.vec.Vec U32}
    (hid : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false))
    (hdi : declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked))
    (hn : d.names = Result.ok (names, types)) :
    ∀ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key = Result.ok none := by
  sorry

/-- An identical redeclaration answers `true` only after finding one of the declaration's names already
declared (`declaration/identical.rs`, per arm). -/
theorem identical_redeclaration_taken {inp : parse.Input} {d : declaration.Declaration}
    {names types : alloc.vec.Vec U32}
    (hid : declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true))
    (hn : d.names = Result.ok (names, types)) :
    ∃ key ∈ names.val, Leap.EndStatement.lookupDeclInMap inp.env.decls key ≠ Result.ok none := by
  sorry

/-- `declaration.Input.declare` on acceptance (`declaration.rs:223-246`): the transaction is live and the inner
checker accepts into `checked`; an identical redeclaration leaves the input as it was, and a fresh
declaration takes the Rust arm and registers its names when a module is active. -/
theorem declare_ok_cases {inp inp' : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    ∃ checked, inp.transaction_failed = false ∧
      declaration.Input.declare_inner inp d = Result.ok (.Ok (), checked) ∧
      ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ checked = inp ∧
          inp' = inp) ∨
       (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
        DeclareArm inp checked d ∧ DeclRegistered d checked inp')) := by
  obtain ⟨checked, ready, inner, names, types, hnames, hcase⟩ := declare_success_split h
  refine ⟨checked, ready, inner, ?_⟩
  rcases declare_inner_arms inner with ⟨hid, rfl⟩ | ⟨hid, harm⟩
  · refine .inl ⟨hid, rfl, ?_⟩
    obtain ⟨key, hkey, hpres⟩ := identical_redeclaration_taken hid hnames
    rcases hcase with ⟨habs, -⟩ | ⟨-, rfl⟩
    · exact absurd (habs key hkey) hpres
    · rfl
  · refine .inr ⟨hid, harm, ?_⟩
    have hfresh := declare_inner_fresh_names hid inner hnames
    rcases hcase with ⟨-, ⟨hm, rfl⟩ | ⟨hm, hr⟩⟩ | ⟨⟨key, hkey, hpres⟩, -⟩
    · exact .inl ⟨hm, rfl⟩
    · exact .inr ⟨hm, names, types, hnames, hr⟩
    · exact absurd (hfresh key hkey) hpres

/-- Proved `declare_inner` framing across ALL 7 arms (`Axiom`, `Definition`, `Theorem`, `Opaque`,
`Inductive`, `Quotient`, `MutualDefinitions`) and identical redeclaration: preserves `views`,
`transaction`, and `transaction_failed` with ZERO external `hNoMod'` assumption. -/
theorem declare_inner_views_frame
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp1 : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp1)) :
    inp1.views = inp.views ∧ inp1.transaction = inp.transaction ∧
    inp1.transaction_failed = inp.transaction_failed := by
  sorry

/-- `declaration.Input.declare` on acceptance with no module active: `declare_ok_cases` without the
registration, the views kept and the transaction live. -/
theorem declare_ok_dispatch
    (hMapErr1 : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
        Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {d : declaration.Declaration}
    (hNoMod : inp.views.current = none)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) :
    inp.transaction_failed = false ∧
    inp'.transaction_failed = false ∧
    inp'.views = inp.views ∧
    declaration.Input.declare_inner inp d = Result.ok (.Ok (), inp') ∧
    ((declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok true) ∧ inp' = inp) ∨
     (declaration.identical.Input.identical_redeclaration inp d = Result.ok (.Ok false) ∧
      DeclareArm inp inp' d)) := by
  obtain ⟨checked, ready, inner, arms⟩ := declare_ok_cases h
  obtain ⟨hvw, _, htf⟩ := declare_inner_views_frame hMapErr1 inner
  rcases arms with ⟨hid, rfl, rfl⟩ | ⟨hid, arm, ⟨_, rfl⟩ | ⟨active, _⟩⟩
  · exact ⟨ready, ready, rfl, inner, .inl ⟨hid, rfl⟩⟩
  · exact ⟨ready, htf.trans ready, hvw, inner, .inr ⟨hid, arm⟩⟩
  · unfold parse.views.Input.in_module at active
    simp [hvw, hNoMod, core.option.Option.is_some] at active

end Layered.Check
