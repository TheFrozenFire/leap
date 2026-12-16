import Layered.Check.PackageVerdicts
import Layered.Check.GenerateInnerBasics
import Layered.Check.InductiveClosed
import Layered.Check.ReserveNames
import Layered.Check.Uniform
import Layered.Check.EnvTransaction
import Layered.Check.SpellTrack

/-!
# Inductive Block Frames

The metadata rows, recursor name reservation, the literal checks' input frame, the dependency fields an input carries,
and the frames the passes around block generation provide.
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
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok res →
      ∀ rows, EnvOK t inp.env ctx rows → result.val < arenaLen t.u.levels →
      (∀ i ∈ sliceRest iter.fst, DeclFacts t inp.env i.d) →
      res = { inp with env := res.env } ∧ res.env.names = inp.env.names ∧ res.env.name_map = inp.env.name_map ∧
      res.env.name_keys = inp.env.name_keys ∧ res.env.name_intern = inp.env.name_intern ∧
      ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) ((sliceRest iter.fst).zip (sliceRest iter.snd)) ds ∧
        EnvOK t res.env ctx
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp res h rows hE hres hfs
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  rcases zip_slice_next hnext with ⟨rfl, hemp⟩ | ⟨i1, index, rfl, hfst, hsnd⟩
  · simp only at h1
    cases Result.ok_injective h1
    have hz : (sliceRest iter.fst).zip (sliceRest iter.snd) = [] := by
      rcases hemp with he | he <;> rw [he] <;> simp
    rw [hz]
    exact ⟨rfl, rfl, rfl, rfl, rfl, [], .nil, hE⟩
  · simp only at h1
    obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
    obtain ⟨_, _, h4⟩ := bind_eq_ok h4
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
    obtain ⟨-, hnames, hmap, hkeys, hint, -⟩ := replace_rows hE.table hrep
    obtain ⟨hres', hn2, hm2, hk2, hi2, ds, hds, hE2⟩ := ih iter1 inp1 res h6 _ hE1 hres (fun i hi => by
      obtain ⟨h1, h2, h3⟩ := hfs i (List.mem_cons_of_mem _ hi)
      exact ⟨h1, fun text hc ht => h2 text (by rw [← hnames]; exact hc) ht, by rw [hnames]; exact h3⟩)
    refine ⟨by rw [hres', hinp1], by rw [hn2, hnames], by rw [hm2, hmap], by rw [hk2, hkeys], by rw [hi2, hint], _ :: ds,
      by rw [hfst, hsnd, List.zip_cons_cons]; exact .cons hrowd hds, by simpa using hE2⟩

/-- `inductive::install_inductive_metadata` (`inductive.rs:2925-2955`): the formers' rows are replaced by
their metadata rows, keeping the environment invariant, and only the environment changes. -/
theorem install_inductive_metadata_ok {t : term.Terms} {ctx : synthetic.Context} {inp inp' : parse.Input}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {index_levels : Slice U32} {rows : U32 → Option env.Decl}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = Result.ok inp')
    (hE : EnvOK t inp.env ctx rows) (hres : result.val < arenaLen t.u.levels)
    (hfs : ∀ i ∈ inds.val, DeclFacts t inp.env i.d) :
    inp' = { inp with env := inp'.env } ∧ inp'.env.names = inp.env.names ∧
      inp'.env.name_map = inp.env.name_map ∧ inp'.env.name_keys = inp.env.name_keys ∧
      inp'.env.name_intern = inp.env.name_intern ∧ ∃ ds, List.Forall₂ (MetaRow recursive reflexive nested result) (inds.val.zip index_levels.val) ds ∧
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
  obtain ⟨hinp, hn, hm, hk, hi, ds, hds, hE2⟩ :=
    install_inductive_metadata_loop_ok recursive reflexive nested result _ inp inp' h2 rows hE hres
      (by simpa [sliceRest] using hfs)
  exact ⟨hinp, hn, hm, hk, hi, ds, by simpa [sliceRest] using hds, hE2⟩

#print axioms install_inductive_metadata_ok

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`): each type gets a recursor name,
interned into the environment, and only the environment changes. -/
theorem reserved_recursor_names_loop_ok :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out →
      out.1.val.length = recnames.val.length + (sliceRest iter).length ∧ out.2 = { inp with env := out.2.env } ∧
      DeclsKept inp.env out.2.env ∧ NamesGrow inp.env out.2.env ∧ NamesKeep inp.env out.2.env ∧
      NewCells inp.env out.2.env ∧ out.2.env.name_map.flat = inp.env.name_map.flat := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho1; simp at ho1
    rw [hnil]
    exact ⟨rfl, rfl, DeclsKept.refl _, NamesGrow.refl _, NamesKeep.refl _, NewCells.refl _, rfl⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho1; simp at ho1
      | cons x xs => rw [hr] at ho1 hrest; simp at ho1; rw [ho1, hrest]; rfl
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hsn
    have hmf1 : e.name_map.flat = inp.env.name_map.flat := str_name_map_flat hsn
    obtain ⟨hlen, hout, hk2, hg2, hkeep2, hc2, hmf2⟩ := ih iter1 { inp with env := e } recnames1 out h3
    refine ⟨?_, by rw [hout], hk.trans hk2, hg.trans hg2, hkeep.trans hkeep2, hc.trans hkeep hc2 hkeep2,
      hmf2.trans hmf1⟩
    rw [hlen, Layered.Nbe.vec_push hpush, hcons]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`): one recursor name per type, interned
into the environment, which keeps the environment invariant; only the environment changes. -/
theorem reserved_recursor_names_ok {t : term.Terms} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) (hE : EnvOK t inp.env ctx rows) :
    recnames.val.length = names.val.length ∧ inp' = { inp with env := inp'.env } ∧
      ArenaExtends inp.env.names inp'.env.names ∧ EnvOK t inp'.env ctx rows := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hlen, hout, hk, hg, hkeep, hc, hmf⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  exact ⟨by simpa [sliceRest, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using hlen, hout,
    (hkeep hE.namesWF).2, hE.intern hk hg hkeep hc hmf⟩

#print axioms reserved_recursor_names_ok

/-- The input an early-exit loop over an input ends with. -/
def litOut : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) →
    parse.Input
  | .inl i => i
  | .inr p => p.2

/-- The fields the dependency check reads beside the environment and the terms: the views, the recording
flag, the dependency memo and the stream memo. -/
def DepFields (a b : parse.Input) : Prop :=
  a.views = b.views ∧ a.recording_deps = b.recording_deps ∧ a.dependencies = b.dependencies ∧
    a.stream_memo = b.stream_memo

theorem DepFields.refl (a : parse.Input) : DepFields a a := ⟨rfl, rfl, rfl, rfl⟩

theorem DepFields.trans {a b c : parse.Input} (h1 : DepFields a b) (h2 : DepFields b c) : DepFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- An input step keeps the environment, the terms, the checking store and the dependency fields. -/
def InputFrame (i i' : parse.Input) : Prop :=
  i'.env = i.env ∧ i'.t = i.t ∧ i'.package_verdicts = i.package_verdicts ∧ DepFields i' i ∧
    (i'.context = i.context ∧ i'.generations = i.generations ∧ i'.base_verdicts = i.base_verdicts)

theorem InputFrame.refl (i : parse.Input) : InputFrame i i :=
  ⟨rfl, rfl, rfl, DepFields.refl i, rfl, rfl, rfl⟩

theorem string_literal_support_input {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : InputFrame self self' := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (cases Result.ok_injective h; exact InputFrame.refl _)



/-- `inductive::reserved_recursor_names` interns the structural names `X.rec` over environments whose
name tables are consistent: a name already interned is found again without touching the name map, and a
new one gets a fresh name and its display text, which is none of the known constants' texts. So the
name tables stay consistent, the known constants are unchanged, native authorization persists, and the
recursor names are interned names whose texts are not reserved. -/
def RecursorNamesFrame : Prop :=
  ∀ (ctx : synthetic.Context),
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inp.env.compact_name_intern = none →
    inductive.reserved_recursor_names inp names = Result.ok (recnames, inp') →
    nbe.Known.new inp'.env ctx = nbe.Known.new inp.env ctx ∧
    NameTablesOK inp'.env ∧
    (∀ rn ∈ recnames.val, rn.val < arenaLen inp'.env.names ∧
      ∀ text, arenaCell inp'.env.names rn.val = some text → text ∉ reservedTexts) ∧
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env ctx rs →
      EnvOK t' inp'.env ctx rs' →
      TermArenasExtend t.scope t'.scope → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env ctx m →
      NativeMatch t' inp'.env ctx m

/-- A recursor name: an interned name whose text is not reserved. -/
def RecGood (ev : env.Environment) (rn : U32) : Prop :=
  rn.val < arenaLen ev.names ∧ ∀ text, arenaCell ev.names rn.val = some text → text ∉ reservedTexts

theorem RecGood.mono {ev ev' : env.Environment} {rn : U32} (h : RecGood ev rn) (hw : ArenaWF ev.names)
    (hw' : ArenaWF ev'.names) (hx : ArenaExtends ev.names ev'.names) : RecGood ev' rn := by
  obtain ⟨hlt, hs⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hlt (arenaLen_le_of_extends hw hw' hx), fun text hc => ?_⟩
  obtain ⟨x, hx0⟩ := arenaCell_of_lt hw hlt
  obtain rfl := Option.some.inj (hc.symm.trans (hx _ _ hx0))
  exact hs text hx0

/-- A spelling reads the same result in views with the same route,
declarations and raw lookup at that text. -/
theorem spelling_eq_of_name_lookup {inp inp' : parse.Input} (views : inp'.views = inp.views)
    (decls : inp'.env.decls = inp.env.decls) {text : Str}
    (lookup : nameGet inp'.env text = nameGet inp.env text) :
    parse.views.Input.spelling inp' text = parse.views.Input.spelling inp text := by
  unfold parse.views.Input.spelling parse.views.Input.visible_constant
  simp only [env.Environment.impl.name_map, env.Environment.impl.decls, bind_ok]
  unfold nameGet at lookup
  rw [lookup, views, decls]

/-- The spelling texts of `synthetic::SPELLINGS`. -/
def spellingStrings : List String :=
  ["And", "Bool", "Bool.false", "Bool.true", "Char", "Char.ofNat", "Eq", "Iff", "List", "List.cons", "List.nil",
    "Nat", "Nat.succ", "Nat.zero", "Nonempty", "Quot", "Quot.mk", "String", "String.ofList", "True", "autoParam",
    "eagerReduce", "optParam", "outParam", "semiOutParam"]

theorem spellingText_mem {text : Str} (h : SpellingText text) : ∃ K ∈ spellingStrings, text = toStr K := by
  obtain ⟨i, hi⟩ := h
  have hv : synthetic.SPELLINGS.val = spellingStrings.map toStr := by
    unfold synthetic.SPELLINGS spellingStrings
    simp [Aeneas.Std.Array.make]
  rw [hv, List.getElem?_map] at hi
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨K, List.mem_of_getElem? hK, rfl⟩

theorem rec_safe_spellings : ∀ K ∈ spellingStrings, K.length ≤ 1000 ∧ K ≠ "rec" ∧ K ≠ "«rec»" ∧
    ¬ ('.' :: "rec".toList) <:+ K.toList ∧ ¬ ('.' :: "«rec»".toList) <:+ K.toList := by
  decide

/-- The recursor-name loop keeps the name-map answer of every spelling text, on consistent name tables. -/
theorem reserved_recursor_names_loop_spellings :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env → inp.env.compact_name_intern = none →
      ∀ text, SpellingText text → nameGet out.2.env text = nameGet inp.env text := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt hc text hsp
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    rfl
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', hget, -, -⟩ := str_name_tables hnt hc hsn
    rw [ih iter1 { inp with env := e } recnames1 out h3 hnt' (str_name_compact hc hsn) text hsp]
    obtain ⟨K, hK, rfl⟩ := spellingText_mem hsp
    rcases hget (toStr K) with he | ⟨d, hd, hdK, -⟩
    · exact he
    · obtain ⟨a, b, c, e', f⟩ := rec_safe_spellings K hK
      exact absurd hdK.symm (recDisplay_ne hd a b c e' f)

/-- `inductive::reserved_recursor_names` loop (`inductive.rs:796-802`) on consistent name tables keeps
them consistent, leaves the known texts' lookups as they were, grows the key arena, and interns recursor
names. -/
theorem reserved_recursor_names_loop_tables :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env → inp.env.compact_name_intern = none →
      NameTablesOK out.2.env ∧ (∀ K ∈ knownTexts, nameGet out.2.env (toStr K) = nameGet inp.env (toStr K)) ∧
      ArenaExtends inp.env.name_keys out.2.env.name_keys ∧
      ((∀ rn ∈ recnames.val, RecGood inp.env rn) → ∀ rn ∈ out.1.val, RecGood out.2.env rn) := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt hc
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    exact ⟨hnt, fun _ _ => rfl, ArenaExtends.refl _, fun h => h⟩
  | some n =>
    simp only at h1
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', hget, hcell, hxk⟩ := str_name_tables hnt hc hsn
    obtain ⟨-, -, hkeep, -⟩ := str_name_interns hsn
    obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := ih iter1 { inp with env := e } recnames1 out h3 hnt' (str_name_compact hc hsn)
    refine ⟨hntO, fun K hK => ?_, hxk.trans hxkO, fun hgood => hgoodO fun rn hrn => ?_⟩
    · rw [hknO K hK]
      rcases hget (toStr K) with he | ⟨d, hd, hdK, -⟩
      · exact he
      · exact absurd hdK.symm (recDisplay_safe hd (List.mem_append_left _ hK))
    · rw [Layered.Nbe.vec_push hpush, List.mem_append, List.mem_singleton] at hrn
      rcases hrn with hrn | rfl
      · exact (hgood rn hrn).mono hnt.1 hnt'.1 (hkeep hnt.1).2
      · exact rec_name_unreserved hnt' hcell

/-- Interning the recursor names keeps a clean context cache: the cached context resolves as before, the
views stay, and no spelling text changes its spelling. -/
theorem reserved_recursor_names_cached {inp inp' : parse.Input} {names : Slice U32}
    {recnames : alloc.vec.Vec U32} (hc : CachedContextOK inp) (hnt : NameTablesOK inp.env)
    (hcn : inp.env.compact_name_intern = none)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) :
    CachedContextOK inp' ∧ inp' = { inp with env := inp'.env } ∧ inp'.env.name_map.flat = inp.env.name_map.flat ∧
      inp'.env.decls = inp.env.decls ∧ ArenaExtends inp.env.name_keys inp'.env.name_keys := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨-, hout, hk, -, -, -⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h1
  have hflat := reserved_recursor_names_loop_fixed _ inp _ (recnames, inp') h1
  have hsp := reserved_recursor_names_loop_spellings _ inp _ (recnames, inp') h1 hnt hcn
  obtain ⟨-, -, hxk, -⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt hcn
  simp only at hout hflat hsp hxk
  obtain ⟨hres, hlive, hgen, hspell⟩ := hc
  have hctx : inp'.context = inp.context := by rw [hout]
  have hviews : inp'.views = inp.views := by rw [hout]
  refine ⟨⟨?_, by rw [hctx]; exact hlive, by rw [hctx, show inp'.generations = inp.generations by rw [hout]]; exact hgen,
    fun text hst o hso => ?_⟩, hout, hflat, hk.1, hxk⟩
  · intro i text o ht hk'
    rw [hctx, resolve_nonlive_env hlive]
    exact hres i text o ht (by rw [← hctx]; exact hk')
  · have hseq := spelling_eq_of_name_lookup (inp := inp) (inp' := inp') hviews hk.1 (hsp text hst)
    rw [hctx, resolve_nonlive_env hlive]
    exact hspell text hst o (by rw [← hseq]; exact hso)

/-- The recursor names do not change any fixed raw spelling lookup or
the view route those keys take. -/
theorem reserved_recursor_names_route {inp inp' : parse.Input} {names : Slice U32}
    {recnames : alloc.vec.Vec U32} (route : SpellingRouteTotal inp) (hnt : NameTablesOK inp.env)
    (hc : inp.env.compact_name_intern = none) (call : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) :
    SpellingRouteTotal inp' := by
  unfold inductive.reserved_recursor_names at call
  obtain ⟨iter, iterAt, next⟩ := bind_eq_ok call
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iterAt
  cases Result.ok_injective iterAt
  obtain ⟨_, shape, _, _, _, _⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') next
  change inp' = { inp with env := inp'.env } at shape
  exact route.of_frame (by rw [shape]) (reserved_recursor_names_loop_spellings _ inp _ (recnames, inp') next hnt hc)

/-- `inductive::reserved_recursor_names` keeps native authorization: interning the recursor names over
consistent name tables leaves an authorized name authorized over grown terms and rows. -/
def RecursorNamesAuthFrame : Prop :=
  ∀ (ctx : synthetic.Context),
  ∀ (inp inp' : parse.Input) (names : Slice U32) (recnames : alloc.vec.Vec U32), NameTablesOK inp.env →
    inp.env.compact_name_intern = none →
    inductive.reserved_recursor_names inp names = Result.ok (recnames, inp') →
    ∀ (t t' : term.Terms) (rs rs' : U32 → Option env.Decl) (m : U32),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → EnvOK t inp.env ctx rs →
      EnvOK t' inp'.env ctx rs' →
      TermArenasExtend t.scope t'.scope → ArenaExtends t.u.levels t'.u.levels →
      (∀ m d, rs m = some d → rs' m = some d) →
      NativeMatch t inp.env ctx m →
      NativeMatch t' inp'.env ctx m

theorem recursorNamesAuthFrame : RecursorNamesAuthFrame := by
  intro ctx inp inp' names recnames hnt hc h t t' rs rs' m _ _ hE hE' hxN hxL hrows hn
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨_, _, _, _, hkeep, _⟩ := reserved_recursor_names_loop_ok _ inp _ (recnames, inp') h
  obtain ⟨_, hlookup, hkeys, _⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h hnt hc
  refine NativeMatch.grow hxN hxL (.of_extends hkeys)
    (.of_extends (hkeep hE.namesWF).2) ?_ ?_ hn
  · intro text htext n hread
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp htext
    cases hl : ctx.live
    · rw [resolve_dead inp.env inp'.env ctx (toStr key) hl]
      exact hread
    · rw [resolve_live_get inp'.env ctx (toStr key) hl, hlookup key hkey,
        ← resolve_live_get inp.env ctx (toStr key) hl]
      exact hread
  · intro n d hread
    have hr := Result.ok_injective ((hE.table.map n).symm.trans hread)
    exact ⟨d, (hE'.table.map n).trans (congrArg Result.ok (hrows n d hr)), .refl d⟩

/-- `inductive::reserved_recursor_names`' loop (`inductive.rs:796-802`) gives each name the structural
name `X.rec` keyed by it. -/
theorem reserved_recursor_names_loop_keys :
    ∀ (iter : core.slice.iter.Iter U32) (inp : parse.Input) (recnames : alloc.vec.Vec U32)
      (out : alloc.vec.Vec U32 × parse.Input),
      inductive.reserved_recursor_names_loop iter inp recnames = Result.ok out → NameTablesOK inp.env →
      inp.env.compact_name_intern = none →
      ∃ new : List U32, out.1.val = recnames.val ++ new ∧
        List.Forall₂ (fun n rn => arenaCell out.2.env.name_keys rn.val = some (.Str n (toStr "rec")))
          (sliceRest iter) new ∧ ArenaExtends inp.env.name_keys out.2.env.name_keys := by
  partial_induct inductive.reserved_recursor_names_loop
  intro loop ih iter inp recnames out h hnt hc
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho1, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none =>
    simp only at h1
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho1.symm
    rw [hnil]
    exact ⟨[], by simp, .nil, ArenaExtends.refl _⟩
  | some n =>
    simp only at h1
    have hcons : sliceRest iter = n :: sliceRest iter1 := by
      rw [hrest]; exact (List.cons_head?_tail ho1.symm).symm
    obtain ⟨⟨i, e⟩, hsn, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    obtain ⟨recnames1, hpush, h3⟩ := bind_eq_ok h2
    obtain ⟨hnt', -, hcell, hxk⟩ := str_name_tables hnt hc hsn
    obtain ⟨new, heq, hf, hx⟩ :=
      ih iter1 { inp with env := e } recnames1 out h3 hnt' (str_name_compact hc hsn)
    refine ⟨i :: new, by rw [heq, Layered.Nbe.vec_push hpush]; simp, ?_, hxk.trans hx⟩
    rw [hcons]
    exact .cons (hx _ _ hcell) hf

theorem forall₂_key_nodup {α β γ : Type} {f : β → Option γ} {g : α → γ} (hg : ∀ a a', g a = g a' → a = a') :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun a b => f b = some (g a)) xs ys → xs.Nodup → ys.Nodup
  | _, _, .nil, _ => .nil
  | _, _, @List.Forall₂.cons _ _ _ a b as' bs' hab hrest, hnd => by
    refine .cons (fun hb' => ?_) (forall₂_key_nodup hg hrest (List.nodup_cons.mp hnd).2)
    obtain ⟨a', ha', hab'⟩ := forall₂_left_exists hrest.flip _ hb'
    rw [hab] at hab'
    exact (List.nodup_cons.mp hnd).1 (hg _ _ (Option.some.inj hab') ▸ ha')

/-- `inductive::reserved_recursor_names` (`inductive.rs:796-802`) gives distinct names distinct recursor
names. -/
theorem reserved_recursor_names_nodup {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none) (hnd : names.val.Nodup)
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) : recnames.val.Nodup := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨new, heq, hf, -⟩ := reserved_recursor_names_loop_keys _ inp _ (recnames, inp') h1 hnt hc
  have hnew : recnames.val = new := by
    simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using heq
  rw [hnew]
  have hsr : sliceRest ({ slice := names, i := 0 } : core.slice.iter.Iter U32) = names.val := by simp [sliceRest]
  rw [hsr] at hf
  exact forall₂_key_nodup (fun a a' h => by cases h; rfl) hf hnd

/-- `inductive::reserved_recursor_names` keeps consistent name tables consistent and the known constants,
and interns names whose texts are not reserved. -/
theorem recursorNamesFrame : RecursorNamesFrame := by
  intro ctx inp inp' names recnames hnt hc h
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨hntO, hknO, hxkO, hgoodO⟩ := reserved_recursor_names_loop_tables _ inp _ (recnames, inp') h1 hnt hc
  refine ⟨known_new_of_texts hknO _, hntO, fun rn hrn => hgoodO (fun r hr => by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hr) rn hrn, ?_⟩
  have hfull : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp') := by
    unfold inductive.reserved_recursor_names
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    exact h1
  exact recursorNamesAuthFrame ctx inp inp' names recnames hnt hc hfull

#print axioms recursorNamesFrame

/-- `builtins::validate` (`builtins.rs:68-137`) grows the term store, keeping its invariants: it checks a
reserved declaration's signature on a fresh checker over the terms. -/
def BuiltinsValidateFrame : Prop :=
  ∀ (t t' : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (d : env.Decl)
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic)),
    builtins.validate t ev ctx d = Result.ok (r, t') →
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels

/-- The term store of an input grows, keeping its invariants. -/
def TermsGrow (t t' : term.Terms) : Prop :=
  StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels

theorem TermsGrow.refl (t : term.Terms) : TermsGrow t t := by
  intro hok hlw hinst
  exact ⟨hok, hlw, hinst, TermArenasExtend.refl _, ArenaExtends.refl _⟩

theorem TermsGrow.trans {a b c : term.Terms} (h1 : TermsGrow a b) (h2 : TermsGrow b c) : TermsGrow a c :=
  fun hok hlw hinst =>
    let ⟨hok1, hlw1, hinst1, hn1, hl1⟩ := h1 hok hlw hinst
    let ⟨hok2, hlw2, hinst2, hn2, hl2⟩ := h2 hok1 hlw1 hinst1
    ⟨hok2, hlw2, hinst2, hn1.trans hn2, hl1.trans hl2⟩

/-- `inductive::check_block_with_store` loop (`inductive.rs`): the used names gain the generated ones. -/
theorem check_block_with_store_loop_mem :
    ∀ (iter : core.slice.iter.Iter env.Decl)
      (used used' : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.check_block_with_store_loop iter used = Result.ok used' →
      ∀ q, SetMem used' q ↔ SetMem used q ∨ q ∈ (sliceRest iter).map (·.name) := by
  partial_induct inductive.check_block_with_store_loop
  intro loop ih iter used used' h q
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none =>
    cases Result.ok_injective h1
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at ho; simp at ho
    simp [hnil]
  | some d =>
    obtain ⟨⟨b, used1⟩, hins, h2⟩ := bind_eq_ok h1
    have hm := (hashset_insert_mem _ _ _ lawfulEq_u32 hins).2.2
    have hcons : sliceRest iter = d :: sliceRest iter1 := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons x xs => rw [hr] at ho hrest; simp at ho; rw [ho, hrest]; rfl
    rw [ih _ _ _ h2 q, hm q, hcons, List.map_cons, List.mem_cons]
    tauto

end Layered.Check
