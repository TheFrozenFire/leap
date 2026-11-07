import Proof.Reader.Initialization
import Proof.Terms.CopyOnWrite
import Proof.Levels.Substitution

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec Classical

noncomputable section

/-- Structural interning is authoritative. Display strings may collide, so the display map chooses an owner of each rendered string. -/
structure NamesCoherent (e : env.Environment) : Prop where
  root : (arenaData e.name_keys)[0]? = some .Root
  aligned : (arenaData e.names).length = (arenaData e.name_keys).length
  intern : ∀ key id, e.name_intern.contents.lookup key = some id ↔
    (arenaData e.name_keys)[id.val]? = some key
  readable : ∀ id key, (arenaData e.name_keys)[id.val]? = some key →
    ∃ n, NameReads e.name_keys id n
  displaySound : ∀ text id, e.name_map.contents.lookup text = some id →
    (arenaData e.names)[id.val]? = some text
  displayComplete : ∀ (id : U32) text, (arenaData e.names)[id.val]? = some text →
    ∃ owner, e.name_map.contents.lookup text = some owner

/-- A successful UTF-8 reading determines the original Rust byte slice. -/
theorem StrReads.injective {a b : Str} {text : String}
    (ha : StrReads a text) (hb : StrReads b text) : a = b := by
  have bytes {s : Str} (h : StrReads s text) : strBytes s = text.toByteArray := by
    unfold StrReads String.fromUTF8? at h
    split at h
    · cases Option.some.inj h
      rfl
    · simp at h
  have he := (bytes ha).trans (bytes hb).symm
  have hv := congrArg (fun bs : ByteArray => bs.data.toList) he
  simp only [strBytes, List.toList_toArray] at hv
  apply Slice.ext
  apply (List.map_inj_right ?_).mp hv
  intro x y h
  apply UScalar.eq_of_val_eq
  have hv := congrArg UInt8.toNat h
  simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt x.hmax, Nat.mod_eq_of_lt y.hmax] using hv

/-- The structural conversion preserves and reflects name equality. -/
theorem ofLeanName_injective : Function.Injective ConLeche.Name.ofLeanName := by
  intro n m h
  induction n generalizing m with
  | anonymous => cases m <;> simp_all [ConLeche.Name.ofLeanName]
  | str p s ih =>
    cases m with
    | anonymous => contradiction
    | num => contradiction
    | str q t =>
      have he := ConLeche.Name.str.inj h
      exact congrArg₂ Lean.Name.str (ih he.1) he.2
  | num p k ih =>
    cases m with
    | anonymous => contradiction
    | str => contradiction
    | num q l =>
      have he := ConLeche.Name.num.inj h
      exact congrArg₂ Lean.Name.num (ih he.1) he.2

/-- Exact structural interning makes two readings of the same name use the same handle. -/
theorem NamesCoherent.namesInjective {e : env.Environment} (hw : NamesCoherent e) :
    Levels.NamesInjective e.name_keys := by
  intro p q n m hp hq he
  have hn : n = m := ofLeanName_injective he
  subst m
  clear he
  induction hp generalizing q with
  | root hi =>
    cases hq with
    | root hj =>
      exact Option.some.inj ((hw.intern _ _).mpr hi |>.symm.trans ((hw.intern _ _).mpr hj))
  | str hi hp hs ih =>
    cases hq with
    | str hj hq ht =>
      have hpre := ih _ hq
      have hstr := StrReads.injective hs ht
      simp only [alloc.sync.Arc.deref] at hstr
      subst_vars
      exact Option.some.inj ((hw.intern _ _).mpr hi |>.symm.trans ((hw.intern _ _).mpr hj))
  | num hi hp hk ih =>
    cases hq with
    | num hj hq hl =>
      have hpre := ih _ hq
      have hnum := num_bigint.biguint.BigUint.ext (hk.symm.trans hl)
      subst_vars
      exact Option.some.inj ((hw.intern _ _).mpr hi |>.symm.trans ((hw.intern _ _).mpr hj))

/-- The generated structural-key equality dictionary agrees with Lean equality. -/
theorem name_key_eq_spec : Model.EqSpec env.NameKey.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [env.NameKey.Insts.CoreCmpPartialEqNameKey.eq, env.NameKey.read_discriminant,
      lift, core.cmp.impls.PartialEqU32.eq, alloc.sync.Arc.eq,
      Str.Insts.CoreCmpPartialEqStr.eq]
  all_goals first | rfl | (split <;> simp_all [num_bigint.biguint.BigUint.ext_iff])

/-- Display-key equality compares the actual string bytes. -/
theorem display_eq_spec : Model.EqSpec
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq) := by
  intro a b
  simp [alloc.sync.Arc.Insts.CoreCmpEq, alloc.sync.Arc.eq, Str.Insts.CoreCmpEq,
    Str.Insts.CoreCmpPartialEqStr, Str.Insts.CoreCmpPartialEqStr.eq]

/-- A successful map insertion has precisely the mathematical replacement contents. -/
theorem map_insert_contents {K V S A H : Type} {eq : core.cmp.Eq K}
    {hash : core.hash.Hash K} {build : core.hash.BuildHasher S H}
    {m out : std.collections.hash.map.HashMap K V S A} {key : K} {value : V} {old : Option V}
    (heq : Model.EqSpec eq)
    (h : std.collections.hash.map.HashMap.insert eq hash build m key value = ok (old, out)) :
    out.contents = m.contents.put key value := by
  have contents {c : Model.FiniteMap K V} {result}
      (hc : Model.withContents m c = ok result) : result.contents = c := by
    unfold Model.withContents at hc
    split at hc
    · cases Result.ok_injective hc; rfl
    · split at hc
      · cases Result.ok_injective hc; rfl
      · simp at hc
  unfold std.collections.hash.map.HashMap.insert at h
  rw [Model.search_identity _ heq] at h
  simp only [bind_ok] at h
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = key)) = found at h
  cases found with
  | none =>
    obtain ⟨result, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact contents hr
  | some pair =>
    have hk := Model.find_key _ _ _ hf
    simp only [hk] at h
    obtain ⟨result, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact contents hr

/-- Environment initialization establishes structural and display interner coherence. -/
theorem environment_new_names_coherent {e : env.Environment}
    (h : env.Environment.new = ok e) : NamesCoherent e := by
  unfold env.Environment.new at h
  obtain ⟨initial, hi, h⟩ := bind_eq_ok h
  obtain ⟨text, ht, h⟩ := bind_eq_ok h
  obtain ⟨names, hn, h⟩ := bind_eq_ok h
  obtain ⟨keys, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, intern⟩, hinter, h⟩ := bind_eq_ok h
  obtain ⟨⟨borrowed, back⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨contents, commit⟩ := Terms.copy_on_write_map (by intro k; rfl) (by intro v; rfl) hc
  obtain ⟨⟨_, display⟩, hmap, h⟩ := bind_eq_ok h
  simp only [commit] at h
  cases Result.ok_injective h
  have hki := map_insert_contents name_key_eq_spec hinter
  have hdi := map_insert_contents display_eq_spec hmap
  rw [contents] at hdi
  unfold env.Environment.Insts.CoreDefaultDefault.default at hi
  simp only [alloc.sync.Arc.default] at hi
  obtain ⟨decls, _, hi⟩ := bind_eq_ok hi
  obtain ⟨oldNames, ho, hi⟩ := bind_eq_ok hi
  obtain ⟨oldMap, hm, hi⟩ := bind_eq_ok hi
  obtain ⟨oldKeys, hok, hi⟩ := bind_eq_ok hi
  obtain ⟨oldIntern, hoi, hi⟩ := bind_eq_ok hi
  cases Result.ok_injective hi
  have hnames := Levels.arena_push hn
  have hkeys := Levels.arena_push hk
  rw [Levels.arena_default_empty ho] at hnames
  rw [Levels.arena_default_empty hok] at hkeys
  have emptyMap {K V} {m : std.collections.hash.map.HashMap K V rustc_hash.FxBuildHasher alloc.alloc.Global}
      (h : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok m) :
      m.contents = Model.FiniteMap.empty := by
    simp [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default] at h
    subst m
    rfl
  rw [emptyMap hoi] at hki
  rw [emptyMap hm] at hdi
  simp only [List.nil_append] at hnames hkeys
  have zero {id : U32} : id.val = 0 ↔ id = 0#u32 := by
    constructor
    · intro h; exact UScalar.eq_of_val_eq h
    · intro h; subst id; rfl
  have get {α} (x : α) (id : U32) : [x][id.val]? = if id = 0#u32 then some x else none := by
    by_cases hz : id = 0#u32
    · simp [hz]
    · have hp : 0 < id.val := Nat.pos_of_ne_zero (fun h => hz (zero.mp h))
      have hn : [x][id.val]? = none := List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
      simp [hn, hz]
  refine ⟨by simp [hkeys], by simp [hnames, hkeys], ?_, ?_, ?_, ?_⟩
  · intro key id
    change intern.contents.lookup key = some id ↔ (arenaData keys)[id.val]? = some key
    rw [hki, hkeys, get]
    by_cases hk : key = .Root
    · subst key
      rw [Model.FiniteMap.lookup_put_same]
      by_cases hz : id = 0#u32 <;> simp [hz, eq_comm]
    · rw [Model.FiniteMap.lookup_put_other _ _ _ _ hk]
      simp only [Model.FiniteMap.lookup, Model.FiniteMap.empty, List.find?_nil, Option.map_none]
      by_cases hz : id = 0#u32 <;> simp [hz, hk, eq_comm]
  · intro id key hg
    rw [hkeys, get] at hg
    split at hg
    · next hz => subst id; exact ⟨.anonymous, .root (by simp [hkeys])⟩
    · simp at hg
  · intro s id hg
    simp only [hdi, Model.FiniteMap.lookup, Model.FiniteMap.put,
      Model.FiniteMap.erase, Model.FiniteMap.empty, List.filter_nil,
      List.find?_cons, List.find?_nil] at hg
    split at hg
    · next he =>
      simp only [Option.map_some, Option.some.injEq] at hg
      subst id
      simp_all [hnames]
    · simp at hg
  · intro id s hg
    rw [hnames, get] at hg
    split at hg
    · cases Option.some.inj hg
      exact ⟨0#u32, by simp [hdi]⟩
    · simp at hg

/-- The reader's initial input has canonical structural name handles. -/
theorem input_new_names_coherent {threads initial}
    (h : parse.Input.new threads = ok initial) : NamesCoherent initial.env := by
  unfold parse.Input.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, he, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact environment_new_names_coherent he

end
end Kernel.Proof.Reader
