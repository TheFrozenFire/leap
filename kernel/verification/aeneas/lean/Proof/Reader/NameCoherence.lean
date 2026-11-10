import Proof.Reader.Initialization
import Proof.Terms.OverlayMap
import Proof.Levels.Substitution

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec Classical

noncomputable section

/-- Structural name lookup through the frozen base and private overlay. -/
def nameLookup (e : env.Environment) (key : env.NameKey) : Result (Option U32) :=
  storage.Map.get env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
    env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreHashHash
    env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket env.NameKey) e.name_intern key

/-- Display lookup selects one owner when rendered names collide. -/
def displayLookup (e : env.Environment) (text : alloc.sync.Arc Str) : Result (Option U32) :=
  storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) e.name_map text

/-- Borrowing an Arc string and querying it by value use the same display lookup. -/
theorem displayLookup_borrowed (e : env.Environment) (text : Str) :
    displayLookup e text = storage.Map.get
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
      (core.borrow.BorrowArc Str) e.name_map text := by
  have stable : alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash =
      Str.Insts.Leap_kernelStorageStableHash := by
    unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.Leap_kernelStorageStableHash
    congr 1
    funext key
    simp only [alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash,
      alloc.sync.Arc.deref, lift, bind_ok]
  unfold displayLookup
  rw [stable]
  rfl

/-- Structural interning is authoritative. Display strings may collide, so the display map chooses an owner of each rendered string. -/
structure NamesCoherent (e : env.Environment) : Prop where
  root : (arenaData e.name_keys)[0]? = some .Root
  aligned : (arenaData e.names).length = (arenaData e.name_keys).length
  intern : ∀ key id, nameLookup e key = ok (some id) ↔
    (arenaData e.name_keys)[id.val]? = some key
  readable : ∀ id key, (arenaData e.name_keys)[id.val]? = some key →
    ∃ n, NameReads e.name_keys id n
  displaySound : ∀ text id, displayLookup e text = ok (some id) →
    (arenaData e.names)[id.val]? = some text
  displayComplete : ∀ (id : U32) text, (arenaData e.names)[id.val]? = some text →
    ∃ owner, displayLookup e text = ok (some owner)
  storage : ArenaWF e.name_keys
  displayStorage : ArenaWF e.names
  displayValid : ∀ text, ∃ result, displayLookup e text = ok result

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
      exact Option.some.inj (Result.ok_injective ((hw.intern _ _).mpr hi |>.symm.trans ((hw.intern _ _).mpr hj)))
  | str hi hp hs ih =>
    cases hq with
    | str hj hq ht =>
      have hpre := ih _ hq
      have hstr := StrReads.injective hs ht
      simp only [alloc.sync.Arc.deref] at hstr
      subst_vars
      exact Option.some.inj (Result.ok_injective ((hw.intern _ _).mpr hi |>.symm.trans ((hw.intern _ _).mpr hj)))
  | num hi hp hk ih =>
    cases hq with
    | num hj hq hl =>
      have hpre := ih _ hq
      have hnum := num_bigint.biguint.BigUint.ext (hk.symm.trans hl)
      subst_vars
      exact Option.some.inj (Result.ok_injective ((hw.intern _ _).mpr hi |>.symm.trans ((hw.intern _ _).mpr hj)))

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
  obtain ⟨intern, hinter, h⟩ := bind_eq_ok h
  obtain ⟨⟨borrowed, back⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨contents, commit⟩ := Terms.copy_on_write_overlay
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash display_eq_spec
    (core.clone.CloneArc Str) core.clone.CloneU32 (fun _ => rfl) (fun _ => rfl) hc
  obtain ⟨display, hmap, h⟩ := bind_eq_ok h
  simp only [commit] at h
  cases Result.ok_injective h
  have hki := Terms.overlay_insert_get _ _ _ _ name_key_eq_spec hinter
  have hdi := Terms.overlay_insert_get _ _ _ _ display_eq_spec hmap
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
  have hki' key := Terms.overlay_default_get env.NameKey.Insts.CoreHashHash
    env.NameKey.Insts.CoreCmpEq env.NameKey.Insts.Leap_kernelStorageStableHash name_key_eq_spec hoi key
  have hdi' key := Terms.overlay_default_get
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash display_eq_spec hm key
  simp only [List.nil_append] at hnames hkeys
  have get {α} (x : α) (id : U32) : [x][id.val]? = if id = 0#u32 then some x else none := by
    by_cases hz : id = 0#u32
    · simp [hz]
    · have hp : 0 < id.val := Nat.pos_of_ne_zero (fun h => hz (UScalar.eq_of_val_eq h))
      have hn : [x][id.val]? = none := List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
      simp [hn, hz]
  have hkw := Levels.ArenaWF.push (Levels.arena_default_wf hok) hk
    (by rw [Levels.arena_default_empty hok]; simp; scalar_tac)
  have hnw := Levels.ArenaWF.push (Levels.arena_default_wf ho) hn
    (by rw [Levels.arena_default_empty ho]; simp; scalar_tac)
  refine ⟨by simp [hkeys], by simp [hnames, hkeys], ?_, ?_, ?_, ?_, hkw, hnw, ?_⟩
  · intro key id
    change storage.Map.get _ _ _ _ _ _ _ intern key = ok (some id) ↔ _
    rw [hki, hki', hkeys, get]
    by_cases same : key = .Root <;> by_cases zero : id = 0#u32 <;>
      simp [same, zero, eq_comm]
  · intro id key hg
    rw [hkeys, get] at hg
    split at hg
    · next hz => subst id; exact ⟨.anonymous, .root (by simp [hkeys])⟩
    · simp at hg
  · intro key id hg
    change storage.Map.get _ _ _ _ _ _ _ display key = ok (some id) at hg
    rw [hdi] at hg
    split at hg
    · rename_i same
      subst key
      cases Result.ok_injective hg
      simp [hnames]
    · rw [contents, hdi'] at hg
      simp at hg
  · intro id key hg
    rw [hnames, get] at hg
    split at hg
    · cases Option.some.inj hg
      refine ⟨0#u32, ?_⟩
      change storage.Map.get _ _ _ _ _ _ _ display text = ok (some 0#u32)
      rw [hdi]
      simp
    · simp at hg

  · intro key
    by_cases same : key = text
    · subst key
      exact ⟨some 0#u32, by change storage.Map.get _ _ _ _ _ _ _ display text = _; rw [hdi]; simp⟩
    · exact ⟨none, by change storage.Map.get _ _ _ _ _ _ _ display key = _; rw [hdi]; simp only [same, ↓reduceIte, contents, hdi']⟩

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
