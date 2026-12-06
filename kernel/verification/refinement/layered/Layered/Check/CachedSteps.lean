import Layered.Check.CallFacts
import Layered.Check.CheckBlockBasics

/-!
# The cached context across the M1 calls

`CachedContextOK` of an input says that its cached spelling context, while no refresh is due, resolves every
kernel spelling as the input spells it now. A captured context is not live, so it resolves without reading
the environment (`resolve_nonlive_env`). A call that keeps the context therefore keeps the cache as long as,
whenever the cache's source is current after the call, it was current before and no spelling text changed
its spelling (`CachedContextOK.frame`).

The builders keep it: `level` and `node` change only the terms, and `str_name`/`num_name` intern a name,
which leaves the declarations and the install counter alone and binds a text only if it was unbound, to a
fresh name without a declaration (`intern_name_lookup`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms

namespace Layered.Check

/-- A call that keeps the context and does not lower the generation count keeps the cache, when after the
call a current source was current before and every spelling text spells as before. -/
theorem CachedContextOK.frame {inp inp' : parse.Input} (h : CachedContextOK inp)
    (hctx : inp'.context = inp.context) (hgen : inp.generations.val ≤ inp'.generations.val)
    (hspell : inp'.context_reset = false →
      inp'.context_source = (inp'.env.synthetic_installs, inp'.views.current, inp'.views.generation) →
      inp.context_reset = false ∧
        inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) ∧
        ∀ text, SpellingText text → parse.views.Input.spelling inp' text = parse.views.Input.spelling inp text) :
    CachedContextOK inp' := by
  obtain ⟨hres, hlive, hle, hsp⟩ := h
  refine ⟨fun i text o ht hk => ?_, by rw [hctx]; exact hlive, by rw [hctx]; exact hle.trans hgen,
    fun hr hs text hst o ho => ?_⟩
  · rw [hctx, resolve_nonlive_env (ev := inp.env) hlive]
    exact hres i text o ht (by rw [← hctx]; exact hk)
  · obtain ⟨hr0, hs0, heq⟩ := hspell hr hs
    rw [hctx, resolve_nonlive_env (ev := inp.env) hlive]
    exact hsp hr0 hs0 text hst o (by rw [← heq text hst]; exact ho)

/-- A call that changes only the terms keeps the cache. -/
theorem CachedContextOK.terms {inp : parse.Input} {t : term.Terms} (h : CachedContextOK inp) :
    CachedContextOK { inp with t := t } :=
  h.frame rfl le_rfl fun hr hs => ⟨hr, hs, fun _ _ => rfl⟩

/-- `parse.Input.level` keeps the cache. -/
theorem cached_level {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32} (h : CachedContextOK inp)
    (hrun : parse.Input.level inp lv = Result.ok (idx, inp')) : CachedContextOK inp' := by
  rw [(level_call hrun).2]
  exact h.terms

/-- `parse.Input.node` keeps the cache. -/
theorem cached_node {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} (h : CachedContextOK inp)
    (hrun : parse.Input.node inp nd = Result.ok (idx, inp')) : CachedContextOK inp' := by
  rw [(node_call hrun).2]
  exact h.terms

/-- On an unpacked name map, the lookup by a shared text reads what `nameGet` reads. -/
theorem nameGet_blanket {ev : env.Environment} (hflat : ev.name_map.flat = none) (q : Str) :
    storage.Map.get (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket (alloc.sync.Arc Str)) (alloc.sync.Arc.deref ev.name_map) q = nameGet ev q := by
  unfold nameGet storage.Map.get
  rw [hashmap_get _ _ _ (f := fun x => x) (fun _ => rfl) _ lawfulEq_arcStr,
    hashmap_get _ _ _ (f := fun x => x) (fun _ => rfl) _ lawfulEq_str]
  simp only [bind_ok, alloc.sync.Arc.deref, hflat, core.option.Option.is_none, Option.isNone, ↓reduceIte]

/-- `Environment::intern_name` binds a text only if it was unbound, and then to the returned name, which is
fresh. -/
theorem intern_name_lookup {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (hflat : ev.name_map.flat = none) (h : env.Environment.intern_name ev key = Result.ok (n, ev')) (q : Str) :
    nameGet ev' q = nameGet ev q ∨
      (nameGet ev q = Result.ok none ∧ nameGet ev' q = Result.ok (some n) ∧ n.val = arenaLen ev.names) := by
  unfold env.Environment.intern_name at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨n0, hn0, h⟩ := bind_eq_ok h
  have hilen : i.val = arenaLen ev.names := arena_len_spec hnt.1 hi
  have hfresh : n0.val = arenaLen ev.names := (name_index_val hr hn0).trans hilen
  obtain ⟨⟨e, back⟩, hent, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl rfl
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, hwk, hV⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok hV
    cases s with
    | inr p =>
      simp only at h
      cases key1 with
      | Root =>
        simp only at hs
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl rfl
      | Str pre part =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
      | Num pre i1 =>
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl t =>
      obtain ⟨key2, pre, part⟩ := t
      obtain ⟨display, -, htail⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at htail
      obtain ⟨_, -, hinsert⟩ := bind_eq_ok htail
      obtain ⟨entry2, -, h⟩ := bind_eq_ok hinsert
      obtain ⟨a, -, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.clone] at h
      obtain ⟨a2, -, h⟩ := bind_eq_ok h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .inl rfl
      · next hbf =>
        obtain ⟨⟨m1, nmb⟩, hnm, h⟩ := bind_eq_ok h
        obtain ⟨m2, hmins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hm1, hb2⟩ := name_map_mut_eq hnm
        obtain ⟨hmap, -, -, -⟩ := hb2 m2
        have hmap' : alloc.sync.Arc.deref (nmb m2).name_map = m2 := by rw [hmap]; rfl
        have hget : nameGet (nmb m2) q = if q = display then Result.ok (some n0) else nameGet ev q := by
          unfold nameGet
          rw [hmap', map_get_insert _ _ _ _ _ _ (core.clone.CloneArc Str) lawfulEq_arcStr
            (B := core.borrow.BorrowArc Str) (f := fun x => x) (fun _ => rfl) lawfulEq_str hmins q, hm1]
        rw [hget]
        split_ifs with hq
        · subst hq
          refine .inr ⟨?_, rfl, hfresh⟩
          unfold storage.Map.contains_key at hb
          obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
          rw [nameGet_blanket hflat] at ho
          cases o with
          | none => exact ho
          | some _ =>
            cases Result.ok_injective hb
            exact absurd rfl hbf
        · exact .inl rfl

/-- Interning a name keeps the cache: the declarations, the install counter, the context and the views stay,
and a text that changes its lookup was unbound and is now bound to a fresh name without a declaration. -/
theorem cached_intern {inp : parse.Input} {ev' : env.Environment} {key : env.NameKey} {n : U32}
    {rows : U32 → Option env.Decl} (h : CachedContextOK inp) (hnt : NameTablesOK inp.env)
    (hflat : inp.env.name_map.flat = none) (hE : EnvOK inp.t inp.env inp.context rows)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hrun : env.Environment.intern_name inp.env key = Result.ok (n, ev')) :
    CachedContextOK { inp with env := ev' } := by
  have hk := intern_name_kept hrun
  have hsyn := intern_name_synthetic_installs hrun
  refine h.frame rfl le_rfl fun hr hs => ⟨hr, ?_, fun text _ => ?_⟩
  · rw [hs]
    simp only [hsyn]
  · rcases intern_name_lookup hnt hflat hrun text with heq | ⟨hold, hnew, hn⟩
    · exact spelling_eq_of_name_lookup (inp' := { inp with env := ev' }) (inp := inp) rfl hk.1 heq
    · have hrow : rows n = none := by
        cases hrn : rows n with
        | none => rfl
        | some d => exact absurd (hE.rowsNamed n d hrn) (by omega)
      have hvis : ∀ x : parse.Input, x.views = inp.views → parse.views.Input.visible_constant x n = Result.ok n := by
        intro x hx
        unfold parse.views.Input.visible_constant
        rw [hx, hloc]
        simp
      rw [spelling_rows (hE.table.kept hk) hnew, spelling_rows hE.table hold]
      simp only [spellingWithRows, hvis { inp with env := ev' } rfl, bind_ok, hrow, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, ite_self]

/-- `parse.Input.str_name` keeps the cache. -/
theorem cached_str_name {inp inp' : parse.Input} {pre n : U32} {part : Str} {rows : U32 → Option env.Decl}
    (h : CachedContextOK inp) (hnt : NameTablesOK inp.env) (hflat : inp.env.name_map.flat = none)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hrun : parse.Input.str_name inp pre part = Result.ok (n, inp')) : CachedContextOK inp' := by
  unfold parse.Input.str_name at hrun
  obtain ⟨⟨i, e⟩, he, hrun⟩ := bind_eq_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
  unfold env.Environment.str_name at he
  obtain ⟨_, _, he⟩ := bind_eq_ok he
  exact cached_intern h hnt hflat hE hloc he

/-- `parse.Input.num_name` keeps the cache. -/
theorem cached_num_name {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    {rows : U32 → Option env.Decl}
    (h : CachedContextOK inp) (hnt : NameTablesOK inp.env) (hflat : inp.env.name_map.flat = none)
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize)
    (hrun : parse.Input.num_name inp pre part = Result.ok (n, inp')) : CachedContextOK inp' := by
  unfold parse.Input.num_name at hrun
  obtain ⟨⟨i, e⟩, he, hrun⟩ := bind_eq_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
  unfold env.Environment.num_name at he
  exact cached_intern h hnt hflat hE hloc he

end Layered.Check
