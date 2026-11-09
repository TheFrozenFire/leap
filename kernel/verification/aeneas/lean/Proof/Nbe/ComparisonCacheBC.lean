import Proof.Nbe.LevelSupport
import Proof.Nbe.NeedsBE
import Proof.Nbe.NeedsBT
import Proof.Nbe.PrefixSupportBE
import Proof.Levels.Constructors

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Updating only the comparison caches preserves every store reading. -/
theorem comparisons_store_extends (R : Rd)
    (equal unequal incongruent : Array (table.Table Unit) 2#usize) :
    StoreExtends R ⟨R.names, { R.s with equal, unequal, incongruent }, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Replacing the comparison caches with justified entries preserves all cache evidence. -/
theorem CacheOK.setComparisons {W G} {R : Rd}
    (equal unequal incongruent : Array (table.Table Unit) 2#usize)
    (h : CacheOK W G R)
    (hentries : ∀ (i : Nat) (hi : i < 2) k,
      TableHas (equal.val[i]'(by simpa using hi)) k () → ConversionKey W G R k) :
    CacheOK W G ⟨R.names, { R.s with equal, unequal, incongruent }, R.environment⟩ := by
  let R' : Rd := ⟨R.names, { R.s with equal, unequal, incongruent }, R.environment⟩
  have hx : StoreExtends R R' := comparisons_store_extends R equal unequal incongruent
  exact {
  types := fun v t ht => by
    obtain ⟨a, τ, ha, hτ, hs, hu, hd⟩ := h.types v t ht
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, hs, hu, hd⟩
  infer := fun k t stamp ht => by
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hu, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he.mono hx, hτ.mono hx, hs, hu, hev⟩
  eval := fun k v ht => by
    obtain ⟨env, e, σ, a, hk, he, ha, hs, hu, hev⟩ := h.eval k v ht
    exact ⟨env, e, σ, a, hk, he.mono hx, ha.mono hx, hs, hu, hev⟩
  domains := fun v slot hs hd => by
    obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := h.domains v slot hs hd
    exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hu, hev⟩
  whnf := fun v slot r hs hm => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf v slot r hs hm
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  red := fun v slot r hs hm hr => by
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red v slot r hs hm hr
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
  equal := fun i hi k hk => by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := hentries i hi k hk
    exact ⟨x, y, a, b, hkey, ha.mono hx, hb.mono hx, hev⟩
  checked := fun k t hk => by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hs, hu, hev⟩ := h.checked k t hk
    exact ⟨v, sc, a, τ, hkey, ha.mono hx, hτ.mono hx, hs, hu, hev⟩
  props := fun v b hp => by
    obtain ⟨a, ha, hev⟩ := h.props v b hp
    exact ⟨a, ha.mono hx, hev⟩
  constTypes := fun n l t ht => by
    obtain ⟨us, τ, hus, hτ, hs, hi, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hx.lvls hus, hτ.mono hx, hs, hi, hev⟩
  unfolded := fun n l t ht => by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hs, hl, hi, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hx.lvls hus, ha.mono hx, hb, hd, hk, hs, hl, hi, hev⟩
  rules := fun recursor rhs l t ht => by
    obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hi, hev⟩ :=
      h.rules recursor rhs l t ht
    exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hx.lvls hus, hl, ha.mono hx,
      hb, hi, hev⟩
  native := h.native
  signatures := h.signatures
  consts := fun k v hk => by
    obtain ⟨subst, e, f, a, hkey, hf, ha, hb, hi, hev⟩ := h.consts k v hk
    exact ⟨subst, e, f, a, hkey, hx.subst hf, ha.mono hx, hb, hi, hev⟩
  literals := fun e v hl => by
    obtain ⟨a, ha, hb, hi, hev⟩ := h.literals e v hl
    exact ⟨a, ha.mono hx, hb, hi, hev⟩
  constInfer := fun k t l checked hk => by
    obtain ⟨subst, e, n, tus, ls, f, τ, hkey, hf, hn, hargs, hl, hτ, hb, hi, hct, hev⟩ :=
      h.constInfer k t l checked hk
    exact ⟨subst, e, n, tus, ls, f, τ, hkey, hx.subst hf, hn, hargs, hx.lvls hl, hτ.mono hx, hb,
      hi, hct, hev⟩
  stringTypes := h.stringTypes
  levelEqs := h.levelEqs.mono hx.levels
  scopes := h.scopes
  sorts := fun l v hl => by
    obtain ⟨u, hu, hv, hi⟩ := h.sorts l v hl
    exact ⟨u, hx.lvl hu, hv.mono hx, hi⟩
  natIds := fun b v hb => by
    obtain ⟨k, hk, hv, hi⟩ := h.natIds b v hb
    exact ⟨k, hk, hv.mono hx, hi⟩
  vars := fun k v hk => by
    obtain ⟨level, ty, τ, hkey, hty, hv, hu⟩ := h.vars k v hk
    exact ⟨level, ty, τ, hkey, hty.mono hx, hv.mono hx, hu⟩
  heads := fun k v hk => by
    obtain ⟨n, l, us, c, hkey, hus, hv, hi⟩ := h.heads k v hk
    exact ⟨n, l, us, c, hkey, hx.lvls hus, hv.mono hx, hi⟩
  apps := fun k v hk => by
    obtain ⟨f, a, hd, es, ca, hkey, hf, ha, hv, hu⟩ := h.apps k v hk
    exact ⟨f, a, hd, es, ca, hkey, hf.mono hx, ha.mono hx, hv.mono hx, hu⟩
  projApps := fun f elim v hl => by
    obtain ⟨hd, es, ce, hf, he, hv, hu⟩ := h.projApps f elim v hl
    exact ⟨hd, es, ce, hf.mono hx, he.mono hx, hv.mono hx, hu⟩
  extended := fun k e hk => by
    obtain ⟨parent, value, hkey, hp, hv, he, hu⟩ := h.extended k e hk
    exact ⟨parent, value, hkey, hx.isSome_env hp, hx.isSome_val hv, hx.isSome_env he, hu⟩
  frameIds := fun hh f hk => by
    obtain ⟨node, fr, σ, hn, hf, hfr, hσ, hex, hu⟩ := h.frameIds hh f hk
    refine ⟨node, fr, σ, hx.envs _ _ hn, hf, hx.frames _ _ hfr, hσ.mono hx, fun i v hi hb hv => ?_, hu⟩
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hex i v hi hb hv)
    rw [hx.vals _ _ hx']; rfl
  pruned := fun e node hn hp => by
    obtain ⟨σ, σ', hσ, hσ', hs, hc, hu⟩ := h.pruned e node hn hp
    exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hs, hc, hu⟩
  substIds := fun n l s hs => by
    obtain ⟨sb, d, us, hsb, hd, hus, hr, hi⟩ := h.substIds n l s hs
    exact ⟨sb, d, us, hx.substs _ _ hsb, hd, hx.lvls hus, hr.mono hx, hi⟩
  substLevels := fun s l r hl => by
    obtain ⟨f, u, hf, hu, hr⟩ := h.substLevels s l r hl
    exact ⟨f, u, hx.subst hf, hx.lvl hu, hx.lvl hr⟩
  substLists := fun s l r hl => by
    obtain ⟨f, us, hf, hus, hr⟩ := h.substLists s l r hl
    exact ⟨f, us, hx.subst hf, hx.lvls hus, hx.lvls hr⟩
  imported := fun l r hl => by
    obtain ⟨u, hu, hr⟩ := h.imported l r hl
    exact ⟨u, hu, hx.lvl hr⟩
  constLists := fun e l hl => by
    obtain ⟨n, tus, ls, hn, ha, hr⟩ := h.constLists e l hl
    exact ⟨n, tus, ls, hn, ha, hx.lvls hr⟩
  listIds := fun b l hl => hx.lists _ _ (h.listIds b l hl)
  localIds := fun c i ty value v hl => by
    obtain ⟨hv, ho⟩ := h.localIds c i ty value v hl
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨by rw [hx.vals _ _ hx']; rfl, ho⟩ }

/-- Replacing the comparison caches with justified entries preserves the engine invariant. -/
theorem Inv.setComparisons {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (equal unequal incongruent : Array (table.Table Unit) 2#usize)
    (hentries : ∀ (i : Nat) (hi : i < 2) k,
      TableHas (equal.val[i]'(by simpa using hi)) k () →
        ConversionKey W G (Rd.ofEngine names en) k)
    (hclear : ∀ (i : Nat) (hi : i < 2), TableClearable (equal.val[i]'(by simpa using hi))) :
    Inv W G Δ names { en with s := { en.s with equal, unequal, incongruent } } := by
  have hx := comparisons_store_extends (Rd.ofEngine names en) equal unequal incongruent
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setComparisons equal unequal incongruent hentries,
    ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, {h.clearable with equal := hclear}, h.memoPrefixes.of_eq hx rfl rfl rfl rfl, h.localFresh⟩
  · refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he⟩
    · intro i ty value v hv
      obtain ⟨l, hl, hr⟩ := h.frame.created i ty value v hv
      exact ⟨l, hl, hr.mono hx⟩
  · refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer,
      h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn



end Kernel.Proof.Nbe


namespace Kernel.Proof.Nbe

/-- Successful array indexing returns the selected occupied cell. -/
theorem array_index_some {α : Type} {n : Usize} {arr : Array α n} {i x}
    (h : Array.index_usize arr i = ok x) : arr.val[i.val]? = some x := by
  unfold Array.index_usize at h
  cases hg : arr[i]? with
  | none => simp only [hg] at h; simp at h
  | some a =>
    simp only [hg] at h
    cases Result.ok_injective h
    rfl

/-- A mutable array read returns its original cell and the single-cell update. -/
theorem array_index_mut {α : Type} {n : Usize} {arr : Array α n} {i x} {back : α → Aeneas.Std.Array α n}
    (h : Array.index_mut_usize arr i = ok (x, back)) :
    ∃ hi : i.val < arr.val.length, x = arr.val[i.val] ∧ back = Aeneas.Std.Array.set arr i := by
  unfold Array.index_mut_usize at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hg := array_index_some hv
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hg
  exact ⟨hi, hx.symm, rfl⟩

/-- Inserting a justified equality preserves every comparison-cache certificate. -/
theorem equal_insert_inv {W G Δ names self eager t back key t'}
    (hi : Inv W G Δ names self)
    (hindex : Array.index_mut_usize self.s.equal eager = ok (t, back))
    (hins : table.Table.insert (BuiltinCopy Unit) Tuple.Insts.CoreDefaultDefault t key () = ok t')
    (hkey : ConversionKey W G (Rd.ofEngine names self) key) :
    Inv W G Δ names {self with s := {self.s with equal := back t'}} ∧
      EngineExtends G G (Rd.ofEngine names self) (Rd.ofEngine names {self with s := {self.s with equal := back t'}}) := by
  obtain ⟨hbound, rfl, rfl⟩ := array_index_mut hindex
  have hentries : ∀ (i : Nat) (hib : i < 2) k,
      TableHas ((Aeneas.Std.Array.set self.s.equal eager t').val[i]'(by simpa using hib)) k () →
        ConversionKey W G (Rd.ofEngine names self) k := by
    intro i hib k ht
    by_cases heq : eager.val = i
    · subst i
      simp only [Array.set_val_eq, List.getElem_set_self] at ht
      rcases table_insert_has hins ht with ⟨rfl, _⟩ | hold
      · exact hkey
      · exact hi.cache.equal eager.val hib k hold
    · simp only [Array.set_val_eq, List.getElem_set_ne heq] at ht
      exact hi.cache.equal i hib k ht
  exact ⟨hi.setComparisons _ self.s.unequal self.s.incongruent hentries (by
    intro i hib
    by_cases heq : eager.val = i
    · subst i
      simpa only [Array.set_val_eq, List.getElem_set_self] using (hi.clearable.equal eager.val hib).insert hins
    · simpa only [Array.set_val_eq, List.getElem_set_ne heq] using hi.clearable.equal i hib),
    (comparisons_store_extends _ _ _ _).issued⟩

/-- Recording a congruence verdict preserves the invariant and its equality evidence. -/
theorem NeedsBC.recordCongruence_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.RecordCongruenceSpec W names := by
  intro self eager key same decided store hc G Δ x y a b hi hk ha hb hev
  unfold nbe.Store.record_congruence at hc
  cases same with
  | true =>
    simp only [ite_true] at hc
    obtain ⟨⟨t, back⟩, hindex, hc⟩ := bind_eq_ok hc
    obtain ⟨t', hins, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    exact equal_insert_inv hi hindex hins ⟨x, y, a, b, hk, ha, hb, ((hev rfl).evidence trivial).conversion⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hc
    cases decided with
    | false =>
      cases Result.ok_injective hc
      exact ⟨hi, .refl _⟩
    | true =>
      obtain ⟨⟨t, back⟩, hindex, hc⟩ := bind_eq_ok hc
      obtain ⟨t', hins, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      exact ⟨hi.setComparisons self.s.equal self.s.unequal (back t') hi.cache.equal hi.clearable.equal,
        (comparisons_store_extends _ _ _ _).issued⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

/-- Recording a batch of visited comparisons preserves the invariant and store readings. -/
theorem NeedsBC.recordComparisons_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.RecordComparisonsSpec W names := by
  unfold NeedsBC.RecordComparisonsSpec
  intro iter self eager verdict
  revert iter self
  partial_induct nbe.Engine.conv_loop1
  intro recurse ih iter self self' hc G Δ hi hbatch
  cases iter with
  | mk keys =>
    cases keys with
    | nil =>
      simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at hc
      cases Result.ok_injective hc
      exact ⟨hi, .refl _⟩
    | cons key keys =>
      simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at hc
      cases verdict with
      | true =>
        simp only [ite_true] at hc
        obtain ⟨⟨t, back⟩, hindex, hc⟩ := bind_eq_ok hc
        obtain ⟨t', hins, hc⟩ := bind_eq_ok hc
        obtain ⟨hi', hx⟩ := equal_insert_inv hi hindex hins (hbatch rfl key (by simp))
        obtain ⟨hi'', hx'⟩ := ih _ _ _ hc G Δ hi' (fun _ k hk => by
          obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := hbatch rfl k (List.mem_cons_of_mem key hk)
          exact ⟨x, y, a, b, hkey, ha.mono hx, hb.mono hx, hev⟩)
        exact ⟨hi'', hx.trans hx'⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hc
        split at hc
        · exact ih _ _ _ hc G Δ hi (by simp)
        · obtain ⟨⟨t, back⟩, hindex, hc⟩ := bind_eq_ok hc
          obtain ⟨t', hins, hc⟩ := bind_eq_ok hc
          have hi' := hi.setComparisons self.s.equal (back t') self.s.incongruent hi.cache.equal hi.clearable.equal
          obtain ⟨hi'', hx'⟩ := ih _ _ _ hc G Δ hi' (by simp)
          exact ⟨hi'', ((comparisons_store_extends _ _ _ _).issued (G := G) (G' := G)).trans hx'⟩

end Kernel.Proof.Nbe
