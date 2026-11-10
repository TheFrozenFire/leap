import Proof.Nbe.ReductionDefinition

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Rule-cache keys compare the owner, rule expression and universe-list handle. -/
theorem rule_key_eq_spec : Model.EqSpec
    (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32) := by
  intro lhs rhs
  rcases lhs with ⟨a, b, c⟩
  rcases rhs with ⟨x, y, z⟩
  simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, core.cmp.impls.PartialEqU32.eq]
  split <;> simp_all
  split <;> simp_all

/-- Rule memos preserve all representation data. -/
theorem StoreExtends.setRules (R : Rd) (memo) :
    StoreExtends R ⟨R.names, { R.s with rules := memo }, R.environment⟩ :=
  ⟨Spec.ArenaExtends.refl _, Spec.ArenaExtends.refl _, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- A rule memo retains evidence for its recursor owner and universe arguments. -/
theorem Inv.setRules {W G Δ names} {en : nbe.Engine} {n levels rhs value old memo}
    (hinv : Inv W G Δ names en)
    (hi : std.collections.hash.map.HashMap.insert
      (TupleVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32)
      (TupleTBC.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher en.s.rules (n, rhs, levels) value =
        ok (old, memo))
    (hv : ∃ d np ni nm nmin rs k induct us a,
      W.decl n = some d ∧ d.kind = .Recursor np ni nm nmin rs k induct ∧
      (∃ r ∈ rs.val, r.rhs = rhs) ∧ (Rd.ofEngine names en).LvlsReads levels us ∧
      d.params.length = us.length ∧ ReadsVal (Rd.ofEngine names en) value a ∧ Closed a ∧
      G.handles.val value = .independent ∧
      Evidence W G.locals .independent (.eval (CEnv.root d.params us) rhs a)) :
    Inv W G Δ names { en with s := { en.s with rules := memo } } := by
  have hx := StoreExtends.setRules (Rd.ofEngine names en) memo
  refine ⟨?_, hinv.current, hinv.scope, ?_, ?_, ?_, ?_, ⟨hinv.termScopes.declarations, hinv.termScopes.closures, hinv.termScopes.localHeads⟩, hinv.prefixes.transfer hx rfl rfl, hinv.termStore, hinv.termRoots.congr rfl rfl rfl rfl, { hinv.clearable with }, (by first | exact hinv.memoPrefixes | exact hinv.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), hinv.localFresh⟩
  · refine ⟨hinv.frame.depth, hinv.frame.scope, hinv.frame.params, hinv.frame.context,
      ?_, hinv.frame.rigidFree, ?_, hinv.frame.termLocals, hinv.frame.recorded⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hj, hv, hr, hev⟩ := hinv.frame.locals i l hl
      exact ⟨info, term, ht, hi, hj, hv, hr.mono hx, hev⟩
    · intro i ty value v hv
      obtain ⟨l, hl, hr⟩ := hinv.frame.created i ty value v hv
      exact ⟨l, hl, hr.mono hx⟩
  · refine ⟨hinv.world.nameKeys, ?_, hinv.world.levels, hinv.world.decls,
      hinv.world.installer, hinv.world.known, hinv.world.natOp, hinv.world.authorized, hinv.world.levelsComplete, hinv.world.natConstructors, hinv.world.storage, hinv.world.environment, hinv.world.constructorFields, hinv.world.declarationUniverses⟩
    intro view e node hv hn
    cases Result.ok_injective hv
    exact hinv.world.terms _ e node rfl hn
  · exact ⟨hinv.store.extended, hinv.store.classes, hinv.store.emptySpine, hinv.store.rootEnv.mono hx, (by first | exact hinv.store.emptyLevels | exact hx.lvls hinv.store.emptyLevels), hinv.store.spines, hinv.store.universes, hinv.store.strings, ⟨hinv.store.bounds.vals, hinv.store.bounds.envs, hinv.store.bounds.spines, hinv.store.bounds.lists⟩, hinv.store.frameStorage⟩
  · have h := hinv.cache
    refine {
    types := fun v t ht => by
      obtain ⟨a, τ, ha, hτ, hs, hu, hd⟩ := h.types v t ht
      exact ⟨a, τ, ha.mono hx, hτ.mono hx, hs, hu, hd⟩
    infer := fun k t stamp ht => by
      obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hu, hev⟩ := h.infer k t stamp ht
      exact ⟨env, e, σ, τ, hk, he.mono hx, hτ.mono hx, hs, hu, hev⟩
    eval := fun k v ht => by
      obtain ⟨env, e, σ, a, hk, he, ha, hs, hu, hev⟩ := h.eval k v ht
      exact ⟨env, e, σ, a, hk, he.mono hx, ha.mono hx, hs, hu, hev⟩
    domains := fun v slot hv hn => by
      obtain ⟨a, D, ha, hD, hb, hu, hev⟩ := h.domains v slot hv hn
      exact ⟨a, D, ha.mono hx, hD.mono hx, hb, hu, hev⟩
    whnf := fun v slot r hv hm => by
      obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.whnf v slot r hv hm
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
    red := fun v slot r hv hm hs => by
      obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := h.red v slot r hv hm hs
      exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
    equal := fun i hi k hk => by
      obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal i hi k hk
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
      obtain ⟨us, d, body, hints, a, hl, ha, hb, hd, hk, hs, hn, ho, hev⟩ := h.unfolded n l t ht
      exact ⟨us, d, body, hints, a, hx.lvls hl, ha.mono hx, hb, hd, hk, hs, hn, ho, hev⟩
    rules := ?_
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
    extended := h.extended
    frameIds := fun hh f hk => by
      obtain ⟨node, fr, σ, hn, hf, hfr, hσ, hex, hu⟩ := h.frameIds hh f hk
      refine ⟨node, fr, σ, hx.envs _ _ hn, hf, hx.frames _ _ hfr, hσ.mono hx, fun i v hi hb hv => ?_, hu⟩
      obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hex i v hi hb hv)
      rw [hx.vals _ _ hx']; rfl
    pruned := fun e node hn hp => by
      obtain ⟨σ, σ', hσ, hσ', hsub, hcell, hu⟩ := h.pruned e node hn hp
      exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hsub, hcell, hu⟩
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
    intro n' rhs' levels' t ht
    rw [Terms.map_insert_contents rule_key_eq_spec hi] at ht
    by_cases he : (n', rhs', levels') = (n, rhs, levels)
    · have hn := congrArg Prod.fst he
      have hrhs := congrArg (fun p => p.2.1) he
      have hl := congrArg (fun p => p.2.2) he
      dsimp only at hn hrhs hl
      subst n'; subst rhs'; subst levels'
      rw [Model.FiniteMap.lookup_put_same] at ht
      cases ht
      obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, ho, hev⟩ := hv
      exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hx.lvls hus, hl,
        ha.mono hx, hb, ho, hev⟩
    · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at ht
      obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, ho, hev⟩ :=
        hinv.cache.rules n' rhs' levels' t ht
      exact ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hx.lvls hus, hl,
        ha.mono hx, hb, ho, hev⟩

  · exact ⟨hinv.handles.slots, hinv.handles.envs, hinv.handles.spines, hinv.handles.root,
      hinv.handles.empty, hinv.handles.localHeads, hinv.handles.unused, hinv.handles.substRoots⟩


end Kernel.Proof.Nbe
