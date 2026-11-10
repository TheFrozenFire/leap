import Proof.Nbe.SortPrimitiveBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000

/-- Appending Nat payloads and updating their interner preserves existing readings. -/
theorem nats_store_extends (R : Rd)
    (nats : alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint))
    (ids : std.collections.hash.map.HashMap num_bigint.biguint.BigUint nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hold : ∀ (i : Nat) x, R.s.nats.val[i]? = some x → nats.val[i]? = some x) :
    StoreExtends R ⟨R.names, {R.s with nats, nat_ids := ids}, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, hold, fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Preserved payloads and justified Nat interning entries preserve cache evidence. -/
theorem CacheOK.setNats {W G} {R : Rd}
    (nats : alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint))
    (ids : std.collections.hash.map.HashMap num_bigint.biguint.BigUint nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hold : ∀ (i : Nat) x, R.s.nats.val[i]? = some x → nats.val[i]? = some x)
    (h : CacheOK W G R)
    (hids : ∀ b v, Model.FiniteMap.lookup ids.contents b = some v →
      ∃ k, Spec.NatReads b k ∧ ReadsVal R v (.nat k) ∧ G.handles.val v = .independent) :
    CacheOK W G ⟨R.names, {R.s with nats, nat_ids := ids}, R.environment⟩ := by
  have hx := nats_store_extends R nats ids hold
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
    obtain ⟨k, hk, hv, hi⟩ := hids b v hb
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

/-- Nat payload and interner growth preserves the evaluator invariant. -/
theorem Inv.setNats {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (nats : alloc.vec.Vec (alloc.sync.Arc num_bigint.biguint.BigUint))
    (ids : std.collections.hash.map.HashMap num_bigint.biguint.BigUint nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (hold : ∀ (i : Nat) x, en.s.nats.val[i]? = some x → nats.val[i]? = some x)
    (hids : ∀ b v, Model.FiniteMap.lookup ids.contents b = some v →
      ∃ k, Spec.NatReads b k ∧ ReadsVal (Rd.ofEngine names en) v (.nat k) ∧ G.handles.val v = .independent) :
    Inv W G Δ names {en with s := {en.s with nats, nat_ids := ids}} := by
  have hx := nats_store_extends (Rd.ofEngine names en) nats ids hold
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setNats nats ids hold hids,
    ⟨h.handles.slots, h.handles.envs, h.handles.spines, h.handles.root, h.handles.empty, h.handles.localHeads, h.handles.unused, h.handles.substRoots⟩, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, {h.clearable with }, h.memoPrefixes.of_eq hx rfl rfl rfl rfl, h.localFresh⟩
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

/-- BigUint equality is lawful for its identity-keyed interner. -/
theorem biguint_eq_spec : Model.EqSpec num_bigint.biguint.BigUint.Insts.CoreCmpEq := by
  classical
  intro a b
  simp only [num_bigint.biguint.BigUint.Insts.CoreCmpEq,
    num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq]
  congr 1
  by_cases h : a = b
  · subst b; simp
  · have hv : a.val ≠ b.val := by intro hv; apply h; cases a; cases b; cases hv; rfl
    simp [h, hv]

/-- Nat interning preserves the evaluator invariant and returns the requested independent numeral. -/
theorem NeedsBE.nat_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.NatSpec W names := by
  intro self n v en hc G Δ hi
  unfold nbe.Engine.nat at hc
  obtain ⟨hit, hh, hc⟩ := bind_eq_ok hc
  rw [Terms.map_get_lookup biguint_eq_spec self.s.nat_ids n] at hh
  have hh := Result.ok_injective hh
  cases hit with
  | some found =>
    cases Result.ok_injective hc
    obtain ⟨k, hk, hv, ho⟩ := hi.cache.natIds n v hh
    change k = n.val at hk
    rw [hk] at hv
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ hr => by cases hr; exact ⟨hv, ho⟩⟩
  | none =>
    obtain ⟨idx, hid, hc⟩ := bind_eq_ok hc
    simp only [num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone, bind_ok, lift] at hc
    obtain ⟨nats, hnats, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨w, en1⟩, hp, hc⟩ := bind_eq_ok hc
    obtain ⟨⟨old, ids⟩, hins, hc⟩ := bind_eq_ok hc
    cases Result.ok_injective hc
    have hnats := vec_push hnats
    have hold : ∀ (i : Nat) x, self.s.nats.val[i]? = some x → nats.val[i]? = some x := by
      intro i x h
      rw [hnats, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
      exact h
    have hi0 := hi.setNats nats self.s.nat_ids hold hi.cache.natIds
    have hx0 := nats_store_extends (Rd.ofEngine names self) nats self.s.nat_ids hold
    obtain ⟨hi1, hg1, hx1, hv⟩ := hi0.push hp .independent trivial
      (by intros; contradiction) trivial (by intros; contradiction)
      (by intros; contradiction) trivial
    have hr : ReadsVal (Rd.ofEngine names en1) v (.nat n.val) := by
      apply Reads.nat hv
      refine ⟨n, ?_, rfl⟩
      obtain ⟨_, _, _, hen⟩ := push_structure hp
      rw [hen]
      change nats.val[idx.val]? = some n
      simp [hnats, id_val hid, alloc.sync.Arc.new]
    have ho : (G.withVal v .independent).handles.val v = .independent := by simp [Ghost.withVal]
    have hids : ∀ b r, Model.FiniteMap.lookup ids.contents b = some r →
        ∃ k, Spec.NatReads b k ∧ ReadsVal (Rd.ofEngine names en1) r (.nat k) ∧
          (G.withVal v .independent).handles.val r = .independent := by
      intro b r hb
      rw [Terms.map_insert_contents biguint_eq_spec hins] at hb
      by_cases he : b = n
      · subst b
        rw [Model.FiniteMap.lookup_put_same] at hb
        cases hb
        exact ⟨n.val, rfl, hr, ho⟩
      · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at hb
        exact hi1.cache.natIds b r hb
    have hx2 := nats_store_extends (Rd.ofEngine names en1) en1.s.nats ids (fun _ _ h => h)
    exact ⟨G.withVal v .independent, Δ, (GhostExtends.refl G (Rd.ofEngine names self)).trans hg1 hx0, .refl _,
      hi1.setNats en1.s.nats ids (fun _ _ h => h) hids, (hx0.issued (G := G) (G' := G)).trans
        ((hx1.issued (EvaluatorIssuance.push (G := G) (o := .independent) hp
          (by intro c equal; cases equal))).trans hx2.issued),
      fun _ h => by cases h; exact ⟨hr.mono hx2, ho⟩⟩

end Kernel.Proof.Nbe
