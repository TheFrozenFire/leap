import Proof.Nbe.ReductionUnfold
import Proof.Nbe.ReductionDecl
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Equality of definition-memo keys compares the name and level-list handles. -/
theorem name_list_eq_spec : Model.EqSpec
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq) := by
  intro a b
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqU32.eq,
    nbe.List.Insts.CoreCmpPartialEqList.eq]
  split <;> simp_all

/-- A level-list reader preserves its levelwise reading. -/
theorem view_levels_spec {view : nbe.View} {names levels us ls}
    (hr : Rd.LvlsReads ⟨names, view.s, view.env⟩ levels us) (h : nbe.View.levels view levels = ok ls) :
    List.Forall₂ (Rd.LvlReads ⟨names, view.s, view.env⟩) ls.val us := by
  unfold nbe.View.levels at h
  simp only [lift, bind_ok] at h
  obtain ⟨ls', hl, hr⟩ := hr
  have hi := vec_index h
  rw [U32.cast_Usize_val_eq, hl] at hi
  cases hi
  exact hr

/-- Definition memos do not change any representation data. -/
theorem StoreExtends.setUnfolded (R : Rd) (memo) :
    StoreExtends R ⟨R.names, { R.s with unfolded := memo }, R.environment⟩ :=
  ⟨Spec.ArenaExtends.refl _, Spec.ArenaExtends.refl _, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Recording an independently evaluated definition preserves the full invariant. -/
theorem Inv.setUnfolded {W G Δ names} {en : nbe.Engine} {n levels value old memo}
    (hinv : Inv W G Δ names en)
    (hi : std.collections.hash.map.HashMap.insert
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 nbe.List.Insts.CoreCmpEq)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash nbe.List.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher en.s.unfolded (n, levels) value =
        ok (old, memo))
    (hv : ∃ us d body hints a, (Rd.ofEngine names en).LvlsReads levels us ∧
      ReadsVal (Rd.ofEngine names en) value a ∧ Closed a ∧ W.decl n = some d ∧
      d.kind = .Definition body hints ∧ d.Safe ∧ d.params.length = us.length ∧
      G.handles.val value = .independent ∧
      Evidence W G.locals .independent (.eval (CEnv.root d.params us) body a)) :
    Inv W G Δ names { en with s := { en.s with unfolded := memo } } := by
  have hx := StoreExtends.setUnfolded (Rd.ofEngine names en) memo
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
    unfolded := ?_
    rules := fun n rhs l t ht => by
      obtain ⟨d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hi, hev⟩ :=
        h.rules n rhs l t ht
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
    intro n' levels' t ht
    rw [Terms.map_insert_contents name_list_eq_spec hi] at ht
    by_cases he : (n', levels') = (n, levels)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp only [Model.FiniteMap.lookup_put_same] at ht
      cases ht
      obtain ⟨us, d, body, hints, a, hl, ha, hb, hd, hk, hs, hn, ho, hev⟩ := hv
      exact ⟨us, d, body, hints, a, hx.lvls hl, ha.mono hx, hb, hd, hk, hs, hn, ho, hev⟩
    · rw [Model.FiniteMap.lookup_put_other _ _ _ _ he] at ht
      obtain ⟨us, d, body, hints, a, hl, ha, hb, hd, hk, hs, hn, ho, hev⟩ := hinv.cache.unfolded n' levels' t ht
      exact ⟨us, d, body, hints, a, hx.lvls hl, ha.mono hx, hb, hd, hk, hs, hn, ho, hev⟩

  · exact ⟨hinv.handles.slots, hinv.handles.envs, hinv.handles.spines, hinv.handles.root,
      hinv.handles.empty, hinv.handles.localHeads, hinv.handles.unused, hinv.handles.substRoots⟩

/-- Definition evaluation and memo replay produce independent, scoped body evaluations. -/
theorem definition_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hroot : NeedsBR.SubstRootSpec W names) (hsyntax : NeedsBR.DefinitionSyntaxSpec W names) :
    Contract.definition W names (Proof.Core.body fs) := by
  intro self n levels out h G Δ us hinv hus
  dsimp only [Proof.Core.definition, Proof.Core.body] at h
  rw [Terms.map_get_lookup name_list_eq_spec] at h
  simp only [bind_ok] at h
  cases hm : self.s.unfolded.contents.lookup (n, levels) with
  | some v =>
    simp only [hm] at h
    cases Result.ok_injective h
    obtain ⟨us', d, value, hints, a, hus', ha, hb, hd, hk, hsafe, hlen, hu, hev⟩ :=
      hinv.cache.unfolded n levels v hm
    have he := Rd.LvlsReads.functional hus hus'
    subst us'
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun opt hop r hr => by
        cases hop; cases hr
        exact ⟨a, ha, fun k _ => hb k, by rw [hu]; exact LocalOrigin.Refines.refl _,
          fun d' hc ho hp hs => ⟨d, value, hints, hd, hk, hsafe, hlen, hev d' hc ho⟩⟩⟩
  | none =>
    simp only [hm] at h
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    cases Result.ok_injective hview
    obtain ⟨decl, hdecl, h⟩ := bind_eq_ok h
    cases decl with
    | Err err =>
      dsimp! at h
      cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
        fun _ hv => by cases hv⟩
    | Ok decl =>
      obtain ⟨di, hdi, hread⟩ := hinv.world.declRead hdecl
      cases hk : decl.kind <;> simp only [hk] at h
      all_goals try
        cases Result.ok_injective h
        exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
          fun opt hop _ hr => by cases hop; cases hr⟩
      rename_i value hints
      split at h
      · cases Result.ok_injective h
        exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
          fun opt hop _ hr => by cases hop; cases hr⟩
      · rename_i hsafe1
        split at h
        · cases Result.ok_injective h
          exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
            fun opt hop _ hr => by cases hop; cases hr⟩
        · rename_i hsafe2
          obtain ⟨ls, hls, h⟩ := bind_eq_ok h
          have hrs := view_levels_spec hus hls
          split at h
          · cases Result.ok_injective h
            exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
              fun opt hop _ hr => by cases hop; cases hr⟩
          · rename_i hlen
            have hkind : di.kind = .Definition value hints := hread.kind.trans hk
            have hsafe : di.Safe := by
              constructor
              · rw [hread.unsafe_]; simpa using hsafe1
              · rw [hread.partial_]; simpa using hsafe2
            have harity : di.params.length = us.length := by
              have hh : decl.params.val.length = ls.val.length := by simpa using hlen
              exact hread.params.length_eq.symm.trans (hh.trans hrs.length_eq)
            obtain ⟨⟨r1, en1⟩, hsubst, h⟩ := bind_eq_ok h
            obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
              hroot self n levels _ hsubst G Δ us di hinv hus hdi harity
            cases r1 with
            | Err err =>
              dsimp! at h
              cases Result.ok_injective h
              exact ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, fun _ hv => by cases hv⟩
            | Ok root =>
              obtain ⟨hr, hro⟩ := hq1 root rfl
              have heo : G1.termOrigin W Δ1 root value = .independent := by
                unfold Ghost.termOrigin
                rw [hro, termOrigin_closed (hsyntax self G Δ n di value hints hinv hdi hkind)]
                rfl
              dsimp! at h
              obtain ⟨⟨r2, en2⟩, heval, h⟩ := bind_eq_ok h
              obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
                ih.eval en1 root value _ heval G1 Δ1 (CEnv.root di.params us) hinv1 hr
                  trivial (by unfold Ghost.UsableEnv; rw [hro]; trivial)
                  (TermScoped.of_no_free (hsyntax self G Δ n di value hints hinv hdi hkind))
              cases r2 with
              | Err err =>
                dsimp! at h
                cases Result.ok_injective h
                exact ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hinv2, hx1.trans hx2,
                  fun _ hv => by cases hv⟩
              | Ok result =>
                dsimp! at h
                obtain ⟨⟨old, memo⟩, hi, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                obtain ⟨a, ha, hb, hu, hat⟩ := hq2 result rfl
                rw [heo] at hu hat
                have hclosed : Closed a := fun k => hb k trivial
                have horig := hu.eq_independent
                have hmem := hinv2.setUnfolded hi
                  ⟨us, di, value, hints, a, (hx1.trans hx2).lvls hus, ha, hclosed, hdi, hkind,
                    hsafe, harity, horig, hat.evidence trivial⟩
                exact ⟨G2, Δ2, hg1.trans hg2 hx1, hfg1.trans hfg2, hmem, (hx1.trans hx2).trans (StoreExtends.setUnfolded _ memo).issued,
                  fun opt hop r hr => by
                    cases hop; cases hr
                    exact ⟨a, ha.mono (StoreExtends.setUnfolded _ memo), fun k _ => hclosed k, hu,
                      fun d hc ho hp hs => ⟨di, value, hints, hdi, hkind, hsafe, harity, hat d hc ho hp hs⟩⟩⟩

end Kernel.Proof.Nbe
