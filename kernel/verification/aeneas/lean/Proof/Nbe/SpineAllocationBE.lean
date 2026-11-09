import Proof.Nbe.Fresh
import Proof.Nbe.NeedsBE
import Proof.Nbe.ProjectBE
import Proof.Nbe.SortPrimitiveBE
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Updating spine origins leaves every value, environment, local and scope origin fixed. -/
def Ghost.withSpines (G : Ghost) (origins : U32 → LocalOrigin) : Ghost :=
  {G with handles := {G.handles with spine := origins}}

/-- Appending spine nodes preserves existing readings. -/
theorem spines_store_extends (R : Rd)
    (spines : alloc.vec.Vec nbe.SpineNode)
    (hold : ∀ (i : Nat) x, R.s.spines.val[i]? = some x → spines.val[i]? = some x) :
    StoreExtends R ⟨R.names, {R.s with spines}, R.environment⟩ :=
  ⟨.refl _, .refl _, fun _ _ h => h, fun _ _ h => h, hold,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, .refl _⟩

/-- Preserved spine nodes preserve cache evidence. -/
theorem CacheOK.setSpines {W G} {R : Rd}
    (spines : alloc.vec.Vec nbe.SpineNode)
    (hold : ∀ (i : Nat) x, R.s.spines.val[i]? = some x → spines.val[i]? = some x)
    (h : CacheOK W G R)
    (origins : U32 → LocalOrigin) :
    CacheOK W (G.withSpines origins) ⟨R.names, {R.s with spines}, R.environment⟩ := by
  have hx := spines_store_extends R spines hold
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

/-- Spine arena growth preserves the evaluator invariant. -/
theorem Inv.setSpines {W G Δ names} {en : nbe.Engine}
    (h : Inv W G Δ names en)
    (spines : alloc.vec.Vec nbe.SpineNode)
    (hold : ∀ (i : Nat) x, en.s.spines.val[i]? = some x → spines.val[i]? = some x)
    (origins : U32 → LocalOrigin)
    (hm : SpineMetadata spines) (hb : spines.val.length ≤ U32.max - 1)
    (hh : HandlesOK W (G.withSpines origins).handles
      (Rd.ofEngine names {en with s := {en.s with spines}})) :
    Inv W (G.withSpines origins) Δ names {en with s := {en.s with spines}} := by
  have hx := spines_store_extends (Rd.ofEngine names en) spines hold
  refine ⟨?_, h.current, h.scope, ?_, ⟨h.store.extended, h.store.classes, hx.isSome_spine h.store.emptySpine, h.store.rootEnv.mono hx, h.store.emptyLevels, hm, h.store.universes, h.store.strings, ⟨h.store.bounds.vals, h.store.bounds.envs, hb, h.store.bounds.lists⟩, h.store.frameStorage⟩,
    h.cache.setSpines spines hold origins,
    hh, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl, {h.clearable with }, h.memoPrefixes.of_eq hx rfl rfl rfl rfl, h.localFresh⟩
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

/-- Appending a coherent spine node issues its origin and preserves existing handles. -/
theorem Inv.pushSpine {W G Δ names en node parent sp spines}
    (hi : Inv W G Δ names en) (hp : alloc.vec.Vec.push en.s.spines node = ok spines)
    (hid : nbe.id (alloc.vec.Vec.len en.s.spines) = ok sp)
    (hparent : en.s.spines.val[node.prev.val]? = some parent)
    (hlen : node.len.val = parent.len.val + 1)
    (hproj : node.projections.val = parent.projections.val + elimProjections node.elim)
    (o : LocalOrigin) (ho : (G.handles.spine node.prev).Refines o)
    (ha : ∀ a, node.elim = .App a → ((Rd.ofEngine names en).slotVal a).isSome ∧ (G.handles.val a).Refines o) :
    let G' := G.withSpines (Function.update G.handles.spine sp o)
    let en' := {en with s := {en.s with spines}}
    Inv W G' Δ names en' ∧ GhostExtends G G' (Rd.ofEngine names en) ∧
      EngineExtends G G' (Rd.ofEngine names en) (Rd.ofEngine names en') ∧
      spines.val[sp.val]? = some node ∧ G'.handles.spine sp = o := by
  dsimp only
  have hvec := vec_push hp
  have hsp : sp.val = en.s.spines.val.length := id_val hid
  have hbound := id_lt_stuck hid
  have hold : ∀ (i : Nat) x, en.s.spines.val[i]? = some x → spines.val[i]? = some x := by
    intro i x hx
    rw [hvec, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
    exact hx
  have hx := spines_store_extends (Rd.ofEngine names en) spines hold
  have horg : ∀ i, (en.s.spines.val[i.val]?).isSome →
      Function.update G.handles.spine sp o i = G.handles.spine i := by
    intro i hi
    obtain ⟨x, hi⟩ := Option.isSome_iff_exists.mp hi
    have hb := (List.getElem?_eq_some_iff.mp hi).1
    have hne : i ≠ sp := by intro he; rw [he, hsp] at hb; omega
    exact Function.update_of_ne hne ..
  have hempty : Function.update G.handles.spine sp o 0#u32 = .independent :=
    (horg 0#u32 hi.store.emptySpine).trans hi.handles.empty
  have hh : HandlesOK W (G.withSpines (Function.update G.handles.spine sp o)).handles
      (Rd.ofEngine names {en with s := {en.s with spines}}) := by
    refine ⟨?_, hi.handles.envs, ?_, hi.handles.root, hempty, hi.handles.localHeads, hi.handles.unused, hi.handles.substRoots⟩
    · intro v slot hv
      have hs := hi.handles.slots v slot hv
      cases he : slot.val <;> simp only [he, SlotOrigins] at hs ⊢
      all_goals try exact hs
      obtain ⟨h1, h2, h3⟩ := hs
      exact ⟨hx.isSome_spine h1, by simpa only [Ghost.withSpines, horg _ h1] using h2, h3⟩
    · intro i x hne hi'
      by_cases hb : i.val < en.s.spines.val.length
      · rw [hvec, List.getElem?_append_left hb] at hi'
        obtain ⟨h1, h2, h3⟩ := hi.handles.spines i x hne hi'
        refine ⟨hx.isSome_spine h1, ?_, fun a ha => ?_⟩
        · simpa only [Ghost.withSpines, horg _ h1,
            horg i (Option.isSome_iff_exists.mpr ⟨x, hi'⟩)] using h2
        · obtain ⟨hav, hao⟩ := h3 a ha
          exact ⟨hav, by simpa only [Ghost.withSpines, horg i (Option.isSome_iff_exists.mpr ⟨x, hi'⟩)] using hao⟩
      · have he : i = sp ∧ x = node := by
          rw [hvec, List.getElem?_append_right (by omega)] at hi'
          have hoff : i.val - en.s.spines.val.length = 0 := by
            by_contra h; simp [h] at hi'
          simp only [hoff, List.getElem?_cons_zero, Option.some.injEq] at hi'
          exact ⟨UScalar.eq_of_val_eq (by omega), hi'.symm⟩
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨Option.isSome_iff_exists.mpr ⟨parent, hold _ _ hparent⟩, ?_, fun a ha' => ?_⟩
        · simpa only [Ghost.withSpines, Function.update_self,
            horg x.prev (Option.isSome_iff_exists.mpr ⟨parent, hparent⟩)] using ho
        · change ((Rd.ofEngine names en).slotVal a).isSome ∧ (G.handles.val a).Refines _
          simpa only [Ghost.withSpines, Function.update_self] using ha a ha'
  refine ⟨hi.setSpines spines hold _ (hi.store.spines.push hparent hlen hproj hp)
    (by rw [hvec, List.length_append, List.length_singleton]; omega) hh,
    ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩,
    hx.issued, by simp [hvec, hsp], by simp [Ghost.withSpines]⟩
  intro i x hi
  exact horg i (Option.isSome_iff_exists.mpr ⟨x, hi⟩)

/-- Extending a neutral allocates coherent spine and value handles at their common input origin. -/
theorem neutral_allocate {W G Δ names self node parent sp spines v en ch es ce f head}
    (hi : Inv W G Δ names self)
    (hf : (Rd.ofEngine names self).slotVal f = some (.Neutral head node.prev))
    (hh : Reads (Rd.ofEngine names self) .head head ch)
    (hs : Reads (Rd.ofEngine names self) .spine node.prev es)
    (he : Reads (Rd.ofEngine names self) .elim node.elim ce)
    (hparent : self.s.spines.val[node.prev.val]? = some parent)
    (hlen : node.len.val = parent.len.val + 1)
    (hproj : node.projections.val = parent.projections.val + elimProjections node.elim)
    (hid : nbe.id (alloc.vec.Vec.len self.s.spines) = ok sp)
    (hsp : alloc.vec.Vec.push self.s.spines node = ok spines)
    (hp : nbe.Engine.push {self with s := {self.s with spines}} (.Neutral head sp) = ok (v, en))
    (o : LocalOrigin) (ho : o.Allows Δ) (hfo : (G.handles.val f).Refines o)
    (hao : ∀ a, node.elim = .App a → (G.handles.val a).Refines o) :
    EnginePost W names G Δ self (.Ok v, en)
      (fun _ G' R r => ReadsVal R r (.neutral ch (es ++ [ce])) ∧ G'.handles.val r = o) := by
  have hparts : SlotOrigins W G.handles (Rd.ofEngine names self) f (.Neutral head node.prev) := by
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hf
    exact hval ▸ hi.handles.slots f slot hslot
  obtain ⟨hi1, hg1, hx1, hnew, horg⟩ := hi.pushSpine hsp hid hparent hlen hproj o
    (hparts.2.1.trans hfo) (by
      intro a ha
      have he' := he
      rw [ha] at he'
      cases he' with
      | app hr => exact ⟨hr.isSome, hao a ha⟩)
  let G1 := G.withSpines (Function.update G.handles.spine sp o)
  have hgv : ∀ a, ((Rd.ofEngine names self).slotVal a).isSome →
      ((G1.withVal v o).handles.val a) = G.handles.val a := by
    intro a ha
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨slot, hslot, _⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hv, _, _, hengine⟩ := push_structure hp
    change v.val = self.s.vals.val.length at hv
    have hbound := (List.getElem?_eq_some_iff.mp hslot).1
    have hne : a ≠ v := by intro heq; subst a; change v.val < self.s.vals.val.length at hbound; omega
    simp only [Ghost.withVal, Function.update_of_ne hne, G1, Ghost.withSpines]
  have hxpush : StoreExtends (Rd.ofEngine names {self with s := {self.s with spines}})
      (Rd.ofEngine names en) := by
    obtain ⟨_, vals, hvals, rfl⟩ := push_structure hp
    apply StoreExtends.appendVals
    intro i slot hs
    rw [hvals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1]
    exact hs
  have hnewparts : SlotOrigins W (G1.withVal v o).handles (Rd.ofEngine names en) v (.Neutral head sp) := by
    have hreadsp : (en.s.spines.val[sp.val]?).isSome := by
      obtain ⟨_, _, _, heng⟩ := push_structure hp
      rw [heng]
      exact Option.isSome_iff_exists.mpr ⟨node, hnew⟩
    refine ⟨hreadsp, ?_, ?_⟩
    · change (Function.update G.handles.spine sp o sp).Refines (Function.update G1.handles.val v o v)
      simp only [Function.update_self]
      exact .refl _
    · cases hh with
      | rigid hty =>
        obtain ⟨hex, href⟩ := hparts.2.2
        refine ⟨?_, ?_⟩
        · exact hxpush.isSome_val hex
        · rw [hgv _ hex]
          change (G.handles.val _).Refines (Function.update G1.handles.val v o v)
          rw [Function.update_self]
          exact href.trans hfo
      | loc hinfo hty =>
        obtain ⟨info, hinfo', hex, href, back, origin⟩ := hparts.2.2
        refine ⟨info, ?_, ?_, ?_, ?_, ?_⟩
        · obtain ⟨_, _, _, heng⟩ := push_structure hp; rw [heng]; exact hinfo'
        · exact hxpush.isSome_val hex
        · rw [hgv _ hex]
          change (G.handles.val _).Refines (Function.update G1.handles.val v o v)
          rw [Function.update_self]
          exact href.trans hfo
        · exact hxpush.vals _ _ back
        · rw [hgv _ (by rw [back]; rfl)]
          change (G.handles.val _).Refines (Function.update G1.handles.val v o v)
          rw [Function.update_self]
          exact origin.trans hfo
      | const => trivial
  obtain ⟨hi2, hg2, hx2, hv⟩ := hi1.push hp o hnewparts
    (by intro n l c sp' heq; cases heq; exact hi.store.classes _ _ _ _ _ hf)
    trivial (by intro e heq; cases heq)
    (by
      intro lid sp' heq
      cases heq
      have hne := hi.handles.localHeads f lid node.prev hf
      have hnot : o ≠ .independent := by
        intro heq
        rw [heq] at hfo
        exact hne hfo.eq_independent
      obtain ⟨info, hinfo, hidx⟩ := hi.termScopes.localHeads f lid node.prev hf (hfo Δ ho)
      refine ⟨hnot, info, ?_, hidx⟩
      obtain ⟨_, _, _, heng⟩ := push_structure hp
      rw [heng]
      exact hinfo) trivial
  have hzero : sp ≠ 0#u32 := by
    have hidx := id_val hid
    have hpositive : 0 < self.s.spines.val.length := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hi.store.emptySpine
      exact (List.getElem?_eq_some_iff.mp hx).1
    intro heq; rw [heq] at hidx; change 0 = self.s.spines.val.length at hidx; omega
  refine ⟨G1.withVal v o, Δ, hg1.trans hg2 hx1, .refl _, hi2, hx1.trans (hx2.issued (EvaluatorIssuance.push (G := G1) (o := o) hp
    (fun c equal => (LocalOrigin.activeContext ho equal).trans hi1.frame.context))), ?_⟩
  intro r hr
  cases hr
  exact ⟨.neutral hv (hh.mono (hx1.toStoreExtends.trans hx2))
    (.snoc hzero (hx2.spines _ _ hnew) (hs.mono (hx1.toStoreExtends.trans hx2)) (he.mono (hx1.toStoreExtends.trans hx2))),
    by simp [Ghost.withVal]⟩

end Kernel.Proof.Nbe
