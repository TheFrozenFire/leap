import Proof.Nbe.AllocationBE
import Proof.Nbe.FrameStorageBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Assigning an origin to an absent environment changes no existing invariant evidence. -/
theorem Inv.reoriginEnv {W G Δ names self} (h : Inv W G Δ names self)
    (key : nbe.EnvId) (o : LocalOrigin)
    (absent : (Rd.ofEngine names self).envAt key = none) :
    Inv W (G.withEnv key o) Δ names self := by
  have same : ∀ e, ((Rd.ofEngine names self).envAt e).isSome →
      (G.withEnv key o).handles.env e = G.handles.env e := by
    intro e he
    have ne : e ≠ key := by intro eq; subst e; rw [absent] at he; cases he
    simp [Ghost.withEnv, Function.update_of_ne ne]
  have handles : HandlesOK W (G.withEnv key o).handles (Rd.ofEngine names self) := by
    refine ⟨?_, ?_, h.handles.spines, ?_, h.handles.empty, h.handles.localHeads,
      h.handles.unused, ?_⟩
    · intro v slot hs
      have parts := h.handles.slots v slot hs
      cases hv : slot.val <;> rw [hv] at parts
      case Lam d env b => exact ⟨parts.1, by rw [same env parts.1]; exact parts.2.1, parts.2.2⟩
      case Pi d env b => exact ⟨parts.1, by rw [same env parts.1]; exact parts.2.1, parts.2.2⟩
      case LamType d env b => exact ⟨parts.1, parts.2.1, parts.2.2.1,
        by rw [same env parts.2.2.1]; exact parts.2.2.2.1, parts.2.2.2.2⟩
      all_goals exact parts
    · intro e node hn
      have occupied : ((Rd.ofEngine names self).envAt e).isSome := by simp [Rd.envAt, hn]
      obtain ⟨chain, frame⟩ := h.handles.envs e node hn
      refine ⟨fun hf hl => ?_, fun hf fr hfr i v hb hv => ?_⟩
      · obtain ⟨hp, hv, hop, hov⟩ := chain hf hl
        exact ⟨hp, hv, by rw [same _ hp, same _ occupied]; exact hop,
          by rw [same _ occupied]; exact hov⟩
      · obtain ⟨hv, ho⟩ := frame hf fr hfr i v hb hv
        exact ⟨hv, by rw [same _ occupied]; exact ho⟩
    · have root : ((Rd.ofEngine names self).envAt nbe.ROOT).isSome := by
        cases h.store.rootEnv
        all_goals exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩
      rw [same _ root]
      exact h.handles.root
    · intro i sb hs
      obtain ⟨node, hn, hi, hf, hl, ho⟩ := h.handles.substRoots i sb hs
      exact ⟨node, hn, hi, hf, hl, (same _ (by rw [hn]; rfl)).trans ho⟩
  exact ⟨h.frame, h.current, h.scope, h.world, h.store,
    h.cache.ghost rfl rfl (fun _ _ => rfl) same, handles,
    ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩,
    h.prefixes, h.termStore, h.termRoots, h.clearable, h.memoPrefixes, h.localFresh⟩

/-- Capture storage updates retain all other store fields. -/
def Rd.captureStore (R : Rd) (envs : alloc.vec.Vec nbe.EnvNode)
    (frames : alloc.vec.Vec nbe.Frame) (values : alloc.vec.Vec nbe.V)
    (ids : table.Table nbe.EnvId) : Rd :=
  ⟨R.names, {R.s with envs, frames, frame_values := values, frame_ids := ids}, R.environment⟩

/-- Append-only capture storage preserves cache evidence when frame interning and pruning entries retain their certificates. -/
theorem CacheOK.captureStore {W G R} (h : CacheOK W G R)
    (envs : alloc.vec.Vec nbe.EnvNode) (frames : alloc.vec.Vec nbe.Frame)
    (values : alloc.vec.Vec nbe.V) (ids : table.Table nbe.EnvId)
    (hx : StoreExtends R (R.captureStore envs frames values ids))
    (hframes : ∀ hh f, TableHas ids hh f →
      ∃ node fr σ, (R.captureStore envs frames values ids).envAt f = some node ∧ node.frame ≠ nbe.NONE ∧
        frames.val[node.frame.val]? = some fr ∧ EnvRep (R.captureStore envs frames values ids) f σ ∧
        (∀ i v, i < node.len.val → fr.mask.val.testBit i → frameValue (R.captureStore envs frames values ids).s fr i = some v →
          ((R.captureStore envs frames values ids).slotVal v).isSome) ∧
        ∀ Δ, (∀ i v, i < node.len.val → fr.mask.val.testBit i → frameValue (R.captureStore envs frames values ids).s fr i = some v →
          (G.handles.val v).Allows Δ) → (G.handles.env f).Allows Δ)
    (hpruned : ∀ e node, envs.val[e.val]? = some node → node.pruned ≠ nbe.ROOT →
      ∃ σ τ, EnvRep (R.captureStore envs frames values ids) e σ ∧
        EnvRep (R.captureStore envs frames values ids) node.pruned τ ∧ τ.subst = σ.subst ∧
        (∀ i, τ.cell i = if node.pruned_mask.val.testBit i then σ.cell i else none) ∧
        (G.handles.env node.pruned).Refines (G.handles.env e)) :
    CacheOK W G (R.captureStore envs frames values ids) := by
  let R' := R.captureStore envs frames values ids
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
  frameIds := hframes
  pruned := hpruned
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


/-- Raw environment-origin clauses depend only on the immutable environment core. -/
theorem HandlesOK.envAt {W H R e node} (h : HandlesOK W H R)
    (raw : R.envAt e = some node) :
    (node.frame = nbe.NONE → node.len ≠ 0#u32 → (R.envAt node.parent).isSome ∧
      (R.slotVal node.value).isSome ∧ (H.env node.parent).Refines (H.env e) ∧
      (H.val node.value).Refines (H.env e)) ∧
    (node.frame ≠ nbe.NONE → ∀ fr, R.s.frames.val[node.frame.val]? = some fr →
      ∀ i v, fr.mask.val.testBit i → frameValue R.s fr i = some v →
        (R.slotVal v).isSome ∧ (H.val v).Refines (H.env e)) := by
  obtain ⟨nd, hn, eq⟩ := Option.map_eq_some_iff.mp raw
  cases eq
  exact h.envs e nd hn

/-- Complete frame storage prevents store growth from creating a different selected capture. -/
theorem FrameStorage.capture_back {R R' e node fr i v}
    (complete : FrameStorage R) (growth : StoreExtends R R')
    (raw : R.envAt e = some node) (framed : node.frame ≠ nbe.NONE)
    (frame : R'.s.frames.val[node.frame.val]? = some fr)
    (bit : fr.mask.val.testBit i = true) (value : frameValue R'.s fr i = some v) :
    ∃ oldFrame, R.s.frames.val[node.frame.val]? = some oldFrame ∧ oldFrame = fr ∧
      frameValue R.s fr i = some v := by
  obtain ⟨nd, hn, eq⟩ := Option.map_eq_some_iff.mp raw
  cases eq
  obtain ⟨fr0, hf0, occupied⟩ := complete e nd hn framed
  cases frame.symm.trans (growth.frames _ _ hf0)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (occupied i bit)
  cases value.symm.trans (growth.frameValue hw)
  exact ⟨_, hf0, rfl, hw⟩

/-- Existing environments retain their origin clauses under complete append-only capture storage. -/
theorem HandlesOK.envAt_grow {W H R R' e node} (h : HandlesOK W H R)
    (complete : FrameStorage R) (growth : StoreExtends R R') (raw : R.envAt e = some node) :
    (node.frame = nbe.NONE → node.len ≠ 0#u32 → (R'.envAt node.parent).isSome ∧
      (R'.slotVal node.value).isSome ∧ (H.env node.parent).Refines (H.env e) ∧
      (H.val node.value).Refines (H.env e)) ∧
    (node.frame ≠ nbe.NONE → ∀ fr, R'.s.frames.val[node.frame.val]? = some fr →
      ∀ i v, fr.mask.val.testBit i → frameValue R'.s fr i = some v →
        (R'.slotVal v).isSome ∧ (H.val v).Refines (H.env e)) := by
  obtain ⟨chain, framed⟩ := h.envAt raw
  refine ⟨fun hf hl => ?_, fun hf fr hfr i v hb hv => ?_⟩
  · obtain ⟨hp, hv, hop, hov⟩ := chain hf hl
    exact ⟨growth.isSome_env hp, growth.isSome_val hv, hop, hov⟩
  · obtain ⟨fr0, hfr0, rfl, hv0⟩ := complete.capture_back growth raw hf hfr hb hv
    obtain ⟨present, origin⟩ := framed hf fr0 hfr0 i v hb hv0
    exact ⟨growth.isSome_val present, origin⟩

/-- Capture storage updates preserve handle origins once the target environments satisfy their origin clauses. -/
theorem HandlesOK.captureStore {W H R} (h : HandlesOK W H R)
    (envs : alloc.vec.Vec nbe.EnvNode) (frames : alloc.vec.Vec nbe.Frame)
    (values : alloc.vec.Vec nbe.V) (ids : table.Table nbe.EnvId)
    (hx : StoreExtends R (R.captureStore envs frames values ids))
    (henvs : ∀ e node, envs.val[e.val]? = some node →
      (node.frame = nbe.NONE → node.len ≠ 0#u32 →
        ((R.captureStore envs frames values ids).envAt node.parent).isSome ∧
        ((R.captureStore envs frames values ids).slotVal node.value).isSome ∧
        (H.env node.parent).Refines (H.env e) ∧ (H.val node.value).Refines (H.env e)) ∧
      (node.frame ≠ nbe.NONE → ∀ fr, frames.val[node.frame.val]? = some fr →
        ∀ i v, fr.mask.val.testBit i → frameValue (R.captureStore envs frames values ids).s fr i = some v →
          ((R.captureStore envs frames values ids).slotVal v).isSome ∧ (H.val v).Refines (H.env e))) :
    HandlesOK W H (R.captureStore envs frames values ids) := by
  refine ⟨?_, henvs, h.spines, h.root, h.empty, h.localHeads, h.unused, ?_⟩
  · intro v slot hs
    have parts := h.slots v slot hs
    cases hv : slot.val <;> rw [hv] at parts
    case Lam d env b => exact ⟨hx.isSome_env parts.1, parts.2⟩
    case Pi d env b => exact ⟨hx.isSome_env parts.1, parts.2⟩
    case LamType d env b => exact ⟨parts.1, parts.2.1, hx.isSome_env parts.2.2.1, parts.2.2.2⟩
    all_goals exact parts
  · intro i sb hs
    obtain ⟨node, hn, hi, hf, hl, ho⟩ := h.substRoots i sb hs
    exact ⟨node, hx.envs _ _ hn, hi, hf, hl, ho⟩

/-- Capture storage updates preserve the evaluator invariant once their new environment and frame certificates are established. -/
theorem Inv.captureStore {W G Δ names self} (h : Inv W G Δ names self)
    (envs : alloc.vec.Vec nbe.EnvNode) (frames : alloc.vec.Vec nbe.Frame)
    (values : alloc.vec.Vec nbe.V) (ids : table.Table nbe.EnvId)
    (hx : StoreExtends (Rd.ofEngine names self) ((Rd.ofEngine names self).captureStore envs frames values ids))
    (cache : CacheOK W G ((Rd.ofEngine names self).captureStore envs frames values ids))
    (handles : HandlesOK W G.handles ((Rd.ofEngine names self).captureStore envs frames values ids))
    (storage : FrameStorage ((Rd.ofEngine names self).captureStore envs frames values ids))
    (extended : ExtendedOK ((Rd.ofEngine names self).captureStore envs frames values ids))
    (bound : envs.val.length ≤ U32.max - 1) (ready : TableClearable ids) :
    Inv W G Δ names {self with s := {self.s with envs, frames, frame_values := values, frame_ids := ids}} := by
  refine ⟨?_, h.current, h.scope, ?_,
    ⟨extended, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx, h.store.emptyLevels,
      h.store.spines, h.store.universes, h.store.strings,
      ⟨h.store.bounds.vals, bound, h.store.bounds.spines, h.store.bounds.lists⟩, storage⟩,
    cache, handles, ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩,
    h.prefixes.transfer hx rfl rfl, h.termStore, h.termRoots.congr rfl rfl rfl rfl,
    {h.clearable with frameIds := ready}, h.memoPrefixes.of_eq hx rfl rfl rfl rfl, h.localFresh⟩
  · refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree,
      ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he⟩
    · intro i ty value v hv
      obtain ⟨l, hl, hr⟩ := h.frame.created i ty value v hv
      exact ⟨l, hl, hr.mono hx⟩
  · refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer,
      h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete,
      h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
    intro view e node hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e node rfl hn

end Kernel.Proof.Nbe
