import Proof.Nbe.SubstLevelPrimitiveBE
import Proof.Nbe.NeedsBR
import Proof.Nbe.PrefixOrigin

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Kernel.Proof.Spec
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Appending a substitution and its empty root preserves existing store readings. -/
theorem StoreExtends.substStore (R : Rd) (envs substs ids)
    (he : ∀ (i : Nat) x, R.s.envs.val[i]? = some x → envs.val[i]? = some x)
    (hs : ∀ (i : Nat) x, R.s.substs.val[i]? = some x → substs.val[i]? = some x) :
    StoreExtends R ⟨R.names, {R.s with envs, substs, subst_ids := ids}, R.environment⟩ := by
  refine ⟨.refl _, .refl _, fun _ _ h => h, ?_, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, hs,
    fun _ _ h => h, .refl _⟩
  intro e node hn
  obtain ⟨raw, hr, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact Option.map_eq_some_iff.mpr ⟨raw, he _ _ hr, rfl⟩

/-- Substitution allocation preserves cache evidence when the new interning entries and pruning memos are justified. -/
theorem CacheOK.substStore {W G R} (h : CacheOK W G R) (envs substs ids)
    (hx : StoreExtends R ⟨R.names, {R.s with envs, substs, subst_ids := ids}, R.environment⟩)
    (hids : ∀ n l s, Model.FiniteMap.lookup ids.contents (n, l) = some s →
      ∃ sb d us,
        substs.val[s.val]? = some sb ∧ W.decl n = some d ∧ R.LvlsReads l us ∧
        EnvRep ⟨R.names, {R.s with envs, substs, subst_ids := ids}, R.environment⟩ sb.root
          (.mk (if d.params.length = us.length then substOf d.params us else id) []) ∧
        G.handles.env sb.root = .independent)
    (hpr : ∀ (e : U32) node, envs.val[e.val]? = some node → node.pruned ≠ nbe.ROOT →
      ∃ σ σ', EnvRep ⟨R.names, {R.s with envs, substs, subst_ids := ids}, R.environment⟩ e σ ∧
        EnvRep ⟨R.names, {R.s with envs, substs, subst_ids := ids}, R.environment⟩ node.pruned σ' ∧
        σ'.subst = σ.subst ∧ (∀ i, σ'.cell i = if node.pruned_mask.val.testBit i then σ.cell i else none) ∧
        UsableBy (G.handles.env e) (G.handles.env node.pruned)) :
    CacheOK W G ⟨R.names, {R.s with envs, substs, subst_ids := ids}, R.environment⟩ := by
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
  pruned := hpr
  substIds := hids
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

/-- New empty substitution roots carry no captured value-origin obligations. -/
theorem HandlesOK.substStore {W H H'} {R R' : Rd} (h : HandlesOK W H R) (hx : StoreExtends R R')
    (hvals : R'.s.vals = R.s.vals) (hspines : R'.s.spines = R.s.spines)
    (hframes : R'.s.frames = R.s.frames) (hfv : R'.s.frame_values = R.s.frame_values)
    (hlocals : R'.s.locals = R.s.locals)
    (hv : H'.val = H.val) (hsp : H'.spine = H.spine)
    (he : ∀ e, (R.envAt e).isSome → H'.env e = H.env e)
    (hold : ∀ (e : nbe.EnvId) node, R'.s.envs.val[e.val]? = some node → (R.envAt e).isSome →
      R.s.envs.val[e.val]? = some node)
    (hnew : ∀ (e : nbe.EnvId) node, R'.s.envs.val[e.val]? = some node → R.envAt e = none →
      node.frame = nbe.NONE ∧ node.len = 0#u32)
    (hroot : (R.envAt nbe.ROOT).isSome)
    (hroots : ∀ (i : U32) sb, R'.s.substs.val[i.val]? = some sb →
      ∃ node, R'.envAt sb.root = some node ∧ node.subst = i ∧ node.frame = nbe.NONE ∧
        node.len = 0#u32 ∧ H'.env sb.root = .independent) : HandlesOK W H' R' where
  slots v slot hs := by
    rw [hvals] at hs
    have := h.slots v slot hs
    unfold SlotOrigins at this ⊢
    split at this
    · obtain ⟨h1, h2, h3⟩ := this
      refine ⟨by rw [hspines]; exact h1, by rw [hsp, hv]; exact h2, ?_⟩
      unfold HeadOrigins at h3 ⊢
      split at h3
      · exact ⟨hx.isSome_val h3.1, by rw [hv]; exact h3.2⟩
      · obtain ⟨info, hi, h1, h2, back, origin⟩ := h3
        exact ⟨info, by rw [hlocals]; exact hi, hx.isSome_val h1, by rw [hv]; exact h2,
          hx.vals _ _ back, by rw [hv]; exact origin⟩
      · trivial
    · obtain ⟨h1, h2, h3⟩ := this
      exact ⟨hx.isSome_env h1, by rw [he _ h1, hv]; exact h2, by rw [hv]; exact h3⟩
    · obtain ⟨h1, h2, h3⟩ := this
      exact ⟨hx.isSome_env h1, by rw [he _ h1, hv]; exact h2, by rw [hv]; exact h3⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := this
      exact ⟨hx.isSome_val h1, by rw [hv]; exact h2, hx.isSome_env h3, by rw [he _ h3, hv]; exact h4,
        by rw [hv]; exact h5⟩
    all_goals trivial
  envs e node hn := by
    by_cases hex : (R.envAt e).isSome
    · have hn0 := hold e node hn hex
      obtain ⟨h1, h2⟩ := h.envs e node hn0
      refine ⟨fun hf hl => ?_, fun hf fr hfr i v hb hfvv => ?_⟩
      · obtain ⟨a1, a2, a3, a4⟩ := h1 hf hl
        exact ⟨hx.isSome_env a1, hx.isSome_val a2, by rw [he _ a1, he _ hex]; exact a3,
          by rw [hv, he _ hex]; exact a4⟩
      · rw [hframes] at hfr
        have hfvv' : frameValue R.s fr i = some v := by
          simpa [frameValue, hfv] using hfvv
        obtain ⟨a1, a2⟩ := h2 hf fr hfr i v hb hfvv'
        exact ⟨hx.isSome_val a1, by rw [hv, he _ hex]; exact a2⟩
    · have hnone : R.envAt e = none := by simpa using hex
      obtain ⟨hf, hl⟩ := hnew e node hn hnone
      exact ⟨fun _ hlen => (hlen hl).elim, fun hf' => (hf' hf).elim⟩
  spines sp node hne hs := by
    rw [hspines] at hs
    obtain ⟨h1, h2, h3⟩ := h.spines sp node hne hs
    exact ⟨by rw [hspines]; exact h1, by rw [hsp]; exact h2,
      fun a ha => ⟨hx.isSome_val (h3 a ha).1, by rw [hv, hsp]; exact (h3 a ha).2⟩⟩
  root := by rw [he _ hroot]; exact h.root
  empty := by rw [hsp]; exact h.empty
  localHeads := h.localHeads.congr (by intro v; simp [Rd.slotVal, hvals]) hv
  unused := ⟨hx.vals _ _ h.unused.1, by rw [hv]; exact h.unused.2⟩
  substRoots := hroots

/-- Appending an empty substitution root preserves the engine invariant and assigns its independent origin. -/
theorem Inv.appendSubst {W G Δ names self} (h : Inv W G Δ names self)
    (root sid : U32) (node : nbe.EnvNode) (sb : nbe.Subst) (envs substs ids)
    (hr : root.val = self.s.envs.val.length)
    (hs : sid.val = self.s.substs.val.length)
    (hb : root.val < U32.max - 1)
    (he : envs.val = self.s.envs.val ++ [node])
    (ht : substs.val = self.s.substs.val ++ [sb])
    (hn : node.subst = sid ∧ node.frame = nbe.NONE ∧ node.len = 0#u32 ∧ node.pruned = nbe.ROOT)
    (hsb : sb.root = root)
    (hids : ∀ n l s, Model.FiniteMap.lookup ids.contents (n, l) = some s →
      ∃ sb d us, substs.val[s.val]? = some sb ∧ W.decl n = some d ∧
        (Rd.ofEngine names self).LvlsReads l us ∧
        EnvRep ⟨names, {self.s with envs, substs, subst_ids := ids}, self.env⟩ sb.root
          (.mk (if d.params.length = us.length then substOf d.params us else id) []) ∧
        (G.withEnv root .independent).handles.env sb.root = .independent) :
    let G' := G.withEnv root .independent
    let en := {self with s := {self.s with envs, substs, subst_ids := ids}}
    Inv W G' Δ names en ∧ GhostExtends G G' (Rd.ofEngine names self) ∧
      StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names en) ∧
      G'.handles.env root = .independent := by
  dsimp only
  let G' := G.withEnv root .independent
  let R := Rd.ofEngine names self
  let R' : Rd := ⟨names, {self.s with envs, substs, subst_ids := ids}, self.env⟩
  have hold : ∀ (i : Nat) x, self.s.envs.val[i]? = some x → envs.val[i]? = some x := by
    intro i x hi
    rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  have htold : ∀ (i : Nat) x, self.s.substs.val[i]? = some x → substs.val[i]? = some x := by
    intro i x hi
    rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  have hx : StoreExtends R R' := .substStore R envs substs ids hold htold
  have hsplit : ∀ (i : Nat) x, envs.val[i]? = some x →
      self.s.envs.val[i]? = some x ∨ (i = root.val ∧ x = node) := by
    intro i x hi
    by_cases hi' : i < self.s.envs.val.length
    · left; rwa [he, List.getElem?_append_left hi'] at hi
    · right
      have := (List.getElem?_eq_some_iff.mp hi).1
      rw [he, List.length_append, List.length_singleton] at this
      have eq : i = self.s.envs.val.length := by omega
      subst i
      exact ⟨hr.symm, by simpa [he] using hi.symm⟩
  have hGe : ∀ e, (R.envAt e).isSome → G'.handles.env e = G.handles.env e := by
    intro e hi
    have hb' : e.val < self.s.envs.val.length := by
      obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hi
      obtain ⟨node, hnode, _⟩ := Option.map_eq_some_iff.mp hraw
      exact (List.getElem?_eq_some_iff.mp hnode).1
    have hne : e ≠ root := by intro eq; subst e; omega
    simp [G', Ghost.withEnv, Function.update_of_ne hne]
  have hghost : GhostExtends G G' R :=
    ⟨fun _ _ hh => hh, fun _ _ _ hh => hh, fun _ _ _ => rfl,
      fun e _ hi => hGe e (by rw [hi]; rfl), fun _ _ _ => rfl⟩
  have hcache0 := h.cache.ghost (G' := G') rfl rfl (fun _ _ => rfl) hGe
  have hpr : ∀ (e : U32) nd, envs.val[e.val]? = some nd → nd.pruned ≠ nbe.ROOT →
      ∃ σ σ', EnvRep R' e σ ∧ EnvRep R' nd.pruned σ' ∧ σ'.subst = σ.subst ∧
        (∀ i, σ'.cell i = if nd.pruned_mask.val.testBit i then σ.cell i else none) ∧
        UsableBy (G'.handles.env e) (G'.handles.env nd.pruned) := by
    intro e nd hi hne
    rcases hsplit _ _ hi with hi | ⟨_, rfl⟩
    · obtain ⟨σ, σ', hσ, hσ', hs, hc, hu⟩ := hcache0.pruned e nd hi hne
      exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hs, hc, hu⟩
    · exact (hne hn.2.2.2).elim
  have hcache : CacheOK W G' R' := hcache0.substStore envs substs ids hx hids hpr
  have hroot := h.store.rootEnv.isSome
  have hhandles : HandlesOK W G'.handles R' := by
    apply h.handles.substStore (H' := G'.handles) hx rfl rfl rfl rfl rfl rfl rfl hGe _ _ hroot
    · intro i sb' hi
      change substs.val[i.val]? = some sb' at hi
      by_cases hil : i.val < self.s.substs.val.length
      · rw [ht, List.getElem?_append_left hil] at hi
        obtain ⟨nd, hnd, hsid, hframe, hlen, ho⟩ := h.handles.substRoots i sb' hi
        exact ⟨nd, hx.envs _ _ hnd, hsid, hframe, hlen,
          (hGe _ (by rw [hnd]; rfl)).trans ho⟩
      · have hib := (List.getElem?_eq_some_iff.mp hi).1
        rw [ht, List.length_append, List.length_singleton] at hib
        have eq : i.val = self.s.substs.val.length := by omega
        have hiid : i = sid := UScalar.eq_of_val_eq (eq.trans hs.symm)
        have hsb' : sb' = sb := by simpa [ht, eq] using hi.symm
        subst i; subst sb'
        refine ⟨⟨node.parent, node.value, node.len, node.subst, node.frame⟩, ?_, hn.1, hn.2.1, hn.2.2.1, ?_⟩
        · simp [R', Rd.envAt, hsb, he, hr]
        · simp [G', Ghost.withEnv, hsb]
    · intro e nd hi hsome
      rcases hsplit _ _ hi with hi | ⟨eq, _⟩
      · exact hi
      · have hb' : e.val < self.s.envs.val.length := by
          obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨node, hnode, _⟩ := Option.map_eq_some_iff.mp hraw
          exact (List.getElem?_eq_some_iff.mp hnode).1
        omega
    · intro e nd hi hnone
      rcases hsplit _ _ hi with hi | ⟨_, rfl⟩
      · have : (R.envAt e).isSome := by simp [R, Rd.envAt, hi]
        rw [hnone] at this
        contradiction
      · exact ⟨hn.2.1, hn.2.2.1⟩
  refine ⟨⟨?_, h.current, h.scope, ?_, ?_, hcache, hhandles,
    ⟨h.termScopes.declarations, h.termScopes.closures, h.termScopes.localHeads⟩, h.prefixes.transfer hx rfl rfl, h.termStore,
    h.termRoots.congr rfl rfl rfl rfl, {h.clearable with}, h.memoPrefixes.of_eq hx rfl rfl rfl rfl,
    h.localFresh⟩, hghost, hx, by simp [G', Ghost.withEnv]⟩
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
  · refine ⟨?_, h.store.classes, h.store.emptySpine, h.store.rootEnv.mono hx,
      h.store.emptyLevels, h.store.spines, h.store.universes, h.store.strings,
      ⟨h.store.bounds.vals, ?_, h.store.bounds.spines, h.store.bounds.lists⟩, (by
        intro e nd hi hf
        rcases hsplit _ _ hi with old | ⟨_, rfl⟩
        · exact h.store.frameStorage e nd old hf
        · exact (hf hn.2.1).elim)⟩
    · intro k e hk
      obtain ⟨p, v, nd, pn, hkey, he, hp, hparent, hv, hf, hl, hs⟩ := h.store.extended k e hk
      exact ⟨p, v, nd, pn, hkey, hx.envs _ _ he, hx.envs _ _ hp, hparent, hv, hf, hl, hs⟩
    · simp only [he, List.length_append, List.length_singleton]
      omega


end Kernel.Proof.Nbe
