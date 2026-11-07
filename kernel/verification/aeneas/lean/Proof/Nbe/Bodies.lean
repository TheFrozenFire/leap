import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## Scoping of captured cells -/

theorem CEnv.BelowCells.get {k : Nat} : ∀ {cs : List (Option CVal)} {i : Nat} {a : CVal},
    CEnv.BelowCells k cs → cs[i]? = some (some a) → a.Below k
  | [], _, _, _, h => by simp at h
  | none :: _, 0, _, _, h => by simp at h
  | none :: cs, i + 1, _, h, h' => CEnv.BelowCells.get (cs := cs) h (by simpa using h')
  | some _ :: _, 0, _, ⟨hb, _⟩, h => by simp at h; subst h; exact hb
  | some _ :: cs, i + 1, _, ⟨_, hs⟩, h' => CEnv.BelowCells.get (cs := cs) hs (by simpa using h')

/-- A captured cell is scoped like its environment. -/
theorem CEnv.Below.cell {k : Nat} {σ : CEnv} {i : Nat} {a : CVal} (h : σ.Below k)
    (hc : σ.cell i = some a) : a.Below k := by
  obtain ⟨s, cs⟩ := σ
  exact CEnv.BelowCells.get h (Option.join_eq_some_iff.mp hc)

theorem CEnv.Below.push {k : Nat} {σ : CEnv} {a : CVal} (h : σ.Below k) (ha : a.Below k) :
    (σ.push a).Below k := by
  obtain ⟨s, cs⟩ := σ
  exact ⟨ha, h⟩

/-! ## The invariant across environment growth and memo writes -/

theorem CacheOK.envs {W scopes origins} {R : Rd} {envs : alloc.vec.Vec nbe.EnvNode}
    {ext : table.Table nbe.EnvId} (h : CacheOK W scopes origins R)
    (hx : StoreExtends R ⟨R.names, { R.s with envs := envs, extended := ext }⟩) :
    CacheOK W scopes origins ⟨R.names, { R.s with envs := envs, extended := ext }⟩ where
  types v t ht := by
    obtain ⟨a, τ, ha, hτ, hs, hd⟩ := h.types v t ht
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, hs, hd⟩
  infer k t stamp ht := by
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he.mono hx, hτ.mono hx, hs, hev⟩
  eval k v ht := by
    obtain ⟨env, e, σ, a, hk, he, ha, hs, hev⟩ := h.eval k v ht
    exact ⟨env, e, σ, a, hk, he.mono hx, ha.mono hx, hs, hev⟩
  domains v slot hs hd := by
    obtain ⟨a, D, ha, hD, hsc, hev⟩ := h.domains v slot hs hd
    exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hev⟩
  whnf v slot r hs hm := by
    obtain ⟨a, b, ha, hb, hsc, hev⟩ := h.whnf v slot r hs hm
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hev⟩
  red v slot r hs hm hst := by
    obtain ⟨a, b, ha, hb, hsc, hev⟩ := h.red v slot r hs hm hst
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hev⟩
  equal i hi k hk := by
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal i hi k hk
    exact ⟨x, y, a, b, hkey, ha.mono hx, hb.mono hx, hev⟩
  checked k t hk := by
    obtain ⟨v, sc, a, τ, hkey, ha, hτ, hs, hev⟩ := h.checked k t hk
    exact ⟨v, sc, a, τ, hkey, ha.mono hx, hτ.mono hx, hs, hev⟩
  props v b hp := by
    obtain ⟨a, ha, hev⟩ := h.props v b hp
    exact ⟨a, ha.mono hx, hev⟩
  constTypes n l t ht := by
    obtain ⟨us, τ, hus, hτ, hs, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hx.lvls hus, hτ.mono hx, hs, hev⟩
  unfolded n l t ht := by
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hs, hl, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hx.lvls hus, ha.mono hx, hb, hd, hk, hs, hl, hev⟩
  rules rhs l t ht := by
    obtain ⟨n, d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hev⟩ :=
      h.rules rhs l t ht
    exact ⟨n, d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hx.lvls hus, hl, ha.mono hx,
      hb, hev⟩
  native := h.native
  signatures := h.signatures

/-- Growing the environment storage and the extension table keeps the invariant. -/
theorem Inv.envs {W G Δ names} {en : nbe.Engine} {envs : alloc.vec.Vec nbe.EnvNode}
    {ext : table.Table nbe.EnvId} (h : Inv W G Δ names en)
    (hx : StoreExtends (Rd.ofEngine names en)
      (Rd.ofEngine names { en with s := { en.s with envs := envs, extended := ext } }))
    (hok : ExtendedOK (Rd.ofEngine names { en with s := { en.s with envs := envs, extended := ext } })) :
    Inv W G Δ names { en with s := { en.s with envs := envs, extended := ext } } where
  frame := by
    refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, ?_⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he⟩
    · intro i ty value v hv
      obtain ⟨l, hl, hr⟩ := h.frame.created i ty value v hv
      exact ⟨l, hl, hr.mono hx⟩
  world := by
    refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer, h.world.known,
      h.world.natOp, h.world.authorized⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn
  store := ⟨hok, h.store.classes⟩
  cache := h.cache.envs hx

theorem slotVal_setDom (R : Rd) (i : Std.Usize) (slot : nbe.Slot)
    (hs : R.s.vals.val[i.val]? = some slot) (dom : Std.U32) (w : nbe.V) :
    Rd.slotVal ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }⟩ w =
      R.slotVal w := by
  simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq]
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb, hs]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hw)]

/-- The slots of a store whose slot `i` got a domain memo. -/
theorem slot_setDom {R : Rd} {i : Std.Usize} {slot : nbe.Slot}
    (hs : R.s.vals.val[i.val]? = some slot) {dom : Std.U32} {w : nbe.V} {s' : nbe.Slot}
    (h : (R.s.vals.set i { slot with dom := dom }).val[w.val]? = some s') :
    (w.val = i.val ∧ s' = { slot with dom := dom }) ∨ (w.val ≠ i.val ∧ R.s.vals.val[w.val]? = some s') := by
  simp only [alloc.vec.Vec.set_val_eq] at h
  by_cases hw : w.val = i.val
  · have hb : i.val < R.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
    rw [hw, List.getElem?_set_self hb] at h
    exact Or.inl ⟨hw, (Option.some.inj h).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm hw)] at h
    exact Or.inr ⟨hw, h⟩

theorem CacheOK.setDom {W scopes origins} {R : Rd} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : R.s.vals.val[i.val]? = some slot) {dom : Std.U32} {a D} {o : LocalOrigin}
    (h : CacheOK W scopes origins R) (ha : ReadsVal R v a) (hd : ReadsVal R dom D)
    (hsc : ScopedBy a.Below D) (hev : DomainEvidence W o a D) :
    CacheOK W scopes { origins with domains := Function.update origins.domains v o }
      ⟨R.names, { R.s with vals := R.s.vals.set i { slot with dom := dom } }⟩ := by
  have hx := StoreExtends.memo R i slot hs dom
  have back : ∀ (w : nbe.V) s', (R.s.vals.set i { slot with dom := dom }).val[w.val]? = some s' →
      (w = v ∧ s' = { slot with dom := dom }) ∨ (w ≠ v ∧ R.s.vals.val[w.val]? = some s') := by
    intro w s' hw
    rcases slot_setDom hs hw with ⟨hwi, rfl⟩ | ⟨hwi, hw⟩
    · exact Or.inl ⟨UScalar.eq_of_val_eq (by omega), rfl⟩
    · exact Or.inr ⟨fun he => hwi (by rw [he, hi]), hw⟩
  have hsv : R.s.vals.val[v.val]? = some slot := hi ▸ hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.native, h.signatures⟩
  · intro v' t ht
    obtain ⟨a, τ, ha, hτ, hs, hd⟩ := h.types v' t ht
    exact ⟨a, τ, ha.mono hx, hτ.mono hx, hs, hd⟩
  · intro k t stamp ht
    obtain ⟨env, e, σ, τ, hk, he, hτ, hs, hev⟩ := h.infer k t stamp ht
    exact ⟨env, e, σ, τ, hk, he.mono hx, hτ.mono hx, hs, hev⟩
  · intro k v' ht
    obtain ⟨env, e, σ, a, hk, he, ha, hs, hev⟩ := h.eval k v' ht
    exact ⟨env, e, σ, a, hk, he.mono hx, ha.mono hx, hs, hev⟩
  · intro w s' hw hne
    rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨hwv, hw⟩
    · exact ⟨a, D, ha.mono hx, hd.mono hx, hsc, by simpa [Function.update] using hev⟩
    · obtain ⟨a', D', ha', hD', hsc', hev'⟩ := h.domains w s' hw hne
      exact ⟨a', D', ha'.mono hx, hD'.mono hx, hsc', by simpa [Function.update, hwv] using hev'⟩
  · intro w s' r hw hm
    rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a', b, ha', hb, hsc', hev'⟩ := h.whnf w slot r hsv hm
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hev'⟩
    · obtain ⟨a', b, ha', hb, hsc', hev'⟩ := h.whnf w s' r hw hm
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hev'⟩
  · intro w s' r hw hm hst
    rcases back w s' hw with ⟨rfl, rfl⟩ | ⟨_, hw⟩
    · obtain ⟨a', b, ha', hb, hsc', hev'⟩ := h.red w slot r hsv hm hst
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hev'⟩
    · obtain ⟨a', b, ha', hb, hsc', hev'⟩ := h.red w s' r hw hm hst
      exact ⟨a', b, ha'.mono hx, hb.mono hx, hsc', hev'⟩
  · intro j hj k hk
    obtain ⟨x, y, a, b, hkey, ha, hb, hev⟩ := h.equal j hj k hk
    exact ⟨x, y, a, b, hkey, ha.mono hx, hb.mono hx, hev⟩
  · intro k t hk
    obtain ⟨v', sc, a, τ, hkey, ha, hτ, hs, hev⟩ := h.checked k t hk
    exact ⟨v', sc, a, τ, hkey, ha.mono hx, hτ.mono hx, hs, hev⟩
  · intro v' b hp
    obtain ⟨a, ha, hev⟩ := h.props v' b hp
    exact ⟨a, ha.mono hx, hev⟩
  · intro n l t ht
    obtain ⟨us, τ, hus, hτ, hs, hev⟩ := h.constTypes n l t ht
    exact ⟨us, τ, hx.lvls hus, hτ.mono hx, hs, hev⟩
  · intro n l t ht
    obtain ⟨us, d, value, hints, a, hus, ha, hb, hd, hk, hs, hl, hev⟩ := h.unfolded n l t ht
    exact ⟨us, d, value, hints, a, hx.lvls hus, ha.mono hx, hb, hd, hk, hs, hl, hev⟩
  · intro rhs l t ht
    obtain ⟨n, d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hus, hl, ha, hb, hev⟩ :=
      h.rules rhs l t ht
    exact ⟨n, d, np, ni, nm, nmin, rs, k, induct, us, a, hd, hk, hr, hx.lvls hus, hl, ha.mono hx,
      hb, hev⟩

/-- The ghost state with a new origin for the domain memo of `v`. -/
def Ghost.withDomain (G : Ghost) (v : nbe.V) (o : LocalOrigin) : Ghost :=
  { G with origins := { G.origins with domains := Function.update G.origins.domains v o } }

/-- Recording a binder's domain with evidence keeps the invariant. -/
theorem Inv.setDom {W G Δ names} {en : nbe.Engine} {v : nbe.V} {i : Std.Usize} (hi : i.val = v.val)
    {slot : nbe.Slot} (hs : en.s.vals.val[i.val]? = some slot) {dom : Std.U32} {a D}
    {o : LocalOrigin} (h : Inv W G Δ names en) (ha : ReadsVal (Rd.ofEngine names en) v a)
    (hd : ReadsVal (Rd.ofEngine names en) dom D) (hsc : ScopedBy a.Below D)
    (hev : DomainEvidence W o a D) :
    Inv W (G.withDomain v o) Δ names { en with s := { en.s with vals := en.s.vals.set i { slot with dom := dom } } } where
  frame := by
    have hx := StoreExtends.memo (Rd.ofEngine names en) i slot hs dom
    refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, ?_⟩
    · intro j l hl
      obtain ⟨info, term, ht, hj, hidx, hv, hr, he⟩ := h.frame.locals j l hl
      exact ⟨info, term, ht, hj, hidx, hv, hr.mono hx, he⟩
    · intro j ty value w hw
      obtain ⟨l, hl, hr⟩ := h.frame.created j ty value w hw
      exact ⟨l, hl, hr.mono hx⟩
  world := by
    refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer, h.world.known,
      h.world.natOp, h.world.authorized⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ e n rfl hn
  store := by
    refine ⟨h.store.extended, fun w n l c sp hw => h.store.classes w n l c sp ?_⟩
    rw [← slotVal_setDom (Rd.ofEngine names en) i slot hs dom w]
    exact hw
  cache := h.cache.setDom hi hs ha hd hsc hev

/-! ## The body of `eval` -/

/-- The generated `eval` meets its contract, given the contracts of the entry
points it dispatches compound and leaf terms to. A bound variable evaluates to
its captured cell. -/
theorem eval_body (W : World) (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : CoreSpec W names fs) : Contract.eval W names (Proof.Core.body fs) := by
  intro self env e out h G Δ σ hinv henv hb
  dsimp only [Proof.Core.eval, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hW := hinv.world.terms view e n hview hn
  cases Result.ok_injective hview
  split at h
  · rename_i i
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨G, Δ, GhostExtends.refl G, FrameGrows.refl Δ, hinv, StoreExtends.refl _, fun v hv => ?_⟩
    subst hv
    obtain ⟨a, hc, ha⟩ := lookup_spec (names := names) hr henv
    exact ⟨a, ha, fun k hk => hk.cell hc, .bound hW hc⟩
  all_goals first
    | exact ih.eval_memo self env e out h G Δ σ hinv henv hb
    | exact ih.eval_leaf self env e out h G Δ σ hinv henv hb

/-! ## Binder domains -/

/-- The generated `lam_domain` meets its contract: it returns the cached domain,
or the evaluated domain term of a lambda or Π, or a lambda type's stored domain,
which it then records with evidence valid in its local context. -/
theorem lam_domain_correct (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.lam_domain W names (Proof.Core.body fs) := by
  intro self v out h G Δ a hinv ha hb hallow
  have hsv : ∃ x, Rd.slotVal (Rd.ofEngine names self) v = some x := by
    cases ha <;> exact ⟨_, by assumption⟩
  obtain ⟨x, hx⟩ := hsv
  obtain ⟨slot, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hcast : (UScalar.cast UScalarTy.Usize v).val = v.val := U32.cast_Usize_val_eq v
  dsimp only [Proof.Core.lam_domain, Proof.Core.body] at h
  simp only [lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bind_ok,
    alloc.vec.Vec.getElem?_Nat_eq, hcast, hs] at h
  split at h
  · rename_i hne
    cases Result.ok_injective h
    obtain ⟨a', D, ha', hd, hsc, hev⟩ := hinv.cache.domains v slot hs (by simpa using hne)
    rw [Reads.functional ha ha'] at *
    refine ⟨G, Δ, GhostExtends.refl G, FrameGrows.refl Δ, hinv, StoreExtends.refl _, ?_⟩
    intro _ hv
    cases hv
    exact ⟨D, hd, hsc, hev Δ hallow⟩
  · obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
    simp only [hv1, hv2, bind_ok] at h
    have ha0 := ha
    cases ha with
    | @lam _ _ _ bt _ hv henv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      simp only [bind_ok] at h
      obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg, hfg, hinv1, hs1, hq⟩ := ih.eval self _ _ _ he G Δ _ hinv henv hb
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg, hfg, hinv1, hs1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨D, hr1, hsc1, hev1⟩ := hq val rfl
        obtain ⟨slot1, hslot1, -⟩ := Option.map_eq_some_iff.mp (hs1.vals v _ hx)
        have hslot1' : self1.s.vals.val[v.val]? = some slot1 := hslot1
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hslot1'] at h
        cases h
        have hdom := Derives.domLam (b := bt) hev1
        have hm := StoreExtends.memo (Rd.ofEngine names self1) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact hslot1) val
        refine ⟨G1.withDomain v (.dependent Δ1.localContext), Δ1, fun s ps h => hg s ps h, hfg,
          hinv1.setDom (slot := slot1) hcast (by rw [hcast]; exact hslot1) (ha0.mono hs1) hr1 hsc1
            (o := .dependent Δ1.localContext) (fun Δ'' ho => hdom.unscoped trivial ho.2),
          hs1.trans hm, ?_⟩
        intro _ hv
        cases hv
        exact ⟨D, hr1.mono hm, hsc1, hdom⟩
    | @pi _ _ _ bt _ hv henv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      simp only [bind_ok] at h
      obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg, hfg, hinv1, hs1, hq⟩ := ih.eval self _ _ _ he G Δ _ hinv henv hb
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg, hfg, hinv1, hs1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨D, hr1, hsc1, hev1⟩ := hq val rfl
        obtain ⟨slot1, hslot1, -⟩ := Option.map_eq_some_iff.mp (hs1.vals v _ hx)
        have hslot1' : self1.s.vals.val[v.val]? = some slot1 := hslot1
        simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hslot1'] at h
        cases h
        have hdom := Derives.domPi (b := bt) hev1
        have hm := StoreExtends.memo (Rd.ofEngine names self1) (UScalar.cast .Usize v) slot1
          (by rw [hcast]; exact hslot1) val
        refine ⟨G1.withDomain v (.dependent Δ1.localContext), Δ1, fun s ps h => hg s ps h, hfg,
          hinv1.setDom (slot := slot1) hcast (by rw [hcast]; exact hslot1) (ha0.mono hs1) hr1 hsc1
            (o := .dependent Δ1.localContext) (fun Δ'' ho => hdom.unscoped trivial ho.2),
          hs1.trans hm, ?_⟩
        intro _ hv
        cases hv
        exact ⟨D, hr1.mono hm, hsc1, hdom⟩
    | @lamType _ dv _ _ _ _ hv hd henv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      have hs' : self.s.vals.val[v.val]? = some slot := hs
      simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, hcast, hs'] at h
      cases h
      have hm := StoreExtends.memo (Rd.ofEngine names self) (UScalar.cast .Usize v) slot
        (by rw [hcast]; exact hs) dv
      refine ⟨G.withDomain v .independent, Δ, fun _ _ h => h, FrameGrows.refl Δ,
        hinv.setDom (slot := slot) hcast (by rw [hcast]; exact hs) ha0 hd (fun k hk => hk.1)
          (o := .independent) (fun _ _ => .domLamType),
        hm, ?_⟩
      intro _ hv
      cases hv
      exact ⟨_, hd.mono hm, fun k hk => hk.1, .domLamType⟩
    | neutral hv | sort hv | nat hv | str hv | unused hv =>
      rw [Option.some.inj (hx.symm.trans hv)] at h
      simp at h

/-! ## Delayed instantiation -/

/-- Successful forcing of a lambda's type is exactly the suspended infer-only
inference of its body under the captured environment pushed with the actual
argument's code. -/
theorem instantiate_lamType_exact {W names} {fs : Proof.Core.Functions} (ih : CoreSpec W names fs)
    {G Δ} {self : nbe.Engine} {p a : nbe.V} {d σ b ca} (hinv : Inv W G Δ names self)
    (hp : ReadsVal (Rd.ofEngine names self) p (.lamType d σ b))
    (ha : ReadsVal (Rd.ofEngine names self) a ca) (hσ : σ.Below Δ.depth) (hca : ca.Below Δ.depth)
    {out} (h : Proof.Core.instantiate (Proof.Core.body fs) self p a = ok out) :
    EnginePost W names G Δ self out
      (ValOut (fun k => σ.Below k ∧ ca.Below k) fun Δ' τ => InstD W Δ' (.lamType d σ b) ca τ) := by
  cases hp with
  | lamType hv _ henv =>
    dsimp only [Proof.Core.instantiate, Proof.Core.body] at h
    obtain ⟨view, hv1, hv2⟩ := engine_view_val hv
    simp only [hv1, hv2, bind_ok] at h
    obtain ⟨⟨env2, self1⟩, hx, h⟩ := bind_eq_ok h
    obtain ⟨hs1, hok1, hr1, -, -, envs, ext, rfl⟩ :=
      extend_spec names self _ a env2 self1 σ ca hinv.store.extended hx henv ha
    have hinv1 := hinv.envs hs1 hok1
    obtain ⟨G', Δ', hg, hfg, hinv', hs2, hq⟩ :=
      ih.infer _ false env2 b out h G Δ (σ.push ca) hinv1 hr1 (hσ.push hca)
    refine ⟨G', Δ', hg, hfg, hinv', hs1.trans hs2, fun t ht => ?_⟩
    obtain ⟨τ, hτ, hsc, hi⟩ := hq t ht
    exact ⟨τ, hτ, fun k hk => hsc k (hk.1.push hk.2), .instLamType (by simpa using hi)⟩

end Kernel.Proof.Nbe
