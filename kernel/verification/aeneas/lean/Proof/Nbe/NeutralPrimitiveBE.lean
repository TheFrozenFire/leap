import Proof.Nbe.NeutralCacheBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Equality of projection-interner keys compares both stored identities. -/
theorem projectionKey_eq_spec : Model.EqSpec (Pair.Insts.CoreCmpEq nbe.V.Insts.CoreCmpEq nbe.Elim.Insts.CoreCmpEq) := by
  intro a b
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  cases a₂ <;> cases b₂ <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq, nbe.V.Insts.CoreCmpPartialEqV.eq,
      nbe.Elim.Insts.CoreCmpPartialEqElim.eq, nbe.Elim.read_discriminant,
      core.cmp.impls.PartialEqU32.eq, lift, bind_ok]
  all_goals repeat' (first | split | simp_all)

/-- The allocation branch of neutral elimination interning. -/
@[irreducible] noncomputable def neutralAppMiss (self : nbe.Engine) (f : nbe.V) (elim : nbe.Elim) (slot : Option Usize) :
    Result (nbe.V × nbe.Engine) := do
  let v ← nbe.Engine.view self
  let (head, prev) ← nbe.View.spine v f
  let i ← lift (UScalar.cast .Usize prev)
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.SpineNode)
      self.s.spines i
  let i1 := alloc.vec.Vec.len self.s.spines
  let sp ← nbe.id i1
  let i2 ← node.len + 1#u32
  let b ←
    match elim with
    | nbe.Elim.App _ => ok false
    | nbe.Elim.Proj _ _ => ok true
  let i3 ← lift (core.convert.num.FromU32Bool.from b)
  let i4 ← node.projections + i3
  let v1 ←
    alloc.vec.Vec.push self.s.spines
      ({ prev, elim := elim, len := i2, projections := i4 } : nbe.SpineNode)
  let (v2, self) ←
    nbe.Engine.push { self with s := { self.s with spines := v1 } }
      (nbe.Val.Neutral head sp)
  match slot with
  | none =>
    let (_, hm) ←
      std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq
        nbe.V.Insts.CoreCmpEq nbe.Elim.Insts.CoreCmpEq)
        (Pair.Insts.CoreHashHash nbe.V.Insts.CoreHashHash
        nbe.Elim.Insts.CoreHashHash)
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        self.s.proj_apps (f, elim) v2
    ok (v2, { self with s := { self.s with proj_apps := hm } })
  | some slot1 =>
    match elim with
    | nbe.Elim.App a =>
      let i5 ← table.pack f a
      let t1 ←
        table.Table.insert_at nbe.V.Insts.CoreMarkerCopy
          nbe.V.Insts.CoreDefaultDefault self.s.apps slot1 i5 v2
      ok (v2, { self with s := { self.s with apps := t1 } })
    | nbe.Elim.Proj _ _ =>
      let (_, hm) ←
        std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq
          nbe.V.Insts.CoreCmpEq nbe.Elim.Insts.CoreCmpEq)
          (Pair.Insts.CoreHashHash nbe.V.Insts.CoreHashHash
          nbe.Elim.Insts.CoreHashHash)
          rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
          self.s.proj_apps (f, elim) v2
      ok (v2, { self with s := { self.s with proj_apps := hm } })

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The generated spine reader returns the raw head and predecessor represented by a neutral. -/
theorem view_spine_raw {names view f ch es head prev}
    (hr : ReadsVal ⟨names, view.s, view.env⟩ f (.neutral ch es))
    (hc : nbe.View.spine view f = ok (head, prev)) :
    Rd.slotVal ⟨names, view.s, view.env⟩ f = some (.Neutral head prev) ∧
      Reads ⟨names, view.s, view.env⟩ .head head ch ∧ Reads ⟨names, view.s, view.env⟩ .spine prev es := by
  cases hr with
  | neutral hv hh hs =>
    obtain ⟨slot, hslot, hval⟩ := Option.map_eq_some_iff.mp hv
    have hr := view_val_of_slot view f slot hslot
    rw [hval] at hr
    simp only [nbe.View.spine, hr, bind_ok] at hc
    cases Result.ok_injective hc
    exact ⟨hv, hh, hs⟩

/-- Projection interning records its result at the source neutral's origin. -/
theorem neutral_proj_insert {W names G Δ self G1 Δ1 en1 f elim v ids ch es ce}
    (hi : Inv W G1 Δ1 names en1)
    (hf : ReadsVal (Rd.ofEngine names en1) f (.neutral ch es))
    (he : Reads (Rd.ofEngine names en1) .elim elim ce)
    (hr : ReadsVal (Rd.ofEngine names en1) v (.neutral ch (es ++ [ce])))
    (ho : G1.handles.val v = G1.handles.val f)
    (hg : GhostExtends G G1 (Rd.ofEngine names self))
    (hframe : FrameGrows Δ Δ1)
    (hx : EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en1))
    (hins : std.collections.hash.map.HashMap.insert
      (Pair.Insts.CoreCmpEq nbe.V.Insts.CoreCmpEq nbe.Elim.Insts.CoreCmpEq)
      (Pair.Insts.CoreHashHash nbe.V.Insts.CoreHashHash nbe.Elim.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher en1.s.proj_apps (f, elim) v = ok ids)
    {o} (hres : (G1.handles.val v).Refines o) :
    EnginePost W names G Δ self (.Ok v, {en1 with s := {en1.s with proj_apps := ids.2}})
      (fun _ G' R r => ReadsVal R r (.neutral ch (es ++ [ce])) ∧ (G'.handles.val r).Refines o) := by
  have hids : ∀ f' e' r, Model.FiniteMap.lookup ids.2.contents (f', e') = some r →
      ∃ h es ce, ReadsVal (Rd.ofEngine names en1) f' (.neutral h es) ∧
        Reads (Rd.ofEngine names en1) .elim e' ce ∧
        ReadsVal (Rd.ofEngine names en1) r (.neutral h (es ++ [ce])) ∧
        UsableBy (G1.handles.val f') (G1.handles.val r) := by
    intro f' e' r ht
    rw [Terms.map_insert_contents projectionKey_eq_spec hins] at ht
    by_cases hk : (f', e') = (f, elim)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rw [Model.FiniteMap.lookup_put_same] at ht
      cases ht
      exact ⟨ch, es, ce, hf, he, hr, by rw [ho]; exact .refl _⟩
    · rw [Model.FiniteMap.lookup_put_other _ _ _ _ hk] at ht
      exact hi.cache.projApps f' e' r ht
  have hx2 := projApps_store_extends (Rd.ofEngine names en1) ids.2
  exact ⟨G1, Δ1, hg, hframe, hi.setProjApps ids.2 hids, hx.trans hx2.issued,
    fun r h => by cases h; exact ⟨hr.mono hx2, hres⟩⟩

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

attribute [local irreducible] std.collections.hash.map.HashMap.insert std.collections.hash.map.HashMap.get

/-- The origin retained by a neutral application or projection. -/
def neutralElimOrigin (G : Ghost) (f : nbe.V) (el : nbe.Elim) : LocalOrigin :=
  match el with | .App a => (G.handles.val f).join (G.handles.val a) | .Proj .. => G.handles.val f

theorem neutral_origin_facts (G : Ghost) (Δ : Ctx) (f : nbe.V) (o : LocalOrigin)
    (ho : o.Allows Δ) (hfo : (G.handles.val f).Refines o) (el : nbe.Elim)
    (ha : ∀ a, el = .App a → (G.handles.val a).Refines o) :
    let oi := neutralElimOrigin G f el
    oi.Refines o ∧ (G.handles.val f).Refines oi ∧
      (∀ a, el = .App a → (G.handles.val a).Refines oi) := by
  cases el with
  | App a =>
    refine ⟨hfo.join (ha a rfl), LocalOrigin.Refines.join_left _ _, ?_⟩
    intro a' heq
    cases heq
    exact LocalOrigin.Refines.join_right (hfo Δ ho) (ha a rfl Δ ho)
  | Proj n i => exact ⟨hfo, LocalOrigin.Refines.refl _, by intro a heq; cases heq⟩

/-- Readable existing values retain their origins through ghost growth. -/
theorem GhostExtends.val_of_reads {G G' R v a} (h : GhostExtends G G' R)
    (hr : ReadsVal R v a) : G'.handles.val v = G.handles.val v := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hr.isSome
  exact h.vals v x hx

/-- A cache miss extends the represented neutral and records a reusable interning entry. -/
theorem neutralAppMiss_spec {W names self f elim slot v en G Δ ch es ce o}
    (hc : neutralAppMiss self f elim slot = ok (v, en))
    (hi : Inv W G Δ names self)
    (hf : ReadsVal (Rd.ofEngine names self) f (.neutral ch es))
    (he : Reads (Rd.ofEngine names self) .elim elim ce)
    (ho : o.Allows Δ) (hfo : (G.handles.val f).Refines o)
    (hao : ∀ a, elim = .App a → (G.handles.val a).Refines o)
    (hslot : slot = none → ∃ n i, elim = .Proj n i) :
    EnginePost W names G Δ self (.Ok v, en)
      (fun _ G' R r => ReadsVal R r (.neutral ch (es ++ [ce])) ∧ (G'.handles.val r).Refines o) := by
  let oi := neutralElimOrigin G f elim
  obtain ⟨hio, hfi, hai⟩ := neutral_origin_facts G Δ f o ho hfo elim hao
  unfold neutralAppMiss at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  obtain ⟨⟨head, prev⟩, hprev, hc⟩ := bind_eq_ok hc
  have hfraw : (Rd.ofEngine names self).slotVal f = some (.Neutral head prev) ∧
      Reads (Rd.ofEngine names self) .head head ch ∧ Reads (Rd.ofEngine names self) .spine prev es := by
    cases Result.ok_injective hv
    exact view_spine_raw hf hprev
  simp only [lift, bind_ok] at hc
  obtain ⟨parent, hparent, hc⟩ := bind_eq_ok hc
  have hparent := vec_index hparent
  rw [U32.cast_Usize_val_eq] at hparent
  obtain ⟨sp, hid, hc⟩ := bind_eq_ok hc
  obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
  have hlen : len.val = parent.len.val + 1 := by
    have hadd := UScalar.add_equiv parent.len 1#u32
    rw [hlen] at hadd
    exact hadd.2.1
  obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
  have hb : (if b then 1#u32 else 0#u32 : U32).val = elimProjections elim := by
    cases elim <;> cases Result.ok_injective hb <;> rfl
  simp only [core.convert.num.FromU32Bool.from] at hc
  obtain ⟨projs, hproj, hc⟩ := bind_eq_ok hc
  have hproj : projs.val = parent.projections.val + elimProjections elim := by
    have hpr := UScalar.add_equiv parent.projections (if b then 1#u32 else 0#u32)
    rw [hproj] at hpr
    simpa only [hb] using hpr.2.1
  obtain ⟨spines, hspines, hc⟩ := bind_eq_ok hc
  obtain ⟨⟨w, en1⟩, hp, hc⟩ := bind_eq_ok hc
  obtain ⟨G1, Δ1, hg1, hframe, hi1, hx1, hq⟩ := neutral_allocate hi hfraw.1 hfraw.2.1 hfraw.2.2 he
    hparent hlen hproj hid hspines hp oi (hio Δ ho) hfi hai
  obtain ⟨hr, horigin⟩ := hq w rfl
  have hreadf := hf.mono hx1.toStoreExtends
  have hreade := he.mono hx1.toStoreExtends
  have hres : (G1.handles.val w).Refines o := by rw [horigin]; exact hio
  cases slot with
  | none =>
    obtain ⟨n, i, rfl⟩ := hslot rfl
    obtain ⟨ids, hins, hc⟩ := bind_eq_ok hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    exact neutral_proj_insert hi1 hreadf hreade hr
      (horigin.trans (hg1.val_of_reads hf).symm) hg1 hframe hx1 hins hres
  | some idx =>
    cases elim with
    | App a =>
      obtain ⟨key, hk, hc⟩ := bind_eq_ok hc
      obtain ⟨apps, hins, hc⟩ := bind_eq_ok hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
      cases he with
      | app ha =>
        have hentries : ∀ k r, TableHas apps k r →
            ∃ f a h es ca, k.val = f.val * 2 ^ 32 + a.val ∧
              ReadsVal (Rd.ofEngine names en1) f (.neutral h es) ∧
              ReadsVal (Rd.ofEngine names en1) a ca ∧
              ReadsVal (Rd.ofEngine names en1) r (.neutral h (es ++ [.app ca])) ∧
              UsableBy ((G1.handles.val f).join (G1.handles.val a)) (G1.handles.val r) := by
          intro k r ht
          rcases insert_at_has hins ht with ⟨rfl, rfl⟩ | ht
          · refine ⟨f, a, ch, es, _, pack_val hk, hreadf, ha.mono hx1, hr, ?_⟩
            rw [horigin, hg1.val_of_reads hf, hg1.val_of_reads ha]
            exact .refl _
          · exact hi1.cache.apps k r ht
        have hx2 := apps_store_extends (Rd.ofEngine names en1) apps
        exact ⟨G1, Δ1, hg1, hframe, hi1.setApps apps hentries (TableClearable.insert_at hins), hx1.trans hx2.issued,
          fun _ h => by cases h; exact ⟨hr.mono hx2, hres⟩⟩
    | Proj n i =>
      obtain ⟨ids, hins, hc⟩ := bind_eq_ok hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
      exact neutral_proj_insert hi1 hreadf hreade hr
        (horigin.trans (hg1.val_of_reads hf).symm) hg1 hframe hx1 hins hres

end Kernel.Proof.Nbe

namespace Kernel.Proof.Nbe

attribute [local irreducible] std.collections.hash.map.HashMap.insert std.collections.hash.map.HashMap.get

/-- Neutral interning preserves represented eliminations and their reusable input origins. -/
theorem NeedsBE.neutralApp_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBE.NeutralAppSpec W names := by
  intro self f elim v en hc G Δ ch es ce o hi hf he ho hfo hao
  unfold nbe.Engine.neutral_app at hc
  obtain ⟨dispatch, hd, hc⟩ := bind_eq_ok hc
  cases elim with
  | App a =>
    obtain ⟨key, hk, hd⟩ := bind_eq_ok hd
    obtain ⟨⟨probe, apps⟩, hp, hd⟩ := bind_eq_ok hd
    obtain ⟨hsub, hfound⟩ := probe_has hp
    have hi0 := hi.setApps apps (fun k r hr => hi.cache.apps k r (hsub k r hr)) (hi.clearable.apps.probe hp)
    have hx0 := (apps_store_extends (Rd.ofEngine names self) apps).issued (G := G) (G' := G)
    cases probe with
    | Found w =>
      cases Result.ok_injective hd
      cases Result.ok_injective hc
      obtain ⟨f', a', ch', es', ca, hkey, hf', ha', hr, hu⟩ :=
        hi.cache.apps key v (hsub _ _ (hfound _ rfl))
      obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val hk).symm.trans hkey)
      have hfun := hf.functional hf'
      cases hfun
      cases he with
      | app ha =>
        have heq := ha.functional ha'
        cases heq
        exact ⟨G, Δ, .refl _ _, .refl _, hi0, hx0, fun _ h => by
          cases h; exact ⟨hr.mono hx0, hu.trans (hfo.join (hao a rfl))⟩⟩
    | Vacant slot =>
      cases Result.ok_injective hd
      have hc' : neutralAppMiss {self with s := {self.s with apps}} f (.App a) (some slot) = ok (v, en) := by
        unfold neutralAppMiss
        dsimp only at hc ⊢
        exact hc
      obtain ⟨G1, Δ1, hg, hframe, hi1, hx, hq⟩ := neutralAppMiss_spec hc' hi0
        (hf.mono hx0) (he.mono hx0) ho hfo hao (by intro h; cases h)
      exact ⟨G1, Δ1, (GhostExtends.refl G _).trans hg hx0, hframe, hi1, hx0.trans hx, hq⟩
  | Proj n i =>
    obtain ⟨hit, hh, hd⟩ := bind_eq_ok hd
    rw [Terms.map_get_lookup projectionKey_eq_spec self.s.proj_apps (f, .Proj n i)] at hh
    have hh := Result.ok_injective hh
    cases hit with
    | some w =>
      cases Result.ok_injective hd
      cases Result.ok_injective hc
      obtain ⟨ch', es', ce', hf', he', hr, hu⟩ := hi.cache.projApps f (.Proj n i) v hh
      have hfun := hf.functional hf'
      cases hfun
      have heq := he.functional he'
      cases heq
      exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by
        cases h; exact ⟨hr, hu.trans hfo⟩⟩
    | none =>
      cases Result.ok_injective hd
      have hc' : neutralAppMiss self f (.Proj n i) none = ok (v, en) := by
        unfold neutralAppMiss
        dsimp only at hc ⊢
        exact hc
      exact neutralAppMiss_spec hc' hi hf he ho hfo hao (fun _ => ⟨n, i, rfl⟩)

end Kernel.Proof.Nbe
