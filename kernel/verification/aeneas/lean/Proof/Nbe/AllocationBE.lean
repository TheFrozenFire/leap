import Proof.Nbe.MemoStoreReads
import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A fresh value gets its assigned origin; every other value keeps its origin. -/
def Ghost.withVal (G : Ghost) (v : nbe.V) (o : LocalOrigin) : Ghost :=
  { G with handles := { G.handles with val := Function.update G.handles.val v o } }

/-- Handle origins remain coherent under slot growth that preserves old origins. -/
theorem HandlesOK.appendVals {W H H'} {R : Rd} {vals : alloc.vec.Vec nbe.Slot}
    (h : HandlesOK W H R)
    (hold : ∀ (i : Nat) slot, R.s.vals.val[i]? = some slot → vals.val[i]? = some slot)
    (hval : ∀ v, (R.slotVal v).isSome → H'.val v = H.val v)
    (henv : H'.env = H.env) (hspine : H'.spine = H.spine)
    (hnew : ∀ v slot, vals.val[v.val]? = some slot → R.slotVal v = none →
      SlotOrigins W H' ⟨R.names, { R.s with vals := vals }, R.environment⟩ v slot.val)
    (hlocal : ∀ v i sp, Rd.slotVal ⟨R.names, { R.s with vals := vals }, R.environment⟩ v = some (.Neutral (.Local i) sp) →
      R.slotVal v = none → H'.val v ≠ .independent) :
    HandlesOK W H' ⟨R.names, { R.s with vals := vals }, R.environment⟩ := by
  have hx := StoreExtends.appendVals R vals hold
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v slot hs
    by_cases hex : (R.slotVal v).isSome
    · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
      obtain ⟨old, ho, hxval⟩ := Option.map_eq_some_iff.mp hv
      have hs' := hold _ _ ho
      rw [hs] at hs'
      cases hs'
      have hv := h.slots v slot ho
      unfold SlotOrigins at hv ⊢
      split at hv
      · obtain ⟨h1, h2, h3⟩ := hv
        refine ⟨h1, by rw [hspine, hval _ hex]; exact h2, ?_⟩
        unfold HeadOrigins at h3 ⊢
        split at h3
        · exact ⟨hx.isSome_val h3.1, by rw [hval _ h3.1, hval _ hex]; exact h3.2⟩
        · obtain ⟨info, hi, h1, h2, back, origin⟩ := h3
          exact ⟨info, hi, hx.isSome_val h1, by rw [hval _ h1, hval _ hex]; exact h2,
            hx.vals _ _ back, by rw [hval _ (by rw [back]; rfl), hval _ hex]; exact origin⟩
        · trivial
      · exact ⟨hv.1, by rw [henv, hval _ hex]; exact hv.2.1,
          by rw [hval _ hex]; exact hv.2.2⟩
      · exact ⟨hv.1, by rw [henv, hval _ hex]; exact hv.2.1,
          by rw [hval _ hex]; exact hv.2.2⟩
      · exact ⟨hx.isSome_val hv.1, by rw [hval _ hv.1, hval _ hex]; exact hv.2.1,
          hv.2.2.1, by rw [henv, hval _ hex]; exact hv.2.2.2.1,
          by rw [hval _ hex]; exact hv.2.2.2.2⟩
      all_goals trivial
    · exact hnew v slot hs (by simpa using hex)
  · intro e node hn
    obtain ⟨h1, h2⟩ := h.envs e node hn
    refine ⟨fun hf hl => ?_, fun hf fr hfr i v hb hfv => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h1 hf hl
      exact ⟨a1, hx.isSome_val a2, by rw [henv]; exact a3,
        by rw [hval _ a2, henv]; exact a4⟩
    · obtain ⟨a1, a2⟩ := h2 hf fr hfr i v hb hfv
      exact ⟨hx.isSome_val a1, by rw [hval _ a1, henv]; exact a2⟩
  · intro sp node hne hs
    obtain ⟨h1, h2, h3⟩ := h.spines sp node hne hs
    exact ⟨h1, by rw [hspine]; exact h2,
      fun a ha => ⟨hx.isSome_val (h3 a ha).1,
        by rw [hval _ (h3 a ha).1, hspine]; exact (h3 a ha).2⟩⟩
  · rw [henv]; exact h.root
  · rw [hspine]; exact h.empty
  · intro v i sp hs
    by_cases hex : (R.slotVal v).isSome
    · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
      rw [hx.vals _ _ hv] at hs
      cases hs
      rw [hval _ hex]
      exact h.localHeads v i sp hv
    · exact hlocal v i sp hs (by simpa using hex)
  · exact ⟨hx.vals _ _ h.unused.1, (hval _ (by rw [h.unused.1]; rfl)).trans h.unused.2⟩
  · intro i sb hs
    obtain ⟨node, hn, hi, hf, hl, ho⟩ := h.substRoots i sb hs
    exact ⟨node, hn, hi, hf, hl, by rw [henv]; exact ho⟩

/-- Pushing a value appends one fresh slot with unset memos and returns its index. -/
theorem push_structure {self self' : nbe.Engine} {val : nbe.Val} {v : nbe.V}
    (h : nbe.Engine.push self val = ok (v, self')) :
    v.val = self.s.vals.val.length ∧ ∃ vals,
      vals.val = self.s.vals.val ++ [⟨val, nbe.NONE, nbe.NONE, nbe.NONE⟩] ∧
      self' = { self with s := { self.s with vals := vals } } := by
  unfold nbe.Engine.push at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, hp, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨id_val hi, vals, vec_push hp, rfl⟩

/-- A pushed value inherits an origin usable in the active context. -/
theorem EvaluatorIssuance.push {G : Ghost} {self self' : nbe.Engine} {val v o}
    (hp : nbe.Engine.push self val = ok (v, self'))
    (active : ∀ c, o = .dependent c → c = self.s.context.val) :
    EvaluatorIssuance G (G.withVal v o) self.s self'.s := by
  classical
  obtain ⟨atEnd, vals, appended, rfl⟩ := push_structure hp
  refine ⟨rfl, rfl, rfl, fun _ _ _ h => .inl h, ?_, fun _ _ _ _ _ h => .inl h⟩
  intro w value c present origin
  by_cases same : w = v
  · subst w
    simp only [Ghost.withVal, Function.update_self] at origin
    exact .inr (active c origin)
  · simp only [Ghost.withVal, Function.update_of_ne same] at origin
    refine .inl ⟨value, ?_, origin⟩
    have low : w.val < self.s.vals.val.length := by
      by_contra high
      have high : self.s.vals.val.length ≤ w.val := by omega
      change (vals.val[w.val]?).map nbe.Slot.val = some value at present
      rw [appended, List.getElem?_append_right high] at present
      have offset : w.val - self.s.vals.val.length = 0 := by
        by_contra different
        simp [different] at present
      exact same (UScalar.eq_of_val_eq (by omega))
    change (vals.val[w.val]?).map nbe.Slot.val = some value at present
    simpa only [appended, List.getElem?_append_left low] using present

/-- A pushed value's index is below `STUCK`. -/
theorem push_bound {self self' : nbe.Engine} {val : nbe.Val} {v : nbe.V}
    (h : nbe.Engine.push self val = ok (v, self')) : v.val < U32.max - 1 := by
  unfold nbe.Engine.push at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [nbe.Slot.new, bind_ok] at h
  obtain ⟨vals, hp, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact id_lt_stuck hi

/-- Pushing a value preserves the invariant when its parts have coherent
origins and its constant class fits the world. -/
theorem Inv.push {W G Δ names} {self self' : nbe.Engine} {val : nbe.Val} {v : nbe.V}
    (h : Inv W G Δ names self) (hp : nbe.Engine.push self val = ok (v, self'))
    (o : LocalOrigin)
    (hparts : SlotOrigins W (G.withVal v o).handles (Rd.ofEngine names self') v val)
    (hclass : ∀ n l c sp, val = .Neutral (.Const n l c) sp → W.ClassFits n c)
    (hterms : SlotTermScoped W Δ.termLocals.length val)
    (hstring : ∀ e, val = .Str e → ∃ s, W.node e = some (.Str s))
    (hlocal : ∀ lid sp, val = .Neutral (.Local lid) sp → o ≠ .independent ∧
      ∃ info, self'.s.locals.val[lid.val]? = some info ∧ info.index.val < Δ.termLocals.length)
    (hroot : SlotTermRoots W val) :
    Inv W (G.withVal v o) Δ names self' ∧
      GhostExtends G (G.withVal v o) (Rd.ofEngine names self) ∧
      StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names self') ∧
      (Rd.ofEngine names self').slotVal v = some val := by
  have hlt := push_bound hp
  obtain ⟨hi, vals, hvals, rfl⟩ := push_structure hp
  have hvlen : vals.val.length ≤ U32.max - 1 := by
    rw [hvals, List.length_append, List.length_singleton]; omega
  have hold : ∀ (i : Nat) slot, self.s.vals.val[i]? = some slot → vals.val[i]? = some slot := by
    intro i slot hs
    rw [hvals, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1]
    exact hs
  have hx := StoreExtends.appendVals (Rd.ofEngine names self) vals hold
  have hgv : ∀ w, ((Rd.ofEngine names self).slotVal w).isSome →
      (G.withVal v o).handles.val w = G.handles.val w := by
    intro w hw
    obtain ⟨x, hslot⟩ := Option.isSome_iff_exists.mp hw
    obtain ⟨slot, hs, -⟩ := Option.map_eq_some_iff.mp hslot
    have hne : w ≠ v := by
      intro heq
      have hlt : w.val < self.s.vals.val.length := (List.getElem?_eq_some_iff.mp hs).1
      rw [heq, hi] at hlt
      omega
    simp [Ghost.withVal, Function.update_of_ne hne]
  have hnew : ∀ w slot, vals.val[w.val]? = some slot →
      (Rd.ofEngine names self).slotVal w = none →
      w = v ∧ slot = ⟨val, nbe.NONE, nbe.NONE, nbe.NONE⟩ := by
    intro w slot hs hn
    have hge : self.s.vals.val.length ≤ w.val := by
      by_contra hlt
      have hlt' : w.val < self.s.vals.val.length := by omega
      change (self.s.vals.val[w.val]?).map (·.val) = none at hn
      rw [List.getElem?_eq_getElem hlt'] at hn
      cases hn
    rw [hvals, List.getElem?_append_right hge] at hs
    obtain ⟨heq, rfl⟩ : w.val = self.s.vals.val.length ∧ slot = ⟨val, nbe.NONE, nbe.NONE, nbe.NONE⟩ := by
      have hoff : w.val - self.s.vals.val.length = 0 := by
        by_contra hne
        simp [hne] at hs
      simp [hoff] at hs
      exact ⟨by omega, hs.symm⟩
    exact ⟨UScalar.eq_of_val_eq (heq.trans hi.symm), rfl⟩
  have hc := h.cache.ghost (G' := G.withVal v o) rfl rfl hgv (fun _ _ => rfl)
  have hcache : CacheOK W (G.withVal v o)
      (Rd.ofEngine names { self with s := { self.s with vals := vals } }) := by
    apply CacheOK.transfer rfl hc hx
    · intro w slot hs hd
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
        obtain ⟨old, ho, -⟩ := Option.map_eq_some_iff.mp hv
        have hh := hold _ _ ho
        rw [hs] at hh
        cases hh
        obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := hc.domains w slot ho hd
        exact ⟨a, D, ha.mono hx, hD.mono hx, hsc, hu, hev⟩
      · obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        exact (hd rfl).elim
    · intro w slot r hs hm
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
        obtain ⟨old, ho, -⟩ := Option.map_eq_some_iff.mp hv
        have hh := hold _ _ ho
        rw [hs] at hh
        cases hh
        obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := hc.whnf w slot r ho hm
        exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
      · obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        simp [Memo] at hm
    · intro w slot r hs hm hst
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
        obtain ⟨old, ho, -⟩ := Option.map_eq_some_iff.mp hv
        have hh := hold _ _ ho
        rw [hs] at hh
        cases hh
        obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := hc.red w slot r ho hm hst
        exact ⟨a, b, ha.mono hx, hb.mono hx, hsc, hu, hev⟩
      · obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        simp [Memo] at hm
    · intro k e hk
      obtain ⟨parent, value, hkey, hp, hv, he, hu⟩ := hc.extended k e hk
      exact ⟨parent, value, hkey, hp, hx.isSome_val hv, he, hu⟩
    · intro e node hn hp
      obtain ⟨σ, σ', hσ, hσ', hsub, hcell, hu⟩ := hc.pruned e node hn hp
      exact ⟨σ, σ', hσ.mono hx, hσ'.mono hx, hsub, hcell, hu⟩
  have rootPreserved : TermRoots W
      (Rd.ofEngine names { self with s := { self.s with vals := vals } }) Δ := by
    apply h.termRoots.transfer
    · intro w value raw
      obtain ⟨slot, hs, he⟩ := Option.map_eq_some_iff.mp raw
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨oldval, hv⟩ := Option.isSome_iff_exists.mp hex
        obtain ⟨old, ho, hval⟩ := Option.map_eq_some_iff.mp hv
        have hh := hold _ _ ho
        rw [hs] at hh
        cases hh
        exact .inl (Option.map_eq_some_iff.mpr ⟨slot, ho, he⟩)
      · obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        cases he
        exact .inr hroot
    · intro i info raw
      exact .inl ⟨i, raw⟩
    · intro i ty value raw
      exact .inl ⟨i, raw⟩
  have hdomains : MemoPrefixes W (Rd.ofEngine names {self with s := {self.s with vals := vals}}) := by
    apply h.memoPrefixes.appendVals vals hold
    intro i slot stored missing
    change vals.val[i]? = some slot at stored
    rw [hvals, List.getElem?_append_right (List.getElem?_eq_none_iff.mp missing)] at stored
    have index : i - self.s.vals.val.length = 0 := by
      by_contra different
      simp [different] at stored
    simp only [index, List.getElem?_cons_zero, Option.some.injEq] at stored
    subst slot
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨?_, h.current, h.scope, ?_, ?_, hcache, ?_, ?_, h.prefixes.transfer hx rfl rfl, h.termStore, rootPreserved, {h.clearable with }, hdomains, h.localFresh⟩,
    ⟨fun _ _ hs => hs, fun _ _ _ hl => hl,
      fun w x hw => hgv w (by rw [hw]; rfl), fun _ _ _ => rfl, fun _ _ _ => rfl⟩, hx, ?_⟩
  · refine ⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context, ?_, h.frame.rigidFree, ?_, h.frame.termLocals, h.frame.recorded⟩
    · intro i l hl
      obtain ⟨info, term, ht, hi, hidx, hv, hr, he⟩ := h.frame.locals i l hl
      exact ⟨info, term, ht, hi, hidx, hv, hr.mono hx, he⟩
    · intro i ty value w hw
      obtain ⟨l, hl, hr⟩ := h.frame.created i ty value w hw
      exact ⟨l, hl, hr.mono hx⟩
  · refine ⟨h.world.nameKeys, ?_, h.world.levels, h.world.decls, h.world.installer,
      h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩
    intro view e n hv hn
    cases Result.ok_injective hv
    exact h.world.terms _ _ _ rfl hn
  · refine ⟨h.store.extended, ?_, h.store.emptySpine, h.store.rootEnv.mono hx, (by first | exact h.store.emptyLevels | exact hx.lvls h.store.emptyLevels), h.store.spines, h.store.universes, ?_,
      ⟨hvlen, h.store.bounds.envs, h.store.bounds.spines, h.store.bounds.lists⟩, h.store.frameStorage⟩
    · intro w n l c sp hw
      obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hw
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
        obtain ⟨old, ho, -⟩ := Option.map_eq_some_iff.mp hv
        have hh := hold _ _ ho
        rw [hs] at hh
        cases hh
        exact h.store.classes w n l c sp (Option.map_eq_some_iff.mpr ⟨slot, ho, hsl⟩)
      · obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        exact hclass n l c sp hsl
    · intro w e hw
      obtain ⟨slot, hs, hsl⟩ := Option.map_eq_some_iff.mp hw
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
        obtain ⟨old, ho, -⟩ := Option.map_eq_some_iff.mp hv
        have hh := hold _ _ ho
        rw [hs] at hh
        cases hh
        exact h.store.strings w e (Option.map_eq_some_iff.mpr ⟨slot, ho, hsl⟩)
      · obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        exact hstring e hsl
  · apply h.handles.appendVals hold hgv rfl rfl
    · intro w slot hs hn
      obtain ⟨rfl, rfl⟩ := hnew w slot hs hn
      exact hparts
    · intro w lid sp hw hn
      obtain ⟨slot, hs, he⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨rfl, rfl⟩ := hnew w slot hs hn
      simpa [Ghost.withVal] using (hlocal lid sp he).1
  · refine ⟨h.termScopes.declarations, ?_, ?_⟩
    · intro w value hw hu
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hex
        have hx' := (StoreExtends.appendVals (Rd.ofEngine names self) vals hold).vals w x hx
        rw [hw] at hx'
        cases hx'
        apply h.termScopes.closures w value hx
        change ((G.withVal v o).handles.val w).Allows Δ at hu
        rw [hgv w hex] at hu
        exact hu
      · obtain ⟨slot, hs, he⟩ := Option.map_eq_some_iff.mp hw
        obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        cases he
        exact hterms
    · intro w lid sp hw hu
      by_cases hex : ((Rd.ofEngine names self).slotVal w).isSome
      · obtain ⟨x, hv⟩ := Option.isSome_iff_exists.mp hex
        have hv' := hx.vals w x hv
        rw [hw] at hv'
        cases hv'
        apply h.termScopes.localHeads w lid sp hv
        change ((G.withVal v o).handles.val w).Allows Δ at hu
        rw [hgv w hex] at hu
        exact hu
      · obtain ⟨slot, hs, he⟩ := Option.map_eq_some_iff.mp hw
        obtain ⟨rfl, rfl⟩ := hnew w slot hs (by simpa using hex)
        exact (hlocal lid sp he).2
  · simp [Rd.slotVal, hvals, hi]

end Kernel.Proof.Nbe
