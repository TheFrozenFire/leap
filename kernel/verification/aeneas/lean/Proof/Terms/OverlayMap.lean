import Proof.Terms.Memo
import Proof.Terms.CopyOnWrite

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

open Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Frozen hash probing depends on its table and entries, independently of
private overlay state threaded through the generated loop. -/
theorem map_probe_frame {K V Q : Type} (hashK : core.hash.Hash K)
    (eqQ : core.cmp.Eq Q) (borrow : core.borrow.Borrow K Q)
    (before after : storage.Map K V) (key : Q)
    (table : alloc.sync.Arc (storage.FlatMap K V))
    (slots : alloc.sync.Arc (alloc.vec.Vec U64)) (hash : U32)
    (slot remaining : Usize) (entries : storage.Base (K × V)) :
    storage.Map.get_base_loop hashK eqQ borrow before key table slots hash slot remaining entries =
      storage.Map.get_base_loop hashK eqQ borrow after key table slots hash slot remaining entries := by
  have aux : ∀ n (remaining : Usize), remaining.val = n → ∀ slot,
      storage.Map.get_base_loop hashK eqQ borrow before key table slots hash slot remaining entries =
        storage.Map.get_base_loop hashK eqQ borrow after key table slots hash slot remaining entries := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro remaining equal slot
      rw [storage.Map.get_base_loop, storage.Map.get_base_loop]
      by_cases positive : remaining > 0#usize
      · simp only [positive, ↓reduceIte]
        let next : Usize := ⟨BitVec.ofNat _ (remaining.val - 1)⟩
        have lower : 1 ≤ remaining.val := by scalar_tac
        have sub : remaining - 1#usize = ok next := by
          change UScalar.sub remaining 1#usize = ok next
          simp [UScalar.sub, next, Nat.not_lt.mpr lower]
        have value : next.val = remaining.val - 1 := by
          dsimp only [next]
          simp only [UScalar.val, BitVec.toNat_ofNat]
          apply Nat.mod_eq_of_lt
          have bound := remaining.hmax
          omega
        have recursive : ∀ slot,
            storage.Map.get_base_loop hashK eqQ borrow before key table slots hash slot next entries =
              storage.Map.get_base_loop hashK eqQ borrow after key table slots hash slot next entries :=
          ih next.val (by omega) next rfl
        simp only [Aeneas.Std.bind_assoc, lift, bind_ok]
        apply congrArg (fun f => Aeneas.Std.bind _ f)
        funext entry
        by_cases empty : entry = 0#u64
        · simp only [empty, ↓reduceIte, bind_ok]
        · simp only [empty, ↓reduceIte, Aeneas.Std.bind_assoc, lift, bind_ok]
          apply congrArg (fun f => Aeneas.Std.bind _ f)
          funext shifted
          apply congrArg (fun f => Aeneas.Std.bind _ f)
          funext choice
          cases choice with
          | inr found => rfl
          | inl miss =>
            simp only [Aeneas.Std.bind_assoc, bind_ok]
            apply congrArg (fun f => Aeneas.Std.bind _ f)
            funext successor
            apply congrArg (fun f => Aeneas.Std.bind _ f)
            funext mask
            simp only [sub, bind_ok]
            exact recursive _
      · simp only [positive, ↓reduceIte]
  exact aux remaining.val remaining rfl slot

/-- Frozen lookup is independent of the mutable overlay fields. -/
theorem map_base_frame {K V Q : Type} (hashK : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stableK : storage.StableHash K)
    (hashQ : core.hash.Hash Q) (eqQ : core.cmp.Eq Q)
    (stableQ : storage.StableHash Q) (borrow : core.borrow.Borrow K Q)
    (before after : storage.Map K V) (key : Q) (flat : after.flat = before.flat) :
    storage.Map.get_base hashK eqK stableK hashQ eqQ stableQ borrow after key =
      storage.Map.get_base hashK eqK stableK hashQ eqQ stableQ borrow before key := by
  unfold storage.Map.get_base
  rw [flat]
  cases hf : before.flat with
  | none => simp only [hf, core.option.Option.as_ref, bind_ok]
  | some table =>
    simp only [hf, core.option.Option.as_ref, bind_ok, lift]
    cases hl : (alloc.sync.Arc.deref table).lookup with
    | Dense index => rfl
    | Hash slots =>
      apply congrArg (fun f => Aeneas.Std.bind _ f)
      funext hash
      apply congrArg (fun f => Aeneas.Std.bind _ f)
      funext slot
      rw [map_probe_frame hashK eqQ borrow after before]

/-- Insertion changes the private binding and removal marker, preserving the
immutable table even when a transaction records an undo entry. -/
theorem overlay_insert_fields {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K) (clone : core.clone.Clone K)
    (heq : Model.EqSpec eqK) {before after : storage.Map K V} {key value}
    (call : storage.Map.insert hash eqK stable clone before key value = ok after) :
    after.flat = before.flat ∧ after.local.contents = before.local.contents.put key value ∧
      (∀ query, query ≠ key → after.removed.map.contents.lookup query =
        before.removed.map.contents.lookup query) ∧
      (after.flat = none ∨ after.removed.map.contents.lookup key = none) := by
  classical
  unfold storage.Map.insert at call
  obtain ⟨choice, hc, call⟩ := bind_eq_ok call
  cases choice with
  | inr result =>
    cases Result.ok_injective call
    cases hf : before.flat with
    | some table => simp [hf, core.option.Option.is_none] at hc
    | none =>
      cases hu : before.undo with
      | some undo => simp [hf, hu, core.option.Option.is_none] at hc
      | none =>
        simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte] at hc
        obtain ⟨⟨old, privateMap⟩, hi, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact ⟨rfl, map_insert_contents heq hi, fun _ _ => rfl, Or.inl rfl⟩
  | inl ignored =>
    obtain ⟨length, _, call⟩ := bind_eq_ok call
    obtain ⟨undo, _, call⟩ := bind_eq_ok call
    obtain ⟨undoKey, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨removed, markers⟩, hr, call⟩ := bind_eq_ok call
    obtain ⟨⟨old, privateMap⟩, hi, call⟩ := bind_eq_ok call
    unfold std.collections.hash.set.HashSet.remove at hr
    obtain ⟨⟨oldMarker, markerMap⟩, hremove, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    have markerOther : ∀ query, query ≠ key →
        markerMap.contents.lookup query = before.removed.map.contents.lookup query := by
      intro query different
      have spec := Model.map_remove_other_spec eqK hash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher heq
        before.removed.map key query different
      change std.collections.hash.map.HashMap.remove eqK hash _
        ⟨fun k => ok k⟩ hash eqK before.removed.map key = _ at hremove
      rw [hremove, WP.spec_ok] at spec
      exact spec
    have markerAbsent : markerMap.contents.lookup key = none := by
      have spec := Model.map_remove_spec eqK hash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher heq before.removed.map key
      rw [show core.borrow.Borrow.Blanket K = ⟨fun k => ok k⟩ from rfl] at hremove
      rw [hremove, WP.spec_ok] at spec
      exact spec.2
    cases undoKey with
    | none =>
      cases Result.ok_injective call
      exact ⟨rfl, map_insert_contents heq hi, markerOther, Or.inr markerAbsent⟩
    | some undoKey =>
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, map_insert_contents heq hi, markerOther, Or.inr markerAbsent⟩

/-- Executable lookup consults the private overlay before the immutable table. -/
theorem overlay_get_eq {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K) (heq : Model.EqSpec eqK)
    (self : storage.Map K V) (key : K) :
    storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) self key =
      match self.local.contents.lookup key with
      | some value => ok (some value)
      | none => if self.flat.isNone || (self.removed.map.contents.lookup key).isSome then ok none
          else storage.Map.get_base hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) self key := by
  classical
  unfold storage.Map.get
  rw [map_get_lookup heq]
  simp only [bind_ok]
  cases found : self.local.contents.lookup key with
  | some value => rfl
  | none =>
    simp only [core.option.Option.is_none]
    by_cases flat : self.flat.isNone = true
    · simp [flat]
    · simp only [flat, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      unfold std.collections.hash.set.HashSet.contains
      rw [show core.borrow.Borrow.Blanket K = ⟨fun k => ok k⟩ from rfl,
        Model.search_identity eqK heq]
      simp only [bind_ok, Model.FiniteMap.lookup, Option.isSome_map]

/-- A successful overlay insertion changes exactly the requested logical binding.
This contract includes frozen hash/dense bases and transactional overlays. -/
theorem overlay_insert_get {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K) (clone : core.clone.Clone K)
    (heq : Model.EqSpec eqK) {before after : storage.Map K V} {key value}
    (call : storage.Map.insert hash eqK stable clone before key value = ok after) (query : K) :
    storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) after query =
      if query = key then ok (some value) else
        storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before query := by
  classical
  obtain ⟨flat, localContents, markers, _⟩ := overlay_insert_fields hash eqK stable clone heq call
  rw [overlay_get_eq hash eqK stable heq, localContents]
  by_cases same : query = key
  · subst query
    simp only [Model.FiniteMap.lookup_put_same, ↓reduceIte]
  · rw [if_neg same, Model.FiniteMap.lookup_put_other _ _ _ _ same,
      overlay_get_eq hash eqK stable heq]
    cases found : before.local.contents.lookup query with
    | some value => rfl
    | none =>
      rw [flat, markers query same]
      rw [map_base_frame hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before after query flat]

/-- Lawful cloning preserves the frozen table and both overlay lookup maps. -/
theorem overlay_clone_fields {K V : Type} (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    {before after : storage.Map K V}
    (call : storage.Map.Insts.CoreCloneClone.clone ck cv before = ok after) :
    after.flat = before.flat ∧ after.local.contents = before.local.contents ∧
      after.removed.map.contents = before.removed.map.contents := by
  unfold storage.Map.Insts.CoreCloneClone.clone at call
  obtain ⟨flat, hf, call⟩ := bind_eq_ok call
  obtain ⟨privateMap, hm, call⟩ := bind_eq_ok call
  obtain ⟨markers, hs, call⟩ := bind_eq_ok call
  obtain ⟨undo, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨?_, map_clone_contents hk hv hm, ?_⟩
  · cases hflat : before.flat <;>
      simpa [core.option.Option.Insts.CoreCloneClone.clone, core.clone.CloneArc,
        alloc.sync.Arc.clone, hflat] using hf.symm
  · unfold std.collections.hash.set.HashSet.Insts.CoreCloneClone.clone at hs
    obtain ⟨markerMap, hmap, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    exact map_clone_contents hk (by intro v; rfl) hmap

/-- Lookup depends only on the frozen table and the logical private maps. -/
theorem overlay_get_frame {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K) (heq : Model.EqSpec eqK)
    {before after : storage.Map K V} (flat : after.flat = before.flat)
    (privateMap : after.local.contents = before.local.contents)
    (markers : after.removed.map.contents = before.removed.map.contents) (query : K) :
    storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) after query =
      storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before query := by
  rw [overlay_get_eq hash eqK stable heq, overlay_get_eq hash eqK stable heq, privateMap]
  cases before.local.contents.lookup query with
  | some value => rfl
  | none =>
    rw [flat, markers,
      map_base_frame hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before after query flat]

/-- Copy-on-write storage maps preserve all lookups and commit the supplied replacement. -/
theorem copy_on_write_overlay {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K) (heq : Model.EqSpec eqK)
    (ck : core.clone.Clone K) (cv : core.clone.Clone V)
    (hk : ∀ k, ck.clone k = ok k) (hv : ∀ v, cv.clone v = ok v)
    {before value : storage.Map K V} {back}
    (call : env.copy_on_write (storage.Map.Insts.CoreCloneClone ck cv) before = ok (value, back)) :
    (∀ query, storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) value query =
      storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before query) ∧
      ∀ replacement, back replacement = replacement := by
  obtain ⟨same | cloned, commit⟩ := copy_on_write_spec call
  · exact ⟨fun _ => congrArg (fun m => storage.Map.get hash eqK stable hash eqK stable
      (core.borrow.Borrow.Blanket K) m _) same, commit⟩
  · obtain ⟨flat, privateMap, markers⟩ := overlay_clone_fields ck cv hk hv cloned
    exact ⟨overlay_get_frame hash eqK stable heq flat privateMap markers, commit⟩

/-- A default storage map has no logical bindings. -/
theorem overlay_default_get {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K) (heq : Model.EqSpec eqK)
    {map : storage.Map K V}
    (call : storage.Map.Insts.CoreDefaultDefault.default K V = ok map) (key : K) :
    storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) map key = ok none := by
  simp only [storage.Map.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok] at call
  cases Result.ok_injective call
  rw [overlay_get_eq hash eqK stable heq]
  simp [Model.FiniteMap.lookup, Model.FiniteMap.empty]

/-- Removing a hash-map key erases precisely that binding. -/
theorem map_remove_lookup {K V : Type} (hash : core.hash.Hash K) (eqK : core.cmp.Eq K)
    (heq : Model.EqSpec eqK) {before after : std.collections.hash.map.HashMap K V
      rustc_hash.FxBuildHasher alloc.alloc.Global} {key old}
    (call : std.collections.hash.map.HashMap.remove eqK hash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket K)
      hash eqK before key = ok (old, after)) (query : K) :
    after.contents.lookup query = if query = key then none else before.contents.lookup query := by
  by_cases same : query = key
  · have spec := Model.map_remove_spec eqK hash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher heq before key
    erw [call, WP.spec_ok] at spec
    simpa only [same, ↓reduceIte] using spec.2
  · have spec := Model.map_remove_other_spec eqK hash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher heq before key query same
    erw [call, WP.spec_ok] at spec
    simpa only [same, ↓reduceIte, WP.uncurry'] using spec

/-- Removing an overlay binding preserves every unrelated operational lookup. -/
theorem overlay_remove_get {K V : Type} (hash : core.hash.Hash K)
    (eqK : core.cmp.Eq K) (stable : storage.StableHash K) (clone : core.clone.Clone K)
    (heq : Model.EqSpec eqK) (hk : ∀ k, clone.clone k = ok k)
    {before after : storage.Map K V} {key answer}
    (call : storage.Map.remove hash eqK stable clone before key = ok (answer, after)) (query : K) :
    storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) after query =
      if query = key then ok none else
        storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before query := by
  have finish {after : storage.Map K V}
      (flat : after.flat = before.flat)
      (privateMap : ∀ q, after.local.contents.lookup q =
        if q = key then none else before.local.contents.lookup q)
      (markers : ∀ q, q ≠ key → after.removed.map.contents.lookup q =
        before.removed.map.contents.lookup q)
      (absent : after.flat = none ∨ after.removed.map.contents.lookup key = some () ∨
        storage.Map.get_base hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before key = ok none) :
      storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) after query =
        if query = key then ok none else
          storage.Map.get hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before query := by
    rw [overlay_get_eq hash eqK stable heq, privateMap]
    by_cases same : query = key
    · subst query
      simp only [ite_true]
      rcases absent with flat | marker | missing
      · simp [flat]
      · simp [marker]
      · rw [map_base_frame hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K)
          before after key flat, missing]
        split <;> rfl
    · rw [if_neg same, if_neg same, overlay_get_eq hash eqK stable heq]
      cases before.local.contents.lookup query with
      | some value => rfl
      | none =>
        rw [flat, markers query same,
          map_base_frame hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K)
            before after query flat]
  unfold storage.Map.remove at call
  obtain ⟨choice, hc, call⟩ := bind_eq_ok call
  cases choice with
  | inr result =>
    cases Result.ok_injective call
    cases hf : before.flat with
    | some table => simp [hf, core.option.Option.is_none] at hc
    | none =>
      cases hu : before.undo with
      | some undo => simp [hf, hu, core.option.Option.is_none] at hc
      | none =>
        simp only [hf, hu, core.option.Option.is_none, Option.isNone, ↓reduceIte] at hc
        obtain ⟨⟨old, privateMap⟩, removal, hc⟩ := bind_eq_ok hc
        cases Result.ok_injective hc
        exact finish hf.symm (map_remove_lookup hash eqK heq removal)
          (fun _ _ => rfl) (.inl rfl)
  | inl ignored =>
    obtain ⟨present, lookup, call⟩ := bind_eq_ok call
    unfold storage.Map.contains_key at lookup
    obtain ⟨found, getCall, presentEq⟩ := bind_eq_ok lookup
    cases present with
    | false =>
      cases Result.ok_injective call
      by_cases same : query = key
      · subst query
        rw [if_pos rfl, getCall]
        cases found <;> simp_all [core.option.Option.is_some]
      · simp [same]
    | true =>
      obtain ⟨removed, _, call⟩ := bind_eq_ok call
      obtain ⟨baseValue, baseLookup, call⟩ := bind_eq_ok call
      obtain ⟨markers, markerCall, call⟩ := bind_eq_ok call
      have markerFields :
          (∀ q, q ≠ key → markers.map.contents.lookup q = before.removed.map.contents.lookup q) ∧
          (markers.map.contents.lookup key = some () ∨ baseValue = none) := by
        cases baseValue with
        | none =>
          simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte] at markerCall
          cases Result.ok_injective markerCall
          exact ⟨fun _ _ => rfl, .inr rfl⟩
        | some value =>
          simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte, hk, bind_ok,
            std.collections.hash.set.HashSet.insert, Aeneas.Std.bind_assoc] at markerCall
          obtain ⟨⟨old, map⟩, insertion, commitCall⟩ := bind_eq_ok markerCall
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at commitCall
          simp only [bind_ok] at commitCall
          cases Result.ok_injective commitCall
          have contents := map_insert_contents heq insertion
          refine ⟨?_, .inl ?_⟩
          · intro q different; rw [contents, Model.FiniteMap.lookup_put_other _ _ _ _ different]
          · rw [contents, Model.FiniteMap.lookup_put_same]
      obtain ⟨⟨old, privateMap⟩, removal, call⟩ := bind_eq_ok call
      obtain ⟨length, _, call⟩ := bind_eq_ok call
      have absent : markers.map.contents.lookup key = some () ∨
          storage.Map.get_base hash eqK stable hash eqK stable (core.borrow.Borrow.Blanket K) before key = ok none := by
        rcases markerFields.2 with marker | missing
        · exact .inl marker
        · exact .inr (by simpa only [missing] using baseLookup)
      cases hu : before.undo with
      | none =>
        simp only [hu] at call
        cases Result.ok_injective call
        exact finish rfl (map_remove_lookup hash eqK heq removal) markerFields.1 (.inr absent)
      | some undo =>
        simp only [hu, hk, bind_ok] at call
        obtain ⟨entries, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact finish rfl (map_remove_lookup hash eqK heq removal) markerFields.1 (.inr absent)

end Kernel.Proof.Terms
