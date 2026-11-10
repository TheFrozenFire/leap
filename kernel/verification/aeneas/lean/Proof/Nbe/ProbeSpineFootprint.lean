import Proof.Nbe.SpineDispatchFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxSynthPendingDepth 256
set_option synthInstance.maxSize 1000000000000000
set_option maxHeartbeats 3000000

/-- The engine returned by a probing spine-comparison loop. -/
def probeSpinesEngine : Sum (Bool × nbe.Engine) (core.result.Result Bool nbe.Failure × nbe.Engine) → nbe.Engine
  | .inl p => p.2
  | .inr p => p.2

/-- Probing comparison bounds its state by every retained pair, including undecided exits. -/
def ProbeSpinesLoopFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.iter.adapters.rev.Rev (core.slice.iter.Iter SpinePair) → nbe.Engine → nbe.V → nbe.V →
      U32 → U32 → U64 → SpinePairs → U32 → U32 → Bool → Slice SpinePair → env.Environment →
      Slice expr_ast.Node → Slice scope_backend.Meta → env.Environment →
      Result (Sum (Bool × nbe.Engine) (core.result.Result Bool nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 out,
    f iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 = ok out →
    ∀ G Δ codes key o, Inv W G Δ names self → key Δ.depth → o.Allows Δ →
      ElimPairsIn (Rd.ofEngine names self) G key o (iter.iter.slice.val.drop iter.iter.i).reverse codes →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → ElimPairsPrefix W n codes →
      LocalFootprint n self (probeSpinesEngine out) ∧
        StorePrefixInv W (Rd.ofEngine names (probeSpinesEngine out))

/-- Probe controls and every retained-pair conversion preserve the common local prefix. -/
theorem probe_spines_loop1_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs))
    (loop : ProbeSpinesLoopFootprint W names (Proof.Core.probe_spines_loop1 fs)) :
    ProbeSpinesLoopFootprint W names (Proof.Core.probe_spines_loop1 (Proof.Core.body fs)) := by
  intro iter self x y sx sy ignored pairs sx1 sy1 decided slice env nodes metadata env1 out call
    G Δ codes key o inv hk ho reads n prefixes within
  dsimp only [Proof.Core.probe_spines_loop1, Proof.Core.body] at call
  obtain ⟨⟨next, iter'⟩, stepped, call⟩ := bind_eq_ok call
  have remaining := reverse_next_remaining stepped
  cases next with
  | none =>
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  | some pair =>
    rw [remaining] at reads
    cases reads with
    | @cons pair code ps tail head tailReads =>
      obtain ⟨pos, ex, ey⟩ := pair
      obtain ⟨cx, cy⟩ := code
      obtain ⟨hcx, hcy, bcx, bcy, ux, uy⟩ := head
      have headPrefix := within (cx, cy) (by simp)
      have tailPrefix : ElimPairsPrefix W n tail := fun p hp => within p (by simp [hp])
      have recurse : ∀ en G1 Δ1 decided1, GhostExtends G G1 (Rd.ofEngine names self) →
          FrameGrows Δ Δ1 → Inv W G1 Δ1 names en →
          EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en) →
          LocalFootprint n self en → StorePrefixInv W (Rd.ofEngine names en) →
          Proof.Core.probe_spines_loop1 fs iter' en x y sx sy ignored pairs sx1 sy1 decided1 slice env nodes metadata env1 = ok out →
          LocalFootprint n self (probeSpinesEngine out) ∧
            StorePrefixInv W (Rd.ofEngine names (probeSpinesEngine out)) := by
        intro en G1 Δ1 decided1 ghost frame inv1 growth foot prefixes1 called
        obtain ⟨foot2, prefixes2⟩ := loop iter' en x y sx sy ignored pairs sx1 sy1 decided1 slice env nodes metadata env1 out called
          G1 Δ1 tail key o inv1 (frame.depth ▸ hk) (frame.allows ho)
          (ElimPairsIn.grow tailReads growth.toStoreExtends ghost) n prefixes1 tailPrefix
        cases out <;> exact ⟨foot.trans foot2, prefixes2⟩
      cases ex with
      | App ax =>
        cases hcx with
        | app ha =>
          cases ey with
          | Proj m i =>
            repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            cases Result.ok_injective call
            exact ⟨.refl _ _, prefixes⟩
          | App ay =>
            cases hcy with
            | app hb =>
              repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
              obtain ⟨⟨r, en⟩, compared, call⟩ := bind_eq_ok call
              have inv0 := inv.probeControls (some nbe.PROBE_BUDGET) false
              obtain ⟨foot, prefixes1⟩ := conv _ ax ay _ compared G Δ _ _ inv0 ha hb
                (bcx _ hk).1 (bcy _ hk).1 (ux ax rfl _ ho) (uy ay rfl _ ho) n prefixes
                headPrefix.1.1 headPrefix.2.1
              obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := ih.conv _ ax ay _ compared G Δ _ _ inv0 ha hb
                (bcx _ hk).1 (bcy _ hk).1 (ux ax rfl _ ho) (uy ay rfl _ ho)
              simp only [core.mem.take, Bool.Insts.CoreDefaultDefault, core.default.DefaultBool.default, bind_ok] at call
              split at call
              · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                exact recurse _ G1 Δ1 false ghost1 frame1 (inv1.probeStatus none en.exhausted false) growth1 foot prefixes1 call
              · cases r with
                | Err err =>
                  repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                  cases Result.ok_injective call
                  exact ⟨foot, prefixes1⟩
                | Ok same =>
                  cases same
                  · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                    split at call
                    · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                      exact recurse _ G1 Δ1 false ghost1 frame1 (inv1.probeStatus none false false) growth1 foot prefixes1 call
                    · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                      cases Result.ok_injective call
                      exact ⟨foot, prefixes1⟩
                  · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
                    exact recurse _ G1 Δ1 decided ghost1 frame1 (inv1.probeStatus none false false) growth1 foot prefixes1 call
      | Proj m i =>
        cases hcx
        cases ey with
        | App ay =>
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          cases Result.ok_injective call
          exact ⟨.refl _ _, prefixes⟩
        | Proj k j =>
          cases hcy
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
          split at call
          · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            exact recurse self G Δ decided (.refl _ _) (.refl _) inv (.refl _) (.refl _ _) prefixes call
          · repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
            cases Result.ok_injective call
            exact ⟨.refl _ _, prefixes⟩

/-- Probing-spine footprint clauses persist at limits of approximation chains. -/
theorem probeSpinesLoopFootprint_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    Lean.Order.admissible (fun fs => ProbeSpinesLoopFootprint W names (Proof.Core.probe_spines_loop1 fs)) := by
  exact Proof.Core.probe_spines_loop1.admissible (ProbeSpinesLoopFootprint W names)
    (by unfold ProbeSpinesLoopFootprint; admissible_ok_imp)

/-- Iterating the collected comparison pairs preserves their source-spine prefix. -/
theorem probeSpineTail_footprint {W names fs self G Δ x y sx sy mask ch ex ey o out env0 n} {key : Nat → Prop}
    (loop : ProbeSpinesLoopFootprint W names (Proof.Core.probe_spines_loop1 fs)) (inv : Inv W G Δ names self)
    (hmask : IgnorableMask W G.locals ch mask)
    (hx : Reads (Rd.ofEngine names self) .spine sx ex)
    (hy : Reads (Rd.ofEngine names self) .spine sy ey) (hlen : ex.length = ey.length)
    (hbx : ∀ k, key k → CElim.BelowAll k ex) (hby : ∀ k, key k → CElim.BelowAll k ey)
    (hux : UsableBy o (G.handles.spine sx)) (huy : UsableBy o (G.handles.spine sy))
    (hk : key Δ.depth) (ho : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (withinX : CElim.LocalPrefixAll W n ex) (withinY : CElim.LocalPrefixAll W n ey)
    (call : probeSpineTail fs self x y sx sy mask env0 = ok out) :
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) := by
  unfold probeSpineTail at call
  simp only [smallvec.SmallVec.new, alloc.vec.Vec.new, bind_ok] at call
  obtain ⟨⟨pairs, sx1, sy1⟩, collected, call⟩ := bind_eq_ok call
  obtain ⟨codes, reads, within⟩ := probe_spines_collect_prefix inv hmask sx sy _ ex ey [] _ collected hx hy hlen
    hbx hby hux huy (.nil) (fun _ _ _ _ _ hs _ => hs) withinX withinY (by intro p hp; cases hp)
  simp only [smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.deref, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok] at call
  repeat' (first | dsimp! at call | simp only [bind_ok, Aeneas.Std.bind_assoc] at call)
  obtain ⟨result, compared, call⟩ := bind_eq_ok call
  have bound := loop _ self x y sx sy mask pairs sx1 sy1 true _ env0 self.nodes self.meta self.env result compared
    G Δ codes key o inv hk ho (by simpa only [List.drop_zero, alloc.vec.Vec.val] using reads)
    n prefixes within
  cases result with
  | inl p =>
    obtain ⟨verdict, en⟩ := p
    dsimp! at call
    cases Result.ok_injective call
    exact bound
  | inr p =>
    dsimp! at call
    cases Result.ok_injective call
    exact bound

/-- Spine conversion bounds signature scanning and every retained argument comparison. -/
theorem probe_spines_dispatch_footprint {W names fs} (ih : CoreSpec W names fs)
    (signature : SignatureFootprintContract W names (Proof.Core.signature fs))
    (loop : ProbeSpinesLoopFootprint W names (Proof.Core.probe_spines_loop1 fs)) :
    Scalar2FootprintContract W names (probeSpinesDispatch fs) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold probeSpinesDispatch at call
  obtain ⟨view, viewed, call⟩ := bind_eq_ok call
  cases Result.ok_injective viewed
  obtain ⟨⟨rh, sx⟩, spineX, call⟩ := bind_eq_ok call
  obtain ⟨⟨rh', sy⟩, spineY, call⟩ := bind_eq_ok call
  have runtimeX := view_spine_value spineX
  have runtimeY := view_spine_value spineY
  obtain ⟨ch, ex, rfl, headX, readsX⟩ := neutral_of_runtime hx runtimeX
  obtain ⟨ch', ey, rfl, headY, readsY⟩ := neutral_of_runtime hy runtimeY
  obtain ⟨lx, lenX, call⟩ := bind_eq_ok call
  obtain ⟨ly, lenY, call⟩ := bind_eq_ok call
  have lengthX := spine_len_spec inv.store.spines readsX lenX
  have lengthY := spine_len_spec inv.store.spines readsY lenY
  split at call
  · cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes⟩
  · rename_i sameLength
    have hlen : ex.length = ey.length := by
      have eq : lx.val = ly.val := by simpa using sameLength
      omega
    rw [runtimeX, bind_ok] at call
    obtain ⟨⟨en, mask⟩, maskCall, call⟩ := bind_eq_ok call
    have foot := spineMask_footprint signature inv maskCall n
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := spineMask_spec ih inv headX maskCall
    obtain ⟨existsX, originX⟩ := neutral_spine_origins inv hx runtimeX
    obtain ⟨existsY, originY⟩ := neutral_spine_origins inv hy runtimeY
    obtain ⟨nx, nodeX⟩ := Option.isSome_iff_exists.mp existsX
    obtain ⟨ny, nodeY⟩ := Option.isSome_iff_exists.mp existsY
    obtain ⟨foot2, prefixes2⟩ := probeSpineTail_footprint loop inv1 (result1 mask rfl)
      (readsX.mono growth1) (readsY.mono growth1) hlen
      (key := fun k => (CVal.neutral ch ex).Below k ∧ (CVal.neutral ch' ey).Below k)
      (o := G.pairOrigin x y)
      (fun _ hk => hk.1.2) (fun _ hk => hk.2.2)
      (by rw [ghost1.spines _ _ nodeX]; exact originX.trans (.join_left _ _))
      (by rw [ghost1.spines _ _ nodeY]; exact originY.trans (.join_right ux uy))
      (frame1.depth ▸ And.intro ba bb) (frame1.allows (LocalOrigin.join_allows ux uy))
      inv1.prefixes withinA.2 withinB.2 call
    exact ⟨foot.trans foot2, prefixes2⟩

/-- An active outer probe uses ordinary spine comparison; a fresh probe bounds its own traversal. -/
theorem probe_spines_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (signature : SignatureFootprintContract W names (Proof.Core.signature fs))
    (loop : ProbeSpinesLoopFootprint W names (Proof.Core.probe_spines_loop1 fs))
    (spines : Scalar2FootprintContract W names (Proof.Core.conv_spines fs)) :
    Scalar2FootprintContract W names (Proof.Core.probe_spines (Proof.Core.body fs)) := by
  intro self x y out call
  rw [probe_spines_body_eq] at call
  unfold probeSpinesEntry at call
  split at call
  · exact spines self x y out call
  · exact probe_spines_dispatch_footprint ih signature loop self x y out call

end Kernel.Proof.Nbe
