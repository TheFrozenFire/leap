import Proof.Nbe.CongruenceFootprint
import Proof.Nbe.SpineFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The engine retained by either congruence-spine loop exit. -/
def congruentLoopEngine : Sum (core.result.Result Bool nbe.Failure × nbe.Engine × U32) (nbe.Engine × U32) → nbe.Engine
  | .inl p => p.2.1
  | .inr p => p.1

/-- Structural spine comparison preserves the common prefix of its remaining eliminations. -/
def CongruentLoopFootprint (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  ∀ self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 out,
    Proof.Core.congruent_step_loop fs self x y budget h sx h1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 = ok out →
    ∀ G Δ xs ys o, Inv W G Δ names self → Reads (Rd.ofEngine names self) .spine sx2 xs →
      Reads (Rd.ofEngine names self) .spine sy2 ys → xs.length = ys.length →
      CElim.BelowAll Δ.depth xs → CElim.BelowAll Δ.depth ys →
      UsableBy o (G.handles.spine sx2) → UsableBy o (G.handles.spine sy2) → o.Allows Δ →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) →
      CElim.LocalPrefixAll W n xs → CElim.LocalPrefixAll W n ys →
      LocalFootprint n self (congruentLoopEngine out) ∧
        StorePrefixInv W (Rd.ofEngine names (congruentLoopEngine out))

/-- Structural comparison bounds each argument comparison and recursive spine traversal. -/
theorem congruent_step_loop_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (compare : CongruentFootprintContract W names (Proof.Core.congruent fs))
    (loop : CongruentLoopFootprint W names fs) :
    CongruentLoopFootprint W names (Proof.Core.body fs) := by
  intro self x y budget rh sx rh1 sy sx1 sy1 sx2 sy2 e1 s s1 e2 out h
    G Δ xs ys o hi hx hy hlen hbX hbY huX huY ho n prefixes withinX withinY
  dsimp only [Proof.Core.congruent_step_loop, Proof.Core.body] at h
  split at h
  · rename_i hne
    have hne : sx2 ≠ sy2 := by simpa only [bne_iff_ne] using hne
    obtain ⟨hnX, hnY⟩ := spine_ne_zero_of_ne hx hy hlen hne
    obtain ⟨ix, hix, h⟩ := bind_eq_ok h
    obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h⟩ := bind_eq_ok h
    obtain ⟨ny, hny, h⟩ := bind_eq_ok h
    have hixVal : ix.val = sx2.val := by
      simp only [lift, Result.ok.injEq] at hix
      rw [← hix, U32.cast_Usize_val_eq]
    have hiyVal : iy.val = sy2.val := by
      simp only [lift, Result.ok.injEq] at hiy
      rw [← hiy, U32.cast_Usize_val_eq]
    have hnx' := vec_index hnx
    have hny' := vec_index hny
    rw [hixVal] at hnx'
    rw [hiyVal] at hny'
    obtain ⟨px, cx, rfl, hpx, hcx⟩ := hx.spine_node hnX hnx'
    obtain ⟨py, cy, rfl, hpy, hcy⟩ := hy.spine_node hnY hny'
    obtain ⟨hbpx, hbcx⟩ := (CElim.belowAll_append _ _ _).mp hbX
    obtain ⟨hbpy, hbcy⟩ := (CElim.belowAll_append _ _ _).mp hbY
    obtain ⟨withinPX, withinCX⟩ := CElim.localPrefixAll_append_iff.mp withinX
    obtain ⟨withinPY, withinCY⟩ := CElim.localPrefixAll_append_iff.mp withinY
    have hplen : px.length = py.length := by simpa using hlen
    obtain ⟨hprevX, huPrevX, hargX⟩ := hi.handles.spines sx2 nx hnX hnx'
    obtain ⟨hprevY, huPrevY, hargY⟩ := hi.handles.spines sy2 ny hnY hny'
    have finish : ∀ en budget1 G1 Δ1,
        GhostExtends G G1 (Rd.ofEngine names self) → FrameGrows Δ Δ1 → Inv W G1 Δ1 names en →
        EngineExtends G G1 (Rd.ofEngine names self) (Rd.ofEngine names en) →
        LocalFootprint n self en → StorePrefixInv W (Rd.ofEngine names en) →
        Proof.Core.congruent_step_loop fs en x y budget1 rh sx rh1 sy sx1 sy1 nx.prev ny.prev e1 s s1 e2 = ok out →
        LocalFootprint n self (congruentLoopEngine out) ∧
          StorePrefixInv W (Rd.ofEngine names (congruentLoopEngine out)) := by
      intro en budget1 G1 Δ1 hg1 hf1 hi1 hs1 foot prefixes1 hloop
      obtain ⟨nxprev, hnxprev⟩ := Option.isSome_iff_exists.mp hprevX
      obtain ⟨nyprev, hnyprev⟩ := Option.isSome_iff_exists.mp hprevY
      obtain ⟨foot2, prefixes2⟩ := loop en x y budget1 rh sx rh1 sy sx1 sy1 nx.prev ny.prev e1 s s1 e2 out hloop
        G1 Δ1 px py o hi1 (hpx.mono hs1.toStoreExtends) (hpy.mono hs1.toStoreExtends) hplen
        (hf1.depth ▸ hbpx) (hf1.depth ▸ hbpy)
        (by rw [hg1.spines _ _ hnxprev]; exact huPrevX.trans huX)
        (by rw [hg1.spines _ _ hnyprev]; exact huPrevY.trans huY) (hf1.allows ho)
        n prefixes1 withinPX withinPY
      exact ⟨foot.trans foot2, prefixes2⟩
    cases hex : nx.elim with
    | App ax =>
      rw [hex] at hcx
      cases hcx with
      | app ha =>
        cases hey : ny.elim with
        | Proj n i =>
          repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨.refl _ _, prefixes⟩
        | App ay =>
          rw [hey] at hcy
          cases hcy with
          | app hb =>
            repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
            obtain ⟨⟨result, en1, budget1⟩, hcompare, h⟩ := bind_eq_ok h
            have huax := (hargX ax hex).2.trans huX
            have huay := (hargY ay hey).2.trans huY
            obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, _⟩ :=
              ih.congruent self ax ay budget _ hcompare G Δ _ _ hi ha hb
                hbcx.1 hbcy.1 (huax _ ho) (huay _ ho)
            obtain ⟨foot, prefixes1⟩ := compare self ax ay budget _ hcompare G Δ _ _ hi ha hb
              hbcx.1 hbcy.1 (huax _ ho) (huay _ ho) n prefixes withinCX.1 withinCY.1
            cases result with
            | Err err =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
              cases Result.ok_injective h
              exact ⟨foot, prefixes1⟩
            | Ok same =>
              repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
              split at h
              · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                exact finish en1 budget1 G1 Δ1 hg1 hf1 hi1 hs1 foot prefixes1 h
              · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                cases Result.ok_injective h
                exact ⟨foot, prefixes1⟩
    | Proj n' i =>
      rw [hex] at hcx
      cases hcx
      cases hey : ny.elim with
      | App ay =>
        repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨.refl _ _, prefixes⟩
      | Proj m j =>
        rw [hey] at hcy
        cases hcy
        repeat' (first | dsimp! at h | simp only [hex, hey, bind_ok, Aeneas.Std.bind_assoc] at h)
        obtain ⟨same, _, h⟩ := bind_eq_ok h
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        split at h
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          exact finish self budget G Δ (.refl _ _) (.refl _) hi (.refl _) (.refl _ _) prefixes h
        · repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          cases Result.ok_injective h
          exact ⟨.refl _ _, prefixes⟩
  · cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes⟩

end Kernel.Proof.Nbe
