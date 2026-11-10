import Proof.Nbe.ConversionEffects
import Proof.Nbe.NeedsBC
import Proof.Nbe.UnorderedCacheReplayBC

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Budgeted congruence replays known equalities, tests closure identity and
 records the recursive structural comparison's verdict. -/
theorem congruent_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hSame : NeedsBC.SameClosureSpec W names)
    (hRecord : NeedsBC.RecordCongruenceSpec W names) :
    Contract.congruent W names (Proof.Core.body fs) := by
  intro self x y budget out h G Δ a b hi hx hy hba hbb hux huy
  dsimp only [Proof.Core.congruent, Proof.Core.body] at h
  simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok] at h
  split at h
  · rename_i heq
    have hxy : x = y := of_decide_eq_true heq
    subst y
    cases Result.ok_injective h
    rw [Reads.functional hx hy]
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr _ => by cases hr; exact fun _ _ _ _ _ => .inl (.congConv .convRefl)⟩
  · split at h
    · cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
        fun _ hr ht => by cases hr; cases ht⟩
    · obtain ⟨budget1, hbudget, h⟩ := bind_eq_ok h
      obtain ⟨lt, hlt, h⟩ := bind_eq_ok h
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      have hk : NeedsBC.PairKey key x y := by
        split at hkey
        · exact Or.inl (pack_val hkey)
        · exact Or.inr (pack_val hkey)
      obtain ⟨eager, heager, h⟩ := bind_eq_ok h
      obtain ⟨tab, htab, h⟩ := bind_eq_ok h
      obtain ⟨hit, hhit, h⟩ := bind_eq_ok h
      split at h
      · rename_i hsome
        cases Result.ok_injective h
        have hconv := NeedsBC.equalCacheReplay_spec W names self x y eager key tab hit htab hhit hsome hk G Δ a b hi hx hy hux huy
        exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
          fun _ hr _ => by cases hr; intro Δ' hc ho hp hs; exact (hconv Δ' hc ho hp hs).imp Derives.congConv Derives.congConv⟩
      · obtain ⟨⟨same, en1⟩, hsame, h⟩ := bind_eq_ok h
        obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ :=
          hSame self x y _ hsame G Δ a b hi hx hy hba hbb hux huy
        cases same with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => by cases hr⟩
        | Ok same =>
          repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
          split at h
          · rename_i hsameTrue
            cases Result.ok_injective h
            refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr _ => ?_⟩
            cases hr
            intro Δ' hc ho hp hs
            exact (hq1 same rfl hsameTrue Δ' hc ho hp hs).imp Derives.congConv Derives.congConv
          · obtain ⟨tab1, htab1, h⟩ := bind_eq_ok h
            obtain ⟨hit1, hhit1, h⟩ := bind_eq_ok h
            split at h
            · cases Result.ok_injective h
              exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr ht => by cases hr; contradiction⟩
            · obtain ⟨⟨result, en2, budget2⟩, hstep, h⟩ := bind_eq_ok h
              obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ :=
                ih.congruent_step en1 x y budget1 _ hstep G1 Δ1 a b hi1
                  (hx.mono hs1.toStoreExtends) (hy.mono hs1.toStoreExtends) (by rw [hf1.depth]; exact hba)
                  (by rw [hf1.depth]; exact hbb) (hg1.usableVal hf1 hx hux) (hg1.usableVal hf1 hy huy)
              have hg02 := hg1.trans hg2 hs1
              have hf02 := hf1.trans hf2
              have hs02 := hs1.trans hs2
              have hpair : G1.pairOrigin x y = G.pairOrigin x y := by
                obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (Reads.isSome hx)
                obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (Reads.isSome hy)
                simp only [Ghost.pairOrigin, hg1.vals x xs hxs, hg1.vals y ys hys]
              cases result with
              | Err err =>
                repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                cases Result.ok_injective h
                exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ hr => by cases hr⟩
              | Ok verdict =>
                repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
                obtain ⟨store, hstore, h⟩ := bind_eq_ok h
                cases Result.ok_injective h
                have hpair2 : G2.pairOrigin x y = G1.pairOrigin x y := by
                  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (Reads.isSome (hx.mono hs1.toStoreExtends))
                  obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (Reads.isSome (hy.mono hs1.toStoreExtends))
                  simp only [Ghost.pairOrigin, hg2.vals x xs hxs, hg2.vals y ys hys]
                obtain ⟨hi3, hs3⟩ := hRecord en2 eager key verdict _ store hstore G2 Δ2 x y a b hi2 hk
                  (hx.mono hs02) (hy.mono hs02) (by
                    intro ht Δ' hc ho hp hs
                    exact (hq2 verdict rfl ht Δ' hc (hpair2 ▸ ho) hp hs).imp Derives.convCong Derives.convCong)
                refine ⟨G2, Δ2, hg02, hf02, hi3, hs02.trans hs3, fun _ hr ht => ?_⟩
                cases hr
                simpa only [hpair] using hq2 verdict rfl ht

end Kernel.Proof.Nbe
