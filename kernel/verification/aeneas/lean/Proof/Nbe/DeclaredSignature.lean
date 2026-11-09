import Proof.Nbe.ConversionEffects
import Proof.Nbe.LevelPrimitives

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A successful declaration read identifies the world's declaration record. -/
theorem declared_info {W G Δ names self n d}
    (hi : Inv W G Δ names self)
    (h : nbe.View.decl
      ⟨self.t, self.s, self.nodes, self.meta, self.env, alloc.vec.Vec.deref self.locals, self.known⟩ n = ok (.Ok d)) :
    ∃ di, W.decl n = some di ∧ DeclInfoReads self.env d di := by
  obtain hdecl | hnone := hi.world.decls n
  · obtain ⟨d', di, hd, hw, hr⟩ := hdecl
    change Spec.lookupDecl self.env n = ok (some d') at hd
    replace h := view_decl_get h
    unfold env.Environment.get at h
    simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
    rw [show std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket Std.U32) U32.Insts.CoreHashHash core.cmp.EqU32
      self.env.decls n = ok (some d') from hd] at h
    simp [bind_ok, core.option.Option.map,
      alloc.sync.AsRefArcT.as_ref.Insts.CoreOpsFunctionFnOnceTupleShared0ArcShared0T.call_once,
      core.option.Option.ok_or_else] at h
    cases h
    exact ⟨di, hw, hr⟩
  · replace h := view_decl_get h
    unfold env.Environment.get at h
    simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
    rw [show std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket Std.U32) U32.Insts.CoreHashHash core.cmp.EqU32
      self.env.decls n = ok none from hnone.1] at h
    simp only [bind_ok, core.option.Option.map, core.option.Option.ok_or_else] at h
    obtain ⟨err, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- Declared signatures compute the telescope at the declaration's own
 universe parameters and certify its proof-argument mask. -/
theorem declared_signature_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.declared_signature W names (Proof.Core.body fs) := by
  intro self n out h G Δ hi
  dsimp only [Proof.Core.declared_signature, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective hv
  obtain ⟨decl, hd, h⟩ := bind_eq_ok h
  cases decl with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _,
      fun _ hr => by cases hr⟩
  | Ok d =>
    obtain ⟨di, hw, hdi⟩ := declared_info hi hd
    obtain ⟨⟨levels, u⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := parameterLevels_spec W names self d.params di.params levels u
      hdi.params hp G Δ hi
    obtain ⟨⟨l, en2⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := levelList_spec W names _ _ l en2 hl G1 Δ1
      (paramLevels di.params) hi1 (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hq1 levels rfl)
    obtain ⟨⟨rt, en3⟩, ht, h⟩ := bind_eq_ok h
    obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.const_type en2 n l _ ht G2 Δ2
      (paramLevels di.params) hi2 (hq2 l rfl)
    have hs02 := hs1.trans hs2
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs03 := hs02.trans hs3
    have hg03 := hg02.trans hg3 hs02
    have hf03 := hf02.trans hf3
    cases rt with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ hr => by cases hr⟩
    | Ok t =>
      obtain ⟨T, hrT, hbT, huT, hcT⟩ := hq3 t rfl
      obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.telescope_signature en3 t 0#u32 out h
        G3 Δ3 T hi3 hrT (hbT Δ3.depth trivial) (huT Δ3 trivial)
      refine ⟨G4, Δ4, hg03.trans hg4 hs03, hf03.trans hf4, hi4, hs03.trans hs4, ?_⟩
      intro sig hsig i hi hbit
      have ht := (hq4 sig hsig i hi hbit).restrict huT
      have hct := (hcT.evidence trivial).grow hg4.locals
      intro Δ'' hcurrent ho
      exact .sigArg hw (hct Δ'' hcurrent ho) (ht Δ'' hcurrent ho)

end Kernel.Proof.Nbe
