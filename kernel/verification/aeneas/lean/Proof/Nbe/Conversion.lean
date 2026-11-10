import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Forcing a lambda's body type performs full inference in its captured
 environment extended by the supplied argument, at the pair's origin. -/
theorem body_type_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.body_type W names (Proof.Core.body fs) := by
  intro self p a out h G Δ cp ca hinv hp ha hcp hca hup hua
  dsimp only [Proof.Core.body_type, Proof.Core.body] at h
  have hsv : ∃ x, Rd.slotVal (Rd.ofEngine names self) p = some x := by
    cases hp <;> exact ⟨_, by assumption⟩
  obtain ⟨x, hx⟩ := hsv
  obtain ⟨view, hv1, hv2⟩ := engine_view_val hx
  simp only [hv1, hv2, bind_ok] at h
  cases hp with
  | @lam _ d envId b σ hv henv =>
    have hsl := Option.some.inj (hx.symm.trans hv)
    subst x
    obtain ⟨slot, hs, hslot⟩ := Option.map_eq_some_iff.mp hv
    have hso := hinv.handles.slots p slot hs
    rw [hslot] at hso
    obtain ⟨-, hco, hfree⟩ := hso
    obtain ⟨⟨env2, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨hs1, hok1, hr1, -, -, envs, ext, rfl, hold, hnew, hext, hret⟩ :=
      extend_spec names self envId a env2 self1 σ ca hinv.store.extended he henv ha
    obtain ⟨G1, hinv1, hg1, scopes1, locals1, hval1, huse1, href1⟩ :=
      hinv.extend hs1 hok1 ((extend_clearable hinv.clearable he).extended) hold hnew hext hret (EnvRep.isSome henv) (Reads.isSome ha) (hco Δ hup) hua
    obtain ⟨G', Δ', hg, hfg, hinv', hs2, hq⟩ :=
      ih.infer _ true env2 b out h G1 Δ (σ.push ca) hinv1 hr1 (hcp.push hca) huse1
        (hinv.termScopes.closures p _ hv hup).2
    refine ⟨G', Δ', hg1.trans hg hs1, hfg, hinv', (hs1.issued (EvaluatorIssuance.of_eq rfl rfl scopes1 locals1 rfl hval1 rfl)).trans hs2, fun t ht => ?_⟩
    obtain ⟨τ, hτ, hsc, hu, hat⟩ := hq t ht
    have hpair : ((G.handles.env envId).join (G.handles.val a)).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (hco.trans (LocalOrigin.Refines.join_left _ _))
        (LocalOrigin.Refines.join_right hup hua)
    have ho : (G1.termOrigin W Δ env2 b).Refines (G.pairOrigin p a) :=
      LocalOrigin.Refines.join (href1.trans hpair)
        ((termOrigin_refines hup (fun hf => hfree (Or.inr hf))).trans
          (LocalOrigin.Refines.join_left _ _))
    exact ⟨τ, hτ, fun k hk => hsc k (hk.1.push hk.2), hu.trans ho,
      by simpa using hat.restrict ho⟩
  | neutral hv | pi hv | lamType hv | sort hv | nat hv | str hv | unused hv =>
    rw [Option.some.inj (hx.symm.trans hv)] at h
    simp at h

/-- Probe controls do not affect the evaluator invariant. -/
theorem Inv.probeControls {W G Δ names} {self : nbe.Engine}
    (h : Inv W G Δ names self) (probe : Option Std.U32) (exhausted : Bool) :
    Inv W G Δ names { self with probe, exhausted } :=
  ⟨⟨h.frame.depth, h.frame.scope, h.frame.params, h.frame.context,
      h.frame.locals, h.frame.rigidFree, h.frame.created, h.frame.termLocals, h.frame.recorded⟩, h.current, h.scope,
    ⟨h.world.nameKeys, h.world.terms, h.world.levels, h.world.decls,
      h.world.installer, h.world.known, h.world.natOp, h.world.authorized, h.world.levelsComplete, h.world.natConstructors, h.world.storage, h.world.environment, h.world.constructorFields, h.world.declarationUniverses⟩,
    h.store, h.cache, h.handles, h.termScopes, h.prefixes, h.termStore, h.termRoots.congr rfl rfl rfl rfl, { h.clearable with }, (by first | exact h.memoPrefixes | exact h.memoPrefixes.of_eq (by assumption) rfl rfl rfl rfl), h.localFresh⟩

/-- Type conversion preserves the invariant while saving and restoring the
 probe controls, and derives conversion on every positive return. -/
theorem conv_types_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.conv_types W names (Proof.Core.body fs) := by
  intro self x y out h G Δ a b hinv ha hb hba hbb hux huy
  dsimp only [Proof.Core.conv_types, Proof.Core.body] at h
  simp only [nbe.V.Insts.CoreCmpPartialEqV.eq, bind_ok, core.option.Option.take] at h
  split at h
  · rename_i heq
    have hxy : x = y := of_decide_eq_true heq
    subst y
    cases Result.ok_injective h
    rw [Reads.functional ha hb]
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv, EngineExtends.refl _,
      fun _ hv _ => by cases hv; exact fun _ _ _ _ _ => .inl .convRefl⟩
  · obtain ⟨⟨r, self1⟩, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg, hfg, hi, hs, hq⟩ :=
      ih.conv _ x y _ hc G Δ a b (hinv.probeControls none false) ha hb hba hbb hux huy
    exact ⟨G1, Δ1, hg, hfg, hi.probeControls self.probe self.exhausted, hs, hq⟩

/-- Static proof hints preserve the invariant on every return. -/
theorem static_proof_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.static_proof W names (Proof.Core.body fs) := by
  intro self v out h G Δ hinv
  dsimp only [Proof.Core.static_proof, Proof.Core.body] at h
  obtain ⟨view, -, h⟩ := bind_eq_ok h
  obtain ⟨val, -, h⟩ := bind_eq_ok h
  split at h
  · split at h
    · obtain ⟨k, -, h⟩ := bind_eq_ok h
      split at h
      · cases Result.ok_injective h
        exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv,
          EngineExtends.refl _, fun _ _ => trivial⟩
      · obtain ⟨hasProj, -, h⟩ := bind_eq_ok h
        split at h
        · cases Result.ok_injective h
          exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv,
            EngineExtends.refl _, fun _ _ => trivial⟩
        · obtain ⟨⟨sig, self1⟩, hs, h⟩ := bind_eq_ok h
          obtain ⟨i, -, h⟩ := bind_eq_ok h
          obtain ⟨i1, -, h⟩ := bind_eq_ok h
          obtain ⟨i2, -, h⟩ := bind_eq_ok h
          obtain ⟨o, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨G1, Δ1, hg, hfg, hi, hx, -⟩ := ih.signature self _ _ hs G Δ hinv
          exact ⟨G1, Δ1, hg, hfg, hi, hx, fun _ _ => trivial⟩
    · cases Result.ok_injective h
      exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv,
        EngineExtends.refl _, fun _ _ => trivial⟩
  · cases Result.ok_injective h
    exact ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hinv,
      EngineExtends.refl _, fun _ _ => trivial⟩

end Kernel.Proof.Nbe
