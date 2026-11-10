import Proof.Nbe.TelescopeSignature
import Proof.Nbe.TelescopeClosure
import Proof.Nbe.ScalarBinderFootprint
import Proof.Nbe.LevelListFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Telescope scanning preserves the prefix of its input type at every argument position. -/
def TelescopeFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → U32 →
      Result (core.result.Result nbe.Signature nbe.Failure × nbe.Engine)) : Prop :=
  ∀ k, ScalarFootprintContract W names (fun self t => f self t k)

/-- A signature binder preserves its captured type's and argument's common prefix. -/
def TelescopeBinderFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine.telescope_signature.closure → (nbe.Engine × nbe.V) →
      Result (core.result.Result nbe.Signature nbe.Failure × nbe.Engine)) : Prop :=
  ∀ k, Scalar2FootprintContract W names (fun self p x => f (p, k) (self, x))

/-- The signature continuation instantiates its binder and bounds the recursive telescope scan. -/
theorem telescope_signature_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (telescope : TelescopeFootprintContract W names (Proof.Core.telescope_signature fs)) :
    TelescopeBinderFootprintContract W names
      (Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once
        (Proof.Core.body fs)) := by
  intro k self p x out call G Δ P X inv hp hx bp bx up ux n prefixes withinP withinX
  dsimp only [Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r, en1⟩, instantiated, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bound1⟩ := instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    n prefixes withinP withinX
  cases r with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1⟩
  | Ok t =>
    obtain ⟨G1, Δ1, _, frame1, inv1, _, result1⟩ := ih.instantiate self p x _ instantiated G Δ P X inv hp hx bp bx up ux
    obtain ⟨T, ht, scopeT, useT, _⟩ := result1 t rfl
    obtain ⟨T', ht', withinT⟩ := bound1 t rfl
    cases Reads.functional ht' ht
    obtain ⟨k1, _, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2⟩ := telescope k1 en1 t out call G1 Δ1 T inv1 ht
      (scopeT _ ⟨frame1.depth ▸ bp, frame1.depth ▸ bx⟩)
      (useT _ (frame1.usable (LocalOrigin.join_allows up ux))) n prefixes1 withinT
    exact ⟨foot1.trans foot2, prefixes2⟩

/-- Signature scanning bounds level inspection, reduction, domain evaluation and binder traversal. -/
theorem telescope_signature_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (level : ScalarFootprintContract W names (Proof.Core.type_level fs))
    (whnf : ValFootprintContract W names (Proof.Core.whnf fs))
    (binder : TelescopeBinderFootprintContract W names
      (Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once fs)) :
    TelescopeFootprintContract W names (Proof.Core.telescope_signature (Proof.Core.body fs)) := by
  intro k self t out call G Δ T inv ht below usable n prefixes within
  obtain ⟨_, _, _, _, invout, _, _⟩ := telescope_signature_body W names fs ih self t k out call G Δ T inv ht below usable
  refine ⟨?_, invout.prefixes⟩
  dsimp only [Proof.Core.telescope_signature, Proof.Core.body] at call
  simp only [nbe.Signature.Insts.CoreDefaultDefault.default,
    core.default.DefaultU64.default, bind_ok] at call
  split at call
  · cases Result.ok_injective call; exact .refl _ _
  · obtain ⟨⟨r1, en1⟩, leveled, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1⟩ := level self t _ leveled G Δ T inv ht below usable n prefixes within
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.type_level self t _ leveled G Δ T inv ht below usable
    cases r1 with
    | Err err => cases Result.ok_injective call; exact foot1
    | Ok lev =>
      obtain ⟨u, hlu, _⟩ := result1 lev rfl
      obtain ⟨⟨isZero, en2⟩, zeroed, call⟩ := bind_eq_ok call
      have same2 := level_eq_prefix_state zeroed
      have foot2 : LocalFootprint n en1 en2 := .of_eq (congrArg (fun tab => tab.contents) same2.1)
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, _⟩ := levelEqZero_spec W names en1 lev isZero en2 zeroed G1 Δ1 u inv1 hlu
      obtain ⟨⟨en3, sig1⟩, marked, call⟩ := bind_eq_ok call
      have same3 : en3 = en2 := by
        split at marked
        · obtain ⟨_, _, marked⟩ := bind_eq_ok marked
          obtain ⟨_, _, marked⟩ := bind_eq_ok marked
          obtain ⟨_, _, marked⟩ := bind_eq_ok marked
          cases Result.ok_injective marked; rfl
        · obtain ⟨positive, _, marked⟩ := bind_eq_ok marked
          obtain ⟨sig, _, marked⟩ := bind_eq_ok marked
          cases Result.ok_injective marked; rfl
      subst en3
      have ghost02 := ghost1.trans ghost2 growth1
      have frame02 := frame1.trans frame2
      have growth02 := growth1.trans growth2
      have useT2 := ghost02.usableVal frame02 ht usable
      obtain ⟨⟨r4, en4⟩, reduced, call⟩ := bind_eq_ok call
      obtain ⟨foot4, prefixes4, bound4⟩ := whnf en2 t _ reduced G2 Δ2 T inv2 (ht.mono growth02)
        (frame02.depth ▸ below) useT2 n inv2.prefixes within
      obtain ⟨G4, Δ4, ghost4, frame4, inv4, growth4, result4⟩ := ih.whnf en2 t _ reduced G2 Δ2 T inv2
        (ht.mono growth02) (frame02.depth ▸ below) useT2
      have frame04 := frame02.trans frame4
      have foot04 := (foot1.trans foot2).trans foot4
      cases r4 with
      | Err err => cases Result.ok_injective call; exact foot04
      | Ok p =>
        obtain ⟨P, hp, scopeP, useP, _⟩ := result4 p rfl
        obtain ⟨P', hp', withinP⟩ := bound4 p rfl
        cases Reads.functional hp' hp
        obtain ⟨view, _, call⟩ := bind_eq_ok call
        obtain ⟨isPi, _, call⟩ := bind_eq_ok call
        cases isPi with
        | false => cases Result.ok_injective call; exact foot04
        | true =>
          have useP4 := useP _ (frame4.usable useT2)
          have belowP := scopeP _ (frame04.depth ▸ below)
          obtain ⟨⟨r5, en5⟩, domain, call⟩ := bind_eq_ok call
          obtain ⟨foot5, prefixes5, bound5⟩ := ih.lam_domain_footprint en4 p _ domain G4 Δ4 P inv4 hp belowP useP4
            n prefixes4 withinP
          obtain ⟨G5, Δ5, ghost5, frame5, inv5, growth5, result5⟩ := ih.lam_domain en4 p _ domain G4 Δ4 P inv4 hp belowP useP4
          have foot05 := foot04.trans foot5
          cases r5 with
          | Err err => cases Result.ok_injective call; exact foot05
          | Ok dom =>
            obtain ⟨D, hd, scopeD, useD, _⟩ := result5 dom rfl
            obtain ⟨D', hd', withinD⟩ := bound5 dom rfl
            cases Reads.functional hd' hd
            have useD5 := useD _ (frame5.usable useP4)
            have belowD := scopeD _ (frame5.depth ▸ belowP)
            obtain ⟨⟨r6, en6⟩, domainLevel, call⟩ := bind_eq_ok call
            obtain ⟨foot6, prefixes6⟩ := level en5 dom _ domainLevel G5 Δ5 D inv5 hd belowD useD5 n prefixes5 withinD
            obtain ⟨G6, Δ6, ghost6, frame6, inv6, growth6, result6⟩ := ih.type_level en5 dom _ domainLevel G5 Δ5 D inv5 hd belowD useD5
            have foot06 := foot05.trans foot6
            cases r6 with
            | Err err => cases Result.ok_injective call; exact foot06
            | Ok dl =>
              obtain ⟨ud, hdl, _⟩ := result6 dl rfl
              obtain ⟨⟨isProp, en7⟩, comparedZero, call⟩ := bind_eq_ok call
              have same7 := level_eq_prefix_state comparedZero
              have foot7 : LocalFootprint n en6 en7 := .of_eq (congrArg (fun tab => tab.contents) same7.1)
              obtain ⟨G7, Δ7, ghost7, frame7, inv7, growth7, _⟩ := levelEqZero_spec W names en6 dl isProp en7 comparedZero G6 Δ6 ud inv6 hdl
              obtain ⟨sig2, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨r8, en8⟩, underCall, call⟩ := bind_eq_ok call
              have growth47 := growth5.trans (growth6.trans growth7)
              have frame47 := frame5.trans (frame6.trans frame7)
              have ghost47 := ghost5.trans (ghost6.trans ghost7 growth6) growth5
              have growth57 := growth6.trans growth7
              have frame57 := frame6.trans frame7
              have ghost57 := ghost6.trans ghost7 growth6
              have callback := under_scalar_footprint
                { call_once := fun p args =>
                  Proof.Core.telescope_signature.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultSignatureFailure.call_once fs (p, k) args }
                (binder k)
              have foot8 := (callback en7 dom p _ underCall G7 Δ7 D P inv7
                (hd.mono growth57) (hp.mono growth47) (frame57.depth ▸ belowD)
                (frame47.depth ▸ belowP) (ghost57.usableVal frame57 hd useD5)
                (ghost47.usableVal frame47 hp useP4) n inv7.prefixes withinD withinP).1
              have foot08 := (foot06.trans foot7).trans foot8
              cases r8 with
              | Err err => cases Result.ok_injective call; exact foot08
              | Ok tail =>
                obtain ⟨_, _, call⟩ := bind_eq_ok call
                obtain ⟨_, _, call⟩ := bind_eq_ok call
                obtain ⟨_, _, call⟩ := bind_eq_ok call
                cases Result.ok_injective call
                exact foot08

end Kernel.Proof.Nbe
