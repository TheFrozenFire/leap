import Proof.Nbe.InferLambdaFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Pi inference preserves its source prefix through both domain computations and its fresh body. -/
theorem inferPi_footprint {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (binder : ∀ check, InferLevelBinderFootprintContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once
        fs (env, check, body) (self, a)))
    {self check env e dom body out G Δ σ n}
    (call : inferPiBT fs self check env e dom body = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Pi dom body))
    (read : EnvRep (Rd.ofEngine names self) env σ) (below : σ.Below Δ.depth)
    (usable : G.UsableEnv Δ env) (terms : TermScoped W Δ.termLocals.length e)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) :
    PrefixPost W names n self out := by
  have domTerms : TermScoped W Δ.termLocals.length dom := terms.sub node (by simp [nodeChildren])
  have bodyTerms : TermScoped W Δ.termLocals.length body := terms.sub node (by simp [nodeChildren])
  have domTerm : TermScoped W n dom := term.sub node (by simp [nodeChildren])
  have bodyTerm : TermScoped W n body := term.sub node (by simp [nodeChildren])
  unfold inferPiBT at call
  obtain ⟨⟨r1, en1⟩, inferred, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bounded1⟩ := infer check self env dom _ inferred G Δ σ
    inv read below usable domTerms n prefixes domTerm within
  cases r1 with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
  | Ok t =>
    obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
      ih.infer self check env dom _ inferred G Δ σ inv read below usable domTerms
    obtain ⟨T, hT, scopeT, useT, _⟩ := result1 t rfl
    obtain ⟨T', hT', withinT⟩ := bounded1 t rfl
    cases Reads.functional hT' hT
    have belowT := scopeT _ (frame1.depth ▸ below)
    have usableT := useT _ (frame1.allows (LocalOrigin.join_allows usable (termOrigin_allows W Δ dom)))
    obtain ⟨⟨r2, en2⟩, sorted, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2⟩ := sort en1 t _ sorted G1 Δ1 T inv1 hT belowT usableT n prefixes1 withinT
    cases r2 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
    | Ok l1 =>
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ :=
        ih.sort_level en1 t _ sorted G1 Δ1 T inv1 hT belowT usableT
      obtain ⟨u1, hu1, _⟩ := result2 l1 rfl
      have ghost02 := ghost1.trans ghost2 growth1
      have frame02 := frame1.trans frame2
      have growth02 := growth1.trans growth2
      have usableEnv2 : G2.UsableEnv Δ2 env := by
        change (G2.handles.env env).Allows Δ2
        rw [ghost02.envBT read]
        exact frame02.allows usable
      obtain ⟨⟨r3, en3⟩, evaluated, call⟩ := bind_eq_ok call
      obtain ⟨foot3, prefixes3, bounded3⟩ := ih.eval_footprint en2 env dom _ evaluated G2 Δ2 σ
        inv2 (read.mono growth02) (frame02.depth ▸ below) usableEnv2 (frame02.termLocals ▸ domTerms)
        n prefixes2 domTerm within
      cases r3 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ he => by cases he⟩
      | Ok d =>
        obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, result3⟩ :=
          ih.eval en2 env dom _ evaluated G2 Δ2 σ inv2 (read.mono growth02) (frame02.depth ▸ below)
            usableEnv2 (frame02.termLocals ▸ domTerms)
        obtain ⟨D, hD, scopeD, useD, _⟩ := result3 d rfl
        obtain ⟨D', hD', withinD⟩ := bounded3 d rfl
        cases Reads.functional hD' hD
        have ghost03 := ghost02.trans ghost3 growth02
        have frame03 := frame02.trans frame3
        have growth03 := growth02.trans growth3
        have usableD := useD _ (frame3.allows
          (LocalOrigin.join_allows usableEnv2 (termOrigin_allows W Δ2 dom)))
        have usableEnv3 : G3.UsableEnv Δ3 env := by
          change (G3.handles.env env).Allows Δ3
          rw [ghost03.envBT read]
          exact frame03.allows usable
        obtain ⟨⟨r4, en4⟩, entered, call⟩ := bind_eq_ok call
        have callback := binder check
        have safe := under_infer_level_footprint
          { call_once := fun capture pair =>
            Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once
              fs (capture.1, check, capture.2) pair }
          callback entered inv3 hD (read.mono growth03) (scopeD _ (frame03.depth ▸ below))
          (frame03.depth ▸ below) usableD usableEnv3 (frame03.termLocals ▸ bodyTerms) withinD within bodyTerm
        obtain ⟨foot4, prefixes4, _⟩ := safe
        cases r4 with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4, fun _ he => by cases he⟩
        | Ok l2 =>
          obtain ⟨G4, Δ4, _, frame4, inv4, growth4, result4⟩ :=
            under_infer_pi_spec W names fs ih.infer_compound_closure_1_call_once en3 d env body check _ entered
              G3 Δ3 D σ inv3 hD (read.mono growth03) (scopeD _ (frame03.depth ▸ below))
              (frame03.depth ▸ below) usableD usableEnv3 (frame03.termLocals ▸ bodyTerms)
          obtain ⟨u2, hu2, _⟩ := result4 l2 rfl
          obtain ⟨⟨l, univ⟩, imax, call⟩ := bind_eq_ok call
          obtain ⟨inv5, growth5, hl⟩ := (universeConstructors_of_invBT W names).2 en4 l1 l2 l univ
            G4 Δ4 u1 u2 imax inv4 ((growth3.trans growth4).lvl hu1) hu2
          obtain ⟨⟨v, en5⟩, allocated, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          obtain ⟨G5, Δ5, _, _, inv6, _, result5⟩ :=
            sortValue_of_invBT W names _ l v en5 G4 Δ4 (u1.imax u2) allocated inv5 hl
          obtain ⟨S, hS, _, _, code⟩ := result5 v rfl
          have code := code.here inv6.current trivial
          subst S
          have foot5 := ((NeedsBE.sort_spec W names) _ l v en5 allocated G4 Δ4 (u1.imax u2) inv5 hl).2.mono (Nat.zero_le n)
          exact ⟨(((foot1.trans foot2).trans foot3).trans foot4).trans ((LocalFootprint.of_eq rfl).trans foot5),
            inv6.prefixes, fun r hr => by cases hr; exact ⟨_, hS, trivial⟩⟩

end Kernel.Proof.Nbe
