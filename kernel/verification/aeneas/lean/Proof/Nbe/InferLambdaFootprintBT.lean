import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.InferCompoundPartsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The optional lambda-domain check preserves the domain source and capture prefix. -/
theorem inferLamGuard_footprint {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    {self check env dom body out G Δ σ n}
    (call : inferLamGuardBT fs self check env dom body = ok out)
    (inv : Inv W G Δ names self) (read : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (terms : TermScoped W Δ.termLocals.length dom)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n dom) (within : σ.LocalPrefix W n) :
    match out with
    | .inl (en, d, b) => d = dom ∧ b = body ∧ LocalFootprint n self en ∧
        StorePrefixInv W (Rd.ofEngine names en)
    | .inr result => PrefixPost W names n self result := by
  unfold inferLamGuardBT at call
  cases check with
  | false => cases Result.ok_injective call; exact ⟨rfl, rfl, .refl _ _, prefixes⟩
  | true =>
    obtain ⟨⟨r, en⟩, inferred, call⟩ := bind_eq_ok call
    obtain ⟨foot, prefixes1, result⟩ := infer true self env dom _ inferred G Δ σ
      inv read below usable terms n prefixes term within
    cases r with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot, prefixes1, fun _ he => by cases he⟩
    | Ok t =>
      obtain ⟨G1, Δ1, _, frame1, inv1, _, typed⟩ :=
        ih.infer self true env dom _ inferred G Δ σ inv read below usable terms
      obtain ⟨T, reads, bounded, usableT, _⟩ := typed t rfl
      obtain ⟨T', reads', withinT⟩ := result t rfl
      cases Reads.functional reads' reads
      obtain ⟨⟨r2, en2⟩, sorted, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := sort en t _ sorted G1 Δ1 T inv1 reads
        (bounded _ (frame1.depth ▸ below))
        (usableT _ (frame1.allows (LocalOrigin.join_allows usable (termOrigin_allows W Δ dom))))
        n prefixes1 withinT
      cases r2 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot.trans foot2, prefixes2, fun _ he => by cases he⟩
      | Ok l =>
        cases Result.ok_injective call
        exact ⟨rfl, rfl, foot.trans foot2, prefixes2⟩

/-- Lambda inference preserves its captured syntax prefix through checking, binder entry and allocation. -/
theorem inferLam_footprint {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (binder : InferBinderFootprintContract W names (fun self env body a =>
      Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once
        fs (env, body) (self, a)))
    {self check env e dom body out G Δ σ n}
    (call : inferLamBT fs self check env e dom body = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Lam dom body))
    (read : EnvRep (Rd.ofEngine names self) env σ) (below : σ.Below Δ.depth)
    (usable : G.UsableEnv Δ env) (terms : TermScoped W Δ.termLocals.length e)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) :
    PrefixPost W names n self out := by
  have domTerms : TermScoped W Δ.termLocals.length dom := terms.sub node (by simp [nodeChildren])
  have bodyTerms : TermScoped W Δ.termLocals.length body := terms.sub node (by simp [nodeChildren])
  have domTerm : TermScoped W n dom := term.sub node (by simp [nodeChildren])
  have bodyTerm : TermScoped W n body := term.sub node (by simp [nodeChildren])
  have root := Inductive.inv_closed inv e _ node body (by simp [nodeChildren])
  unfold inferLamBT at call
  obtain ⟨phase, guarded, call⟩ := bind_eq_ok call
  have safe := inferLamGuard_footprint ih infer sort guarded inv read below usable domTerms prefixes domTerm within
  have originUsable := LocalOrigin.join_allows usable (termOrigin_allows W Δ e)
  have originEnv : (G.handles.env env).Refines (G.termOrigin W Δ env e) := .join_left _ _
  have originDom : (termOrigin W Δ dom).Refines (G.termOrigin W Δ env e) :=
    (termOrigin_childBT node (by simp [nodeChildren])).trans (.join_right usable (termOrigin_allows W Δ e))
  have semantic := inferLamGuard_specBT ih guarded inv read (fun _ h => h)
    originEnv originDom below originUsable domTerms
  cases phase with
  | inr result => cases Result.ok_injective call; exact safe
  | inl phase =>
    rcases phase with ⟨en1, d, b⟩
    obtain ⟨hd, hb, foot1, prefixes1⟩ := safe
    subst d b
    dsimp only at call
    obtain ⟨_, _, G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := semantic
    obtain ⟨⟨r, en2⟩, evaluated, call⟩ := bind_eq_ok call
    have read1 := read.mono growth1.toStoreExtends
    have below1 : σ.Below Δ1.depth := frame1.depth ▸ below
    have usable1 : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [ghost1.envBT read]
      exact frame1.allows usable
    have terms1 : TermScoped W Δ1.termLocals.length dom := frame1.termLocals ▸ domTerms
    obtain ⟨foot2, prefixes2, result2⟩ := ih.eval_footprint en1 env dom _ evaluated G1 Δ1 σ
      inv1 read1 below1 usable1 terms1 n prefixes1 domTerm within
    cases r with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
    | Ok dv =>
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, typed2⟩ :=
        ih.eval en1 env dom _ evaluated G1 Δ1 σ inv1 read1 below1 usable1 terms1
      obtain ⟨D, readsD, boundD, usableD, _⟩ := typed2 dv rfl
      obtain ⟨D', readsD', withinD⟩ := result2 dv rfl
      cases Reads.functional readsD' readsD
      have ghost02 := ghost1.trans ghost2 growth1
      have frame02 := frame1.trans frame2
      have growth02 := growth1.trans growth2
      have useD := usableD _ (frame2.allows
        (LocalOrigin.join_allows usable1 (termOrigin_allows W Δ1 dom)))
      have useEnv : G2.UsableEnv Δ2 env := by
        change (G2.handles.env env).Allows Δ2
        rw [ghost02.envBT read]
        exact frame02.allows usable
      have pushSafe : ∀ {en3 v en4 G3 Δ3}, Inv W G3 Δ3 names en3 →
          StoreExtends (Rd.ofEngine names en2) (Rd.ofEngine names en3) →
          FrameGrows Δ2 Δ3 → G3.UsableVal Δ3 dv → G3.UsableEnv Δ3 env →
          nbe.Engine.push en3 (.LamType dv env body) = ok (v, en4) →
          PrefixPost W names n en3 (.Ok v, en4) := by
        intro en3 v en4 G3 Δ3 inv3 growth3 frame3 useD3 useEnv3 pushed
        obtain ⟨G4, Δ4, _, frame4, inv4, growth4, result4⟩ := pushLamType_of_invBT W names
          en3 dv env body v en4 G3 Δ3 D σ pushed inv3 (readsD.mono growth3)
          (read.mono (growth02.toStoreExtends.trans growth3))
          (frame3.depth ▸ boundD _ (frame02.depth ▸ below))
          ((frame02.trans frame3).depth ▸ below) useD3 useEnv3
          ((frame02.trans frame3).termLocals ▸ bodyTerms) root
        obtain ⟨T, readsT, _, _, code⟩ := result4 v rfl
        have code := code.here inv4.current
          (frame4.allows (LocalOrigin.join_allows (LocalOrigin.join_allows useD3 useEnv3) (termOrigin_allows W Δ3 body)))
        subst T
        obtain ⟨_, _, _, rfl⟩ := push_structure pushed
        exact ⟨.of_eq rfl, inv4.prefixes, fun r hr => by cases hr; exact ⟨_, readsT, withinD, within, bodyTerm⟩⟩
      cases check with
      | false =>
        obtain ⟨⟨v, en3⟩, pushed, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        obtain ⟨foot3, prefixes3, result3⟩ := pushSafe inv2 (.refl _) (.refl _) useD useEnv pushed
        exact ⟨(foot1.trans foot2).trans foot3, prefixes3, result3⟩
      | true =>
        obtain ⟨⟨r3, en3⟩, entered, call⟩ := bind_eq_ok call
        obtain ⟨foot3, prefixes3, _⟩ := under_infer_footprint
          { call_once := Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs }
          binder entered inv2 readsD (read.mono growth02)
          (boundD _ (frame02.depth ▸ below)) (frame02.depth ▸ below) useD useEnv
          (frame02.termLocals ▸ bodyTerms) withinD within bodyTerm
        cases r3 with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ he => by cases he⟩
        | Ok t =>
          obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, _⟩ := under_infer_lam_spec W names fs
            ih.infer_compound_closure_call_once en2 dv env body _ entered G2 Δ2 D σ inv2 readsD
            (read.mono growth02) (boundD _ (frame02.depth ▸ below)) (frame02.depth ▸ below)
            useD useEnv (frame02.termLocals ▸ bodyTerms)
          obtain ⟨⟨v, en4⟩, pushed, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          obtain ⟨foot4, prefixes4, result4⟩ := pushSafe inv3 growth3 frame3
            (ghost3.usableVal frame3 readsD useD)
            (by
              change (G3.handles.env env).Allows Δ3
              rw [ghost3.envBT (read.mono growth02)]
              exact frame3.allows useEnv) pushed
          exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4, result4⟩

end Kernel.Proof.Nbe
