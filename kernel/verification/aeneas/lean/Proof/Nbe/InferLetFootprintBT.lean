import Proof.Nbe.InferLetBT
import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Checking a let annotation preserves the common prefix of the source and captures. -/
theorem inferLetGuard_footprint {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    {self check env ty value body out G Δ σ n}
    (call : inferLetGuardBT fs self check env ty value body = ok out)
    (inv : Inv W G Δ names self) (read : EnvRep (Rd.ofEngine names self) env σ)
    (below : σ.Below Δ.depth) (usable : G.UsableEnv Δ env)
    (tyTerms : TermScoped W Δ.termLocals.length ty) (valueTerms : TermScoped W Δ.termLocals.length value)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (tyTerm : TermScoped W n ty) (valueTerm : TermScoped W n value) (within : σ.LocalPrefix W n) :
    match out with
    | .inl (en, v, b) => v = value ∧ b = body ∧ LocalFootprint n self en ∧
        StorePrefixInv W (Rd.ofEngine names en)
    | .inr result => PrefixPost W names n self result := by
  unfold inferLetGuardBT at call
  cases check with
  | false => cases Result.ok_injective call; exact ⟨rfl, rfl, .refl _ _, prefixes⟩
  | true =>
    obtain ⟨⟨r1, en1⟩, inferred, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, bounded1⟩ := infer true self env ty _ inferred G Δ σ
      inv read below usable tyTerms n prefixes tyTerm within
    cases r1 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1, prefixes1, fun _ he => by cases he⟩
    | Ok tt =>
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ :=
        ih.infer self true env ty _ inferred G Δ σ inv read below usable tyTerms
      obtain ⟨TT, hTT, scopeTT, useTT, _⟩ := result1 tt rfl
      obtain ⟨TT', hTT', withinTT⟩ := bounded1 tt rfl
      cases Reads.functional hTT' hTT
      have belowTT := scopeTT _ (frame1.depth ▸ below)
      have usableTT := useTT _ (frame1.allows (LocalOrigin.join_allows usable (termOrigin_allows W Δ ty)))
      obtain ⟨⟨r2, en2⟩, sorted, call⟩ := bind_eq_ok call
      obtain ⟨foot2, prefixes2⟩ := sort en1 tt _ sorted G1 Δ1 TT inv1 hTT belowTT usableTT n prefixes1 withinTT
      cases r2 with
      | Err err =>
        cases Result.ok_injective call
        exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
      | Ok l =>
        obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, _⟩ :=
          ih.sort_level en1 tt _ sorted G1 Δ1 TT inv1 hTT belowTT usableTT
        have ghost02 := ghost1.trans ghost2 growth1
        have frame02 := frame1.trans frame2
        have growth02 := growth1.trans growth2
        have usableEnv2 : G2.UsableEnv Δ2 env := by
          change (G2.handles.env env).Allows Δ2
          rw [ghost02.envBT read]
          exact frame02.allows usable
        obtain ⟨⟨r3, en3⟩, inferredValue, call⟩ := bind_eq_ok call
        obtain ⟨foot3, prefixes3, bounded3⟩ := infer true en2 env value _ inferredValue G2 Δ2 σ
          inv2 (read.mono growth02) (frame02.depth ▸ below) usableEnv2 (frame02.termLocals ▸ valueTerms)
          n prefixes2 valueTerm within
        cases r3 with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ he => by cases he⟩
        | Ok vt =>
          obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, result3⟩ :=
            ih.infer en2 true env value _ inferredValue G2 Δ2 σ inv2 (read.mono growth02)
              (frame02.depth ▸ below) usableEnv2 (frame02.termLocals ▸ valueTerms)
          obtain ⟨VT, hVT, scopeVT, useVT, _⟩ := result3 vt rfl
          obtain ⟨VT', hVT', withinVT⟩ := bounded3 vt rfl
          cases Reads.functional hVT' hVT
          have ghost03 := ghost02.trans ghost3 growth02
          have frame03 := frame02.trans frame3
          have growth03 := growth02.trans growth3
          have usableEnv3 : G3.UsableEnv Δ3 env := by
            change (G3.handles.env env).Allows Δ3
            rw [ghost03.envBT read]
            exact frame03.allows usable
          have usableVT := useVT _ (frame3.allows
            (LocalOrigin.join_allows usableEnv2 (termOrigin_allows W Δ2 value)))
          obtain ⟨⟨r4, en4⟩, evaluated, call⟩ := bind_eq_ok call
          obtain ⟨foot4, prefixes4, bounded4⟩ := ih.eval_footprint en3 env ty _ evaluated G3 Δ3 σ
            inv3 (read.mono growth03) (frame03.depth ▸ below) usableEnv3 (frame03.termLocals ▸ tyTerms)
            n prefixes3 tyTerm within
          cases r4 with
          | Err err =>
            cases Result.ok_injective call
            exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4, fun _ he => by cases he⟩
          | Ok tv =>
            obtain ⟨G4, Δ4, ghost4, frame4, inv4, growth4, result4⟩ :=
              ih.eval en3 env ty _ evaluated G3 Δ3 σ inv3 (read.mono growth03) (frame03.depth ▸ below)
                usableEnv3 (frame03.termLocals ▸ tyTerms)
            obtain ⟨TV, hTV, scopeTV, useTV, _⟩ := result4 tv rfl
            obtain ⟨TV', hTV', withinTV⟩ := bounded4 tv rfl
            cases Reads.functional hTV' hTV
            have frame04 := frame03.trans frame4
            have usableTV := useTV _ (frame4.allows
              (LocalOrigin.join_allows usableEnv3 (termOrigin_allows W Δ3 ty)))
            obtain ⟨⟨r5, en5⟩, compared, call⟩ := bind_eq_ok call
            obtain ⟨foot5, prefixes5⟩ := conv en4 tv vt _ compared G4 Δ4 TV VT inv4 hTV (hVT.mono growth4)
              (scopeTV _ (frame04.depth ▸ below)) (scopeVT _ (frame04.depth ▸ below)) usableTV
              (ghost4.usableVal frame4 hVT usableVT) n prefixes4 withinTV withinVT
            have foot := (((foot1.trans foot2).trans foot3).trans foot4).trans foot5
            cases r5 with
            | Err err =>
              cases Result.ok_injective call
              exact ⟨foot, prefixes5, fun _ he => by cases he⟩
            | Ok answer =>
              cases answer with
              | false =>
                obtain ⟨err, _, call⟩ := bind_eq_ok call
                cases Result.ok_injective call
                exact ⟨foot, prefixes5, fun _ he => by cases he⟩
              | true =>
                cases Result.ok_injective call
                exact ⟨rfl, rfl, foot, prefixes5⟩

/-- Let inference evaluates its value and extends its captures within the source prefix. -/
theorem inferLet_footprint {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (sort : ScalarFootprintContract W names (Proof.Core.sort_level fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv_types fs))
    {self check env e ty value body out G Δ σ n}
    (call : inferLetBT fs self check env e ty value body = ok out)
    (inv : Inv W G Δ names self) (node : W.node e = some (.Let ty value body))
    (read : EnvRep (Rd.ofEngine names self) env σ) (below : σ.Below Δ.depth)
    (usable : G.UsableEnv Δ env) (terms : TermScoped W Δ.termLocals.length e)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self))
    (term : TermScoped W n e) (within : σ.LocalPrefix W n) :
    PrefixPost W names n self out := by
  have childTerms : ∀ c ∈ [ty, value, body], TermScoped W Δ.termLocals.length c :=
    fun c hc => terms.sub node (by simpa [nodeChildren] using hc)
  have childTerm : ∀ c ∈ [ty, value, body], TermScoped W n c :=
    fun c hc => term.sub node (by simpa [nodeChildren] using hc)
  let o := G.termOrigin W Δ env e
  have usableOrigin : o.Allows Δ := LocalOrigin.join_allows usable (termOrigin_allows W Δ e)
  have envOrigin : (G.handles.env env).Refines o := .join_left _ _
  have childOrigin : ∀ c ∈ [ty, value, body], (termOrigin W Δ c).Refines o := fun c hc =>
    (termOrigin_childBT node (by simpa [nodeChildren] using hc)).trans
      (.join_right usable (termOrigin_allows W Δ e))
  unfold inferLetBT at call
  obtain ⟨phase, guarded, call⟩ := bind_eq_ok call
  have safe := inferLetGuard_footprint ih infer sort conv guarded inv read below usable
    (childTerms _ (by simp)) (childTerms _ (by simp)) prefixes
    (childTerm _ (by simp)) (childTerm _ (by simp)) within
  have semantic := inferLetGuard_specBT ih guarded inv read (fun _ h => h) envOrigin
    (childOrigin _ (by simp)) (childOrigin _ (by simp)) below usableOrigin
    (childTerms _ (by simp)) (childTerms _ (by simp))
  cases phase with
  | inr result => cases Result.ok_injective call; exact safe
  | inl phase =>
    rcases phase with ⟨en1, v, b⟩
    obtain ⟨hv, hb, foot1, prefixes1⟩ := safe
    subst v b
    obtain ⟨_, _, G1, Δ1, ghost1, frame1, inv1, growth1, _⟩ := semantic
    have usableEnv1 : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [ghost1.envBT read]
      exact frame1.allows usable
    obtain ⟨⟨r2, en2⟩, evaluated, call⟩ := bind_eq_ok call
    obtain ⟨foot2, prefixes2, bounded2⟩ := ih.eval_footprint en1 env value _ evaluated G1 Δ1 σ
      inv1 (read.mono growth1) (frame1.depth ▸ below) usableEnv1 (frame1.termLocals ▸ childTerms _ (by simp))
      n prefixes1 (childTerm _ (by simp)) within
    cases r2 with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
    | Ok av =>
      obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ :=
        ih.eval en1 env value _ evaluated G1 Δ1 σ inv1 (read.mono growth1) (frame1.depth ▸ below)
          usableEnv1 (frame1.termLocals ▸ childTerms _ (by simp))
      obtain ⟨A, hA, scopeA, useA, _⟩ := result2 av rfl
      obtain ⟨A', hA', withinA⟩ := bounded2 av rfl
      cases Reads.functional hA' hA
      have frame02 := frame1.trans frame2
      have growth02 := growth1.trans growth2
      have usableA := useA _ (frame2.allows
        (LocalOrigin.join_allows usableEnv1 (termOrigin_allows W Δ1 value)))
      have usableEnv2 : G2.UsableEnv Δ2 env := by
        change (G2.handles.env env).Allows Δ2
        rw [ghost2.envBT (read.mono growth1)]
        exact frame2.allows usableEnv1
      obtain ⟨⟨inner, en3⟩, extended, call⟩ := bind_eq_ok call
      obtain ⟨growth3, ready, reading, _, _, envs, table, rfl, old, fresh, entries, returned⟩ :=
        extend_spec names en2 env av inner en3 σ A inv2.store.extended extended (read.mono growth02) hA
      obtain ⟨G3, inv3, _, _, _, _, usable3, _⟩ :=
        inv2.extend growth3 ready (extend_clearable inv2.clearable extended).extended old fresh entries returned
          (EnvRep.isSome (read.mono growth02)) (Reads.isSome hA) usableEnv2 usableA
      obtain ⟨foot3, prefixes3, result3⟩ := infer check _ inner body out call G3 Δ2 (σ.push A)
        inv3 reading ((frame02.depth ▸ below).push (scopeA _ (frame02.depth ▸ below))) usable3
          (frame02.termLocals ▸ childTerms _ (by simp)) n (prefixes2.transfer growth3 rfl rfl)
          (childTerm _ (by simp)) (within.push withinA)
      exact ⟨((foot1.trans foot2).trans (.of_eq rfl)).trans foot3, prefixes3, result3⟩

end Kernel.Proof.Nbe
