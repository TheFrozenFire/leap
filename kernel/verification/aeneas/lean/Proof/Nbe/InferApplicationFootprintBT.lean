import Proof.Nbe.InferLoopBT
import Proof.Nbe.InferCompoundPartsBT
import Proof.Nbe.CheckArgumentFootprintBT
import Proof.Nbe.SpineElimFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Optional argument checking preserves the captures, argument source and pending Π prefix. -/
theorem inferArgCheck_footprint {W names fs} (ih : CoreSpec W names fs)
    (argument : CheckArgumentFootprintContract W names (Proof.Core.check_argument fs))
    {self p e env a check iter out G Δ σ P key o n}
    (call : inferArgCheckBT fs self p e env a check iter = ok out) (inv : Inv W G Δ names self)
    (hp : PiReadsBT (Rd.ofEngine names self) p P) (scopeP : ScopedBy key P)
    (originP : (piOriginBT G p).Refines o) (captures : PiCapturesBT W o P) (termScope : PiTermScopedBT W Δ p)
    (he : EnvRep (Rd.ofEngine names self) env σ) (scopeE : ∀ k, key k → σ.Below k)
    (originE : (G.handles.env env).Refines o) (originA : (termOrigin W Δ a).Refines o)
    (terms : TermScoped W Δ.termLocals.length a) (depth : key Δ.depth) (usable : o.Allows Δ)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (within : P.LocalPrefix W n)
    (envWithin : σ.LocalPrefix W n) (term : TermScoped W n a) :
    LocalFootprint n self (match out with | .inl pair => pair.1 | .inr pair => pair.2) ∧
      StorePrefixInv W (Rd.ofEngine names (match out with | .inl pair => pair.1 | .inr pair => pair.2)) := by
  unfold inferArgCheckBT at call
  cases check with
  | false => cases Result.ok_injective call; exact ⟨.refl _ _, prefixes⟩
  | true =>
    obtain ⟨⟨r1, en1⟩, domCall, call⟩ := bind_eq_ok call
    obtain ⟨foot1, prefixes1, result1⟩ := pi_domain_state_footprint ih domCall inv hp scopeP originP captures termScope depth usable prefixes within
    obtain ⟨phase, selected, call⟩ := bind_eq_ok call
    cases r1 with
    | Err err => cases Result.ok_injective selected; cases Result.ok_injective call; exact ⟨foot1, prefixes1⟩
    | Ok d =>
      obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, typed1⟩ := pi_domain_stateBT ih domCall inv hp scopeP originP captures termScope depth usable
      obtain ⟨D, hD, scopeD, originD, _⟩ := typed1 d rfl
      obtain ⟨D', hD', withinD⟩ := result1 d rfl
      cases Reads.functional hD' hD
      obtain ⟨⟨r2, en2⟩, checked, selected⟩ := bind_eq_ok selected
      have envUse : G1.UsableEnv Δ1 env := by
        change (G1.handles.env env).Allows Δ1
        rw [ghost1.envBT he]
        exact frame1.usable (originE _ usable)
      obtain ⟨foot2, prefixes2⟩ := argument en1 e env a d _ checked G1 Δ1 σ D inv1 (he.mono growth1) hD
        (scopeE _ (frame1.depth ▸ depth)) (scopeD _ (frame1.depth ▸ depth)) envUse
        (originD _ (frame1.usable usable)) (frame1.termLocals ▸ terms) n prefixes1 term envWithin withinD
      cases r2 <;> cases Result.ok_injective selected <;> cases Result.ok_injective call <;>
        exact ⟨foot1.trans foot2, prefixes2⟩

/-- A used argument is evaluated within its source prefix; an unused argument reads the reserved unused value. -/
theorem inferArgEval_footprint {W names fs} (ih : CoreSpec W names fs) (unused : UnusedValueBT W names)
    {self env a uses out G Δ σ n}
    (call : inferArgEvalBT fs self env a uses = ok out) (inv : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (below : σ.Below Δ.depth)
    (usable : G.UsableEnv Δ env) (terms : TermScoped W Δ.termLocals.length a)
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (term : TermScoped W n a) (within : σ.LocalPrefix W n) :
    match out with
    | .inl (en, v) => PrefixPost W names n self (.Ok v, en)
    | .inr result => PrefixPost W names n self result := by
  unfold inferArgEvalBT at call
  cases uses with
  | false =>
    cases Result.ok_injective call
    exact ⟨.refl _ _, prefixes, fun _ hr => by cases hr; exact ⟨.unused, (unused self G Δ inv).1, trivial⟩⟩
  | true =>
    obtain ⟨⟨r, en⟩, evaluated, call⟩ := bind_eq_ok call
    have safe := ih.eval_footprint self env a _ evaluated G Δ σ inv he below usable terms n prefixes term within
    cases r <;> cases Result.ok_injective call <;> exact safe

/-- Application traversal preserves the prefix of its pending type, captures and remaining arguments. -/
def InferLoopFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U32) → nbe.Engine → Bool →
      nbe.EnvId → Std.U32 → Std.U32 → Slice Std.U32 → nbe.Ty → env.Environment →
      Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine)
        (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ iter self check env e head args ty prior out,
    f iter self check env e head args ty prior = ok out →
    ∀ G Δ σ key o tc, Inv W G Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      (∀ k, key k → σ.Below k) → (G.handles.env env).Refines o →
      key Δ.depth → o.Allows Δ → TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc →
      (∀ a ∈ (iter.iter.slice.val.drop iter.iter.i).reverse, (termOrigin W Δ a).Refines o) →
      (∀ a ∈ (iter.iter.slice.val.drop iter.iter.i).reverse, TermScoped W Δ.termLocals.length a) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → σ.LocalPrefix W n →
      TyPrefixBT W n (Rd.ofEngine names self) ty →
      (∀ a ∈ (iter.iter.slice.val.drop iter.iter.i).reverse, TermScoped W n a) →
      PrefixPost W names n self (inferLoopResultBT out)

/-- Application traversal checks arguments at full grade, evaluates only used
arguments, and retains suspended instantiation across recursive iterations. -/
theorem infer_compound_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hunused : UnusedValueBT W names)
    (tyPi : TyPiFootprintContract W names (Proof.Core.ty_pi fs))
    (piApply : PiApplyFootprintContract W names (Proof.Core.pi_apply fs))
    (argument : CheckArgumentFootprintContract W names (Proof.Core.check_argument fs))
    (loop : InferLoopFootprintContract W names (Proof.Core.infer_compound_loop fs)) :
    InferLoopFootprintContract W names (Proof.Core.infer_compound_loop (Proof.Core.body fs)) := by
  intro iter self check env e head args ty prior out h G Δ σ key o tc hi he hscE hoe hk hu ht hterms hscArgs n prefixes envWithin tyWithin argWithin
  dsimp only [Proof.Core.infer_compound_loop, Proof.Core.body] at h
  obtain ⟨⟨next, iter1⟩, hn, h⟩ := bind_eq_ok h
  have hnext := infer_nextBT hn
  cases next with
  | none =>
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ty_value_state_footprint ih hc1 hi ht hk hu prefixes tyWithin
  | some a =>
    have hoa := hterms a (by rw [hnext]; simp)
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨foot1, prefixes1, piWithin⟩ := ty_pi_state_footprint tyPi hc1 hi ht hk hu prefixes tyWithin
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
    | Ok p =>
      obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
      obtain ⟨P', hP', withinP⟩ := piWithin p rfl
      cases PiReadsBT.functional hP' hP
      obtain ⟨checked, hcheck, hr⟩ := bind_eq_ok hr
      change inferArgCheckBT fs en1 p e env a check iter1 = ok checked at hcheck
      have hoe1 : (G1.handles.env env).Refines o := by rw [hg1.envBT he]; exact hoe
      have hoa1 : (termOrigin W Δ1 a).Refines o := by rw [termOrigin_frameBT hf1]; exact hoa
      have hchecked := inferArgCheck_specBT ih hcheck hi1 hP hscP hop hcap hscTerms (he.mono hs1) hscE hoe1 hoa1
        (by rw [hf1.termLocals]; exact hscArgs a (by rw [hnext]; simp))
        (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
      have checkedSafe := inferArgCheck_footprint ih argument hcheck hi1 hP hscP hop hcap hscTerms
        (he.mono hs1) hscE hoe1 hoa1 (hf1.termLocals ▸ hscArgs a (by rw [hnext]; simp))
        (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1) prefixes1 withinP envWithin
        (argWithin a (by rw [hnext]; simp))
      cases checked with
      | inr errOut =>
        cases Result.ok_injective hr
        cases Result.ok_injective h
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hchecked
        exact ⟨foot1.trans checkedSafe.1, checkedSafe.2, fun v he => (hq2 v he).elim⟩
      | inl checked =>
        rcases checked with ⟨en2, it⟩
        obtain ⟨hit, G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := hchecked
        subst it
        obtain ⟨foot2, prefixes2⟩ := checkedSafe
        obtain ⟨⟨uses, en3⟩, hc3, hr⟩ := bind_eq_ok hr
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        obtain ⟨hen3, hyes, hno⟩ := piUsesBinder_of_invBT W names en2 p uses en3 G2 Δ2 P hc3 hi2 (hP.monoBT hs2)
        subst en3
        obtain ⟨selected, hselect, hr⟩ := bind_eq_ok hr
        change inferArgEvalBT fs en2 env a uses = ok selected at hselect
        have hoe2 : (G2.handles.env env).Refines o := by rw [hg02.envBT he]; exact hoe
        have hoa2 : (termOrigin W Δ2 a).Refines o := by rw [termOrigin_frameBT hf02]; exact hoa
        have hselected := inferArgEval_specBT ih hunused hselect hi2 (he.mono hs02) hscE hoe2 hoa2
          (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02) (by rw [hf02.termLocals]; exact hscArgs a (by rw [hnext]; simp))
        obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
        have selectedSafe := inferArgEval_footprint ih hunused hselect hi2 (he.mono hs02)
          (hscE _ (hf02.depth ▸ hk)) (hoe2 _ (LocalOrigin.allows_frameBT hu hf02))
          (hf02.termLocals ▸ hscArgs a (by rw [hnext]; simp)) prefixes2
          (argWithin a (by rw [hnext]; simp)) envWithin
        cases selected with
        | inr errOut =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := hselected
          exact ⟨(foot1.trans foot2).trans selectedSafe.1, selectedSafe.2.1, selectedSafe.2.2⟩
        | inl selected =>
          rcases selected with ⟨en3, av⟩
          obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := hselected
          obtain ⟨A, hA, hscA, hoA, hatA⟩ := hq3 av rfl
          obtain ⟨foot3, prefixes3, result3⟩ := selectedSafe
          obtain ⟨A', hA', withinA⟩ := result3 av rfl
          cases Reads.functional hA' hA
          have hg03 := hg02.trans hg3 hs02
          have hf03 := hf02.trans hf3
          have hs03 := hs02.trans hs3
          obtain ⟨⟨r4, en4⟩, hc4, hr'⟩ := bind_eq_ok hr'
          have hop3 : (piOriginBT G3 p).Refines o := by rw [hP.originBT (hg2.trans hg3 hs2)]; exact hop
          obtain ⟨foot4, prefixes4, result4⟩ := pi_apply_state_footprint piApply hc4 hi3
            (hP.monoBT (hs2.trans hs3)) hscP hop3 hA hscA hoA
            (hf03.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf03) prefixes3 withinP withinA
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := pi_apply_stateBT ih hc4 hi3 (hP.monoBT (hs2.trans hs3)) hscP hop3 hcap (hscTerms.frameBT (hf2.trans hf3))
            hA hscA hoA (hf03.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf03)
          have hg04 := hg03.trans hg4 hs03
          have hf04 := hf03.trans hf4
          have hs04 := hs03.trans hs4
          cases r4 with
          | Err err =>
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            cases Result.ok_injective h
            exact ⟨((foot1.trans foot2).trans foot3).trans foot4, prefixes4, fun _ h => by cases h⟩
          | Ok ty' =>
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            obtain ⟨tc', ht', hatInst⟩ := hq4 ty' rfl
            have tyWithin' := result4 ty' rfl
            obtain ⟨foot5, prefixes5, result5⟩ := loop iter1 en4 check env e head args ty' prior out h
              G4 Δ4 σ key o tc' hi4 (he.mono hs04) hscE (by rw [hg04.envBT he]; exact hoe)
              (hf04.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf04) ht'
              (fun a ha => by rw [termOrigin_frameBT hf04]; exact hterms a (by rw [hnext]; simp [ha]))
              (fun a ha => by rw [hf04.termLocals]; exact hscArgs a (by rw [hnext]; simp [ha]))
              n prefixes4 envWithin tyWithin' (fun a ha => argWithin a (by rw [hnext]; simp [ha]))
            exact ⟨(((foot1.trans foot2).trans foot3).trans foot4).trans foot5, prefixes5, result5⟩

/-- Application inference composes the peeled head and remaining arguments at the original syntax prefix. -/
theorem inferApp_footprint {W names fs} (ih : CoreSpec W names fs)
    (infer : InferFootprintContract W names (Proof.Core.infer fs))
    (loop : InferLoopFootprintContract W names (Proof.Core.infer_compound_loop fs))
    {self check env e view out G Δ σ n}
    (h : inferAppBT fs self check env e view = ok out) (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) (hterms : TermScoped W Δ.termLocals.length e) :
    StorePrefixInv W (Rd.ofEngine names self) → TermScoped W n e → σ.LocalPrefix W n →
    PrefixPost W names n self out := by
  intro prefixes term within
  unfold inferAppBT at h
  obtain ⟨⟨⟨head, args⟩, rest⟩, hp, h⟩ := bind_eq_ok h
  have hpath := (peelApps_of_worldBT W names) self view e _ G Δ hv hp hi
  have ho := hpath.origins (Δ := Δ)
  let o := G.termOrigin W Δ env e
  have huO : o.Allows Δ := LocalOrigin.join_allows hu (termOrigin_allows W Δ e)
  have hoe : (G.handles.env env).Refines o := LocalOrigin.Refines.join_left _ _
  have hohead : (termOrigin W Δ head).Refines o := ho.1.trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨foot1, prefixes1, result1⟩ := infer check self env head _ hc1 G Δ σ hi he hb hu
    (hpath.scoped hterms).1 n prefixes (hpath.scoped term).1 within
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := infer_stateBT ih hc1 hi he (fun _ h => h) hoe hohead hb huO (hpath.scoped hterms).1
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
  | Ok t =>
    obtain ⟨T, hT, hscT, hot, hatT⟩ := hq1 t rfl
    obtain ⟨T', hT', withinT⟩ := result1 t rfl
    cases Reads.functional hT' hT
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    simp only [core.slice.Slice.iter] at hit
    cases Result.ok_injective hit
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default] at hiter
    cases Result.ok_injective hiter
    obtain ⟨res, hloop, h⟩ := bind_eq_ok h
    obtain ⟨foot2, prefixes2, result2⟩ := loop _ en1 check env e head args (.Value t) self.env res hloop
      G1 Δ1 σ σ.Below o (.value T) hi1 (he.mono hs1) (fun _ h => h)
      (by rw [hg1.envBT he]; exact hoe) (hf1.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf1)
      (.value hT hscT hot) (fun a ha => by
        rw [termOrigin_frameBT hf1]
        exact (ho.2 a (by simpa using ha)).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e)))
      (fun a ha => by rw [hf1.termLocals]; exact (hpath.scoped hterms).2 a (by simpa using ha))
      n prefixes1 within ⟨T, hT, withinT⟩ (fun a ha => (hpath.scoped term).2 a (by simpa using ha))
    have heq : inferLoopResultBT res = out := by cases res <;> exact Result.ok_injective h
    subst out
    exact ⟨foot1.trans foot2, prefixes2, result2⟩

end Kernel.Proof.Nbe
