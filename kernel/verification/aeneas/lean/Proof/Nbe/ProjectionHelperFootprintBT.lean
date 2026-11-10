import Proof.Nbe.ProjectionTypeBT
import Proof.Nbe.SpineElimFootprintBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1000000000000000
set_option maxSynthPendingDepth 128

/-- The terminal projection branch preserves the invariant and returns its Π domain. -/
theorem projectionFinish_footprint {W names fs} (ih : CoreSpec W names fs)
    (tyPi : TyPiFootprintContract W names (Proof.Core.ty_pi fs))
    (propType : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    {self prop ty out G Δ key o tc n}
    (h : projectionFinishBT fs self prop ty = ok out) (hi : Inv W G Δ names self)
    (ht : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    StorePrefixInv W (Rd.ofEngine names self) → TyPrefixBT W n (Rd.ofEngine names self) ty →
    PrefixPost W names n self (projectionLoopResultBT out) := by
  intro prefixes within
  unfold projectionFinishBT at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨foot1, prefixes1, result1⟩ := ty_pi_state_footprint tyPi hc1 hi ht hk hu prefixes within
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
  obtain ⟨r2, he, h⟩ := bind_eq_ok h
  cases r1 with
  | Err err =>
    simp only [core.result.Result.map_err] at he
    obtain ⟨err', _, he⟩ := bind_eq_ok he
    cases Result.ok_injective he
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    obtain ⟨_, -, hr⟩ := bind_eq_ok hr
    cases Result.ok_injective hr
    cases Result.ok_injective h
    exact ⟨foot1, prefixes1, fun _ h => by cases h⟩
  | Ok p =>
    simp only [core.result.Result.map_err] at he
    cases Result.ok_injective he
    obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
    obtain ⟨P', hP', withinP⟩ := result1 p rfl
    cases PiReadsBT.functional hP' hP
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    obtain ⟨⟨r3, en2⟩, hc2, hr⟩ := bind_eq_ok hr
    obtain ⟨foot2, prefixes2, result2⟩ := pi_domain_state_footprint ih hc2 hi1 hP hscP hop hcap hscTerms
      (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1) prefixes1 withinP
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := pi_domain_stateBT ih hc2 hi1 hP hscP hop hcap hscTerms
      (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r3 with
    | Err err =>
      obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr'
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨foot1.trans foot2, prefixes2, fun _ h => by cases h⟩
    | Ok d =>
      obtain ⟨D, hD, hscD, hod, hatD⟩ := hq2 d rfl
      obtain ⟨D', hD', withinD⟩ := result2 d rfl
      cases Reads.functional hD' hD
      obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
      obtain ⟨guard, hguard, hr'⟩ := bind_eq_ok hr'
      cases prop with
      | false =>
        cases Result.ok_injective hguard
        cases Result.ok_injective hr'
        cases Result.ok_injective hr
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he; exact ⟨D, hD, withinD⟩⟩
      | true =>
        obtain ⟨⟨r4, en3⟩, hc3, hguard⟩ := bind_eq_ok hguard
        obtain ⟨foot3, prefixes3⟩ := propType en2 d _ hc3 G2 Δ2 D hi2 hD
          (hscD _ (hf02.depth ▸ hk)) (hod _ (LocalOrigin.allows_frameBT hu hf02)) n prefixes2 withinD
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.is_prop_type en2 d _ hc3 G2 Δ2 D hi2 hD
          (hscD _ (hf02.depth ▸ hk)) (hod _ (LocalOrigin.allows_frameBT hu hf02))
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r4 with
        | Err err =>
          obtain ⟨res'', herr, hguard⟩ := bind_eq_ok hguard
          cases Result.ok_injective herr
          cases Result.ok_injective hguard
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ h => by cases h⟩
        | Ok answer =>
          cases answer with
          | false =>
            obtain ⟨res'', herr, hguard⟩ := bind_eq_ok hguard
            obtain ⟨err, _, herr⟩ := bind_eq_ok herr
            cases Result.ok_injective herr
            cases Result.ok_injective hguard
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            cases Result.ok_injective h
            exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ h => by cases h⟩
          | true =>
            obtain ⟨res'', herr, hguard⟩ := bind_eq_ok hguard
            cases Result.ok_injective herr
            cases Result.ok_injective hguard
            cases Result.ok_injective hr'
            cases Result.ok_injective hr
            cases Result.ok_injective h
            exact ⟨(foot1.trans foot2).trans foot3, prefixes3, fun _ he => by
              cases he
              exact ⟨D, hD.mono hs3.toStoreExtends, withinD⟩⟩

/-- A successful dependent-field restriction records precisely its conditional evidence. -/
theorem projectionCheck_footprint {W names fs} (ih : CoreSpec W names fs)
    (propType : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    {self p prop iter out G Δ key o P n}
    (h : projectionCheckBT fs self p prop iter = ok out) (hi : Inv W G Δ names self)
    (hP : PiReadsBT (Rd.ofEngine names self) p P) (hscP : ScopedBy key P)
    (hop : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hscTerms : PiTermScopedBT W Δ p)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    StorePrefixInv W (Rd.ofEngine names self) → P.LocalPrefix W n →
    LocalFootprint n self (match out with | .inl p => p.1 | .inr p => p.2) ∧
      StorePrefixInv W (Rd.ofEngine names (match out with | .inl p => p.1 | .inr p => p.2)) := by
  intro prefixes within
  unfold projectionCheckBT at h
  cases prop with
  | false =>
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes⟩
  | true =>
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨foot1, prefixes1, result1⟩ := pi_domain_state_footprint ih hc1 hi hP hscP hop hcap hscTerms hk hu prefixes within
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := pi_domain_stateBT ih hc1 hi hP hscP hop hcap hscTerms hk hu
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1⟩
    | Ok d =>
      obtain ⟨D, hD, hscD, hod, hatD⟩ := hq1 d rfl
      obtain ⟨D', hD', withinD⟩ := result1 d rfl
      cases Reads.functional hD' hD
      obtain ⟨⟨r2, en2⟩, hc2, hr⟩ := bind_eq_ok hr
      obtain ⟨foot2, prefixes2⟩ := propType en1 d _ hc2 G1 Δ1 D hi1 hD
        (hscD _ (hf1.depth ▸ hk)) (hod _ (LocalOrigin.allows_frameBT hu hf1)) n prefixes1 withinD
      obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
      cases r2 with
      | Err err =>
        cases Result.ok_injective hr'
        cases Result.ok_injective hr
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2⟩
      | Ok b =>
        cases b with
        | false =>
          obtain ⟨err, _, hr'⟩ := bind_eq_ok hr'
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨foot1.trans foot2, prefixes2⟩
        | true =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨foot1.trans foot2, prefixes2⟩

/-- Field selection supplies a projected field and its conditional domain test,
or the closed unused placeholder, retaining the traversal iterator. -/
theorem projectionSelect_footprint {W names fs} (ih : CoreSpec W names fs)
    (propType : ScalarFootprintContract W names (Proof.Core.is_prop_type fs))
    (hunused : UnusedValueBT W names)
    {self p s n f prop uses iter out G Δ key o P S bound}
    (h : projectionSelectBT fs self p s n f prop uses iter = ok out)
    (hi : Inv W G Δ names self) (hP : PiReadsBT (Rd.ofEngine names self) p P)
    (hscP : ScopedBy key P) (hop : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hscTerms : PiTermScopedBT W Δ p)
    (hS : ReadsVal (Rd.ofEngine names self) s S) (hscS : ScopedBy key S)
    (hos : (G.handles.val s).Refines o) (hk : key Δ.depth) (hu : o.Allows Δ)
    (hnm : ∃ nm, Spec.CNameReads self.env n nm) :
    StorePrefixInv W (Rd.ofEngine names self) → P.LocalPrefix W bound → S.LocalPrefix W bound →
    match out with
    | .inl (en, _, a) => PrefixPost W names bound self (.Ok a, en)
    | .inr result => PrefixPost W names bound self result := by
  intro prefixes withinP withinS
  unfold projectionSelectBT at h
  cases uses with
  | false =>
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes, fun _ he => by cases he; exact ⟨.unused, (hunused self G Δ hi).1, trivial⟩⟩
  | true =>
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    have safeCheck := projectionCheck_footprint ih propType hr hi hP hscP hop hcap hscTerms hk hu prefixes withinP
    have hcheck := projectionCheck_specBT ih hr hi hP hscP hop hcap hscTerms hk hu
    cases res with
    | inr out1 =>
      obtain ⟨res', hr', h⟩ := bind_eq_ok h
      cases Result.ok_injective hr'
      cases Result.ok_injective h
      obtain ⟨G1, Δ1, _, _, _, _, result⟩ := hcheck
      exact ⟨safeCheck.1, safeCheck.2, fun v hv => (result v hv).elim⟩
    | inl res =>
      rcases res with ⟨en1, it⟩
      obtain ⟨hit, G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hcheck
      subst it
      obtain ⟨foot1, prefixes1⟩ := safeCheck
      obtain ⟨res', hr', h⟩ := bind_eq_ok h
      obtain ⟨⟨r2, en2⟩, hc2, hr'⟩ := bind_eq_ok hr'
      have hos1 : (G1.handles.val s).Refines o := by rw [hg1.valBT hS]; exact hos
      obtain ⟨foot2, prefixes2, result2⟩ := ih.project_footprint en1 s n f _ hc2 G1 Δ1 S hi1
        (hS.mono hs1) (hscS _ (hf1.depth ▸ hk)) (hos1 _ (LocalOrigin.allows_frameBT hu hf1))
        (hnm.imp fun _ h => hs1.cname h) bound prefixes1 withinS
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.project en1 s n f _ hc2 G1 Δ1 S hi1
        (hS.mono hs1) (hscS _ (hf1.depth ▸ hk)) (hos1 _ (LocalOrigin.allows_frameBT hu hf1)) (hnm.imp fun _ h => hs1.cname h)
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        cases Result.ok_injective hr'
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2, fun _ he => by cases he⟩
      | Ok a =>
        cases Result.ok_injective hr'
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2, result2⟩

end Kernel.Proof.Nbe
