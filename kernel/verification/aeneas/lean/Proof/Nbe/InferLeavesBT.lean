import Proof.Nbe.InferBranchesBT
import Proof.Nbe.StructuralNames

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A successful bound lookup selects a cell at the environment's bound and origin. -/
theorem inferBound_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e view i out G Δ σ}
    (h : inferBoundBranchBT fs self check env e view i = ok out) (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (hn : W.node e = some (.Bound i))
    (he : EnvRep (Rd.ofEngine names self) env σ) (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  cases Result.ok_injective hv
  unfold inferBoundBranchBT at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by cases h⟩
  | Ok a =>
    obtain ⟨⟨A, hcell, hA⟩, hoA⟩ := lookup_spec hi.handles hr he
    have hba := hb.cell hcell
    have hua := hoA _ hu
    have hpost : EnginePost W names G Δ self out (fun Δ' G' =>
        ValOut A.Below (G.handles.val a) (fun Δ'' T => VTypeD W Δ'' (if check then .full else .io) A T) Δ' G') := by
      cases check with
      | false => exact ih.value_type self a out h G Δ A hi hA hba hua
      | true => exact ih.checked_type self a out h G Δ A hi hA hba hua
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
    have ho : (G.handles.val a).Refines (G.termOrigin W Δ env e) := hoA.trans (LocalOrigin.Refines.join_left _ _)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
    obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 t ht
    exact ⟨T, hT, fun k hk => hscT k (hk.cell hcell), hoT.trans ho,
      (hatT.restrict ho).mono fun _ ht => .inferBound hn hcell ht⟩

/-- Free-variable inference reads the current local and uses infer-only value typing. -/
theorem inferFree_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e i out G Δ σ}
    (h : inferFreeBranchBT fs self check env e i = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Free i)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferFreeBranchBT at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := (localLookup_of_coreBT ih) self i _ G Δ hc1 hi
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok v =>
    obtain ⟨l, hl, hsc, ho, hatl⟩ := hq1 v rfl
    have hdep : (termOrigin W Δ e) = .dependent Δ.context := by simp [termOrigin, HasFree.free hn]
    have hop : (LocalOrigin.dependent Δ.context).Refines (G.termOrigin W Δ env e) := by
      unfold Ghost.termOrigin; rw [hdep]; exact LocalOrigin.Refines.join_right hu rfl
    have hu1 : (LocalOrigin.dependent Δ.context).Allows Δ1 := by simpa [LocalOrigin.Allows, hf1.context]
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.value_type en1 v _ h G1 Δ1 (l.code i.val) hi1 hl (hsc _) (ho _ hu1)
    have hloc := (hatl.growPredBT hg2.locals (fun _ _ hf hl => hf.locals _ _ hl)).frameBT hf2
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun t ht => ?_⟩
    obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq2 t ht
    have ht := hatT.restrict ho
    exact ⟨T, hT, fun k _ => hscT k (hsc k), (hoT.trans ho).trans hop,
      fun Δ'' hc ho hp hs => .inferFree hn (hloc.restrict hop Δ'' hc ho hp hs) ((ht.restrict hop) Δ'' hc ho hp hs)⟩

/-- Sort inference imports and substitutes its level, checks parameter support
at full grade, and returns the successor sort. -/
theorem inferSort_specBT {W names fs} (himport : ImportLevelBT W names) (hsubst : SubstLevelBT W names)
    (hallowed : LevelAllowedBT W names) (huniv : UniverseConstructorsBT W names) (hsort : SortValueBT W names)
    {self check env e j out G Δ σ}
    (h : inferSortBranchBT fs self check env e j = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Sort j)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferSortBranchBT at h
  obtain ⟨⟨l1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨u, hlu, hi1, hs1, hl1⟩ := himport self j l1 en1 G Δ hc1 hi
  obtain ⟨⟨l2, en2⟩, hc2, h⟩ := bind_eq_ok h
  obtain ⟨hi2, hs2, hl2⟩ := hsubst en1 env l1 l2 en2 G Δ σ u hc2 hi1 (he.mono hs1) hl1
  have finish : ∀ check out,
      (do let (l3, univ) ← term.Universes.succ en2.s.u l2
          let (v, en3) ← nbe.Engine.sort { en2 with s := { en2.s with u := univ } } l3
          ok (core.result.Result.Ok v, en3)) = ok out →
      (check = true → Δ.Allows (u.under σ)) →
      EnginePost W names G Δ self out (fun Δ' G' =>
        ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
    intro check out h ha
    obtain ⟨⟨l3, univ⟩, hc3, h⟩ := bind_eq_ok h
    obtain ⟨hi3, hs3, hl3⟩ := huniv.1 en2 l2 l3 univ G Δ (u.under σ) hc3 hi2 hl2
    obtain ⟨⟨v, en3⟩, hc4, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := hsort _ l3 v en3 G Δ (u.under σ).succ hc4 hi3 hl3
    have hs03 := (hs1.trans hs2).trans hs3
    refine ⟨G4, Δ4, (GhostExtends.refl G (Rd.ofEngine names self)).trans hg4 hs03, hf4, hi4, hs03.trans hs4, fun t ht => ?_⟩
    obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq4 t ht
    have hcode := hatT.here hi4.current trivial
    subst T
    exact ⟨_, hT, fun _ _ => trivial, hoT.trans (LocalOrigin.Refines.independent _),
      fun Δ'' hc ho hp hs => .inferSort hn hlu (by
        intro hg
        have hc : check = true := by cases check <;> simp_all
        have hparams : Δ''.params = Δ.params := hp.trans hf4.extends_.params
        simpa only [Ctx.Allows, hparams] using ha hc) rfl⟩
  cases check with
  | false => exact finish false out h (fun h => by cases h)
  | true =>
    obtain ⟨b, hc3, h⟩ := bind_eq_ok h
    cases b with
    | false =>
      obtain ⟨err, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G, Δ, .refl _ _, .refl _, hi2, hs1.trans hs2, fun _ h => by cases h⟩
    | true => exact finish true out h (fun _ => hallowed en2 l2 G Δ (u.under σ) hi2 hl2 hc3)

/-- Natural literals obtain the known Nat type without additional checking. -/
theorem inferNat_specBT {W names fs} (hnamed : NamedEmptyBT W names)
    {self check env e view b out G Δ σ}
    (h : inferNatBranchBT fs self check env e view = ok out) (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (hn : W.node e = some (.Nat b))
    (he : EnvRep (Rd.ofEngine names self) env σ) (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferNatBranchBT at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by cases h⟩
  | Ok n =>
    have hk := (knownConstant_of_worldBT W names) self view self.known.nat (toStr "Nat") n G Δ hv hr hi
    rw [← hi.world.known] at hk
    obtain ⟨ls, hls, h⟩ := bind_eq_ok h
    simp only [lift, Std.Array.empty, Array.to_slice] at hls
    cases Result.ok_injective hls
    obtain ⟨⟨v, en⟩, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hnamed self n _ v en G Δ hc rfl hi (hi.world.declaredName hk.2)
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => ?_⟩
    obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 t ht
    exact ⟨T, hT, fun k _ => hscT k trivial, hoT.trans (LocalOrigin.Refines.independent _),
      (hatT.restrict (LocalOrigin.Refines.independent _)).mono fun _ ht => .inferNat hn hk ht⟩

/-- String inference interns the literal and delegates to the checked string-type body. -/
theorem inferStr_specBT {W names fs} (ih : CoreSpec W names fs) (hlit : StringLiteralBT W names)
    {self check env e s out G Δ σ}
    (h : inferStrBranchBT fs self check env e = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Str s)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferStrBranchBT at h
  obtain ⟨⟨v, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hlit self e s v en1 G Δ hc1 hi hn
  obtain ⟨A, hA, hscA, hoA, hatA⟩ := hq1 v rfl
  have hcode := hatA.here hi1.current trivial
  subst A
  obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.string_type en1 v check _ h G1 Δ1 e hi1 hA trivial (hoA _ trivial)
  refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun t ht => ?_⟩
  obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq2 t ht
  have ho : (G1.handles.val v).Refines (G.termOrigin W Δ env e) := hoA.trans (LocalOrigin.Refines.independent _)
  exact ⟨T, hT, fun k _ => hscT k trivial, hoT.trans ho,
    (hatT.restrict ho).mono fun _ ht => .inferStr hn ht⟩

end Kernel.Proof.Nbe
