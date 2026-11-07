import Proof.Nbe.InferConstPartsBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Constant guards leave the engine unchanged and supply checks only at full grade. -/
theorem inferConstGuard_specBT {W names} (hcheck : CheckConstantBT W names)
    {self check n l out G Δ us} (h : inferConstGuardBT self check n l = ok out)
    (hi : Inv W G Δ names self) (hl : (Rd.ofEngine names self).LvlsReads l us) :
    match out with
    | .inl en => en = self ∧ (check = true → ∃ d, W.decl n = some d ∧ d.Safe ∧ ∀ u ∈ us, Δ.Allows u)
    | .inr out => out.2 = self ∧ ∀ v, out.1 = .Ok v → False := by
  unfold inferConstGuardBT at h
  cases check with
  | false => cases Result.ok_injective h; exact ⟨rfl, fun h => by cases h⟩
  | true =>
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨hen, hchecked⟩ := hcheck self n l _ hc G Δ us hi hl
    change en = self at hen
    subst en
    cases r with
    | Ok unit =>
      cases Result.ok_injective h
      exact ⟨rfl, fun _ => hchecked rfl⟩
    | Err err =>
      cases Result.ok_injective h
      exact ⟨rfl, fun _ h => by cases h⟩

/-- Base-term cache insertion retains the inferred constant type and its evidence. -/
theorem inferConstFinish_specBT {W names}
    {self check e key t l out G Δ subst σ}
    (h : inferConstFinishBT self check e key t l (.Ok t) = ok out) (hi : Inv W G Δ names self)
    (hp : table.pack subst e = ok key)
    (hfact : ConstInferFactBT W G (Rd.ofEngine names self) subst e t l (if check then self.scope else 0#u32))
    (hval : ValOut σ.Below .independent (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ G (Rd.ofEngine names self) t) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below .independent (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferConstFinishBT at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  obtain ⟨storage, _, h⟩ := bind_eq_ok h
  obtain ⟨base, _, h⟩ := bind_eq_ok h
  split at h
  · cases check with
    | false =>
      obtain ⟨tab, htab, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hi1 := hi.insertConstInferBT hp hfact htab
      have hs1 := const_inferStoreExtendsBT (Rd.ofEngine names self) tab
      exact ⟨G, Δ, .refl _ _, .refl _, hi1, hs1, fun _ h => by
        cases h; obtain ⟨T, ht, hsc, ho, hev⟩ := hval
        exact ⟨T, ht.mono hs1, hsc, ho, hev⟩⟩
    | true =>
      obtain ⟨tab, htab, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hi1 := hi.insertConstInferBT hp hfact htab
      have hs1 := const_inferStoreExtendsBT (Rd.ofEngine names self) tab
      exact ⟨G, Δ, .refl _ _, .refl _, hi1, hs1, fun _ h => by
        cases h; obtain ⟨T, ht, hsc, ho, hev⟩ := hval
        exact ⟨T, ht.mono hs1, hsc, ho, hev⟩⟩
  · cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi, .refl _, fun _ h => by cases h; exact hval⟩

/-- A constant-cache miss imports and substitutes levels, checks safety at full
grade, and caches the evaluated declaration type for its substitution. -/
theorem inferConstMiss_specBT {W names fs} (ih : CoreSpec W names fs)
    (hlevels : ConstLevelsBT W names) (hsubst : SubstListBT W names) (hcheck : CheckConstantBT W names)
    {self check env e n tus key out G Δ σ subst}
    (h : inferConstMissBT fs self check env e n key = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Const n tus)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hsub : (Rd.ofEngine names self).SubstReads subst σ.subst) (hp : table.pack subst e = ok key) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below .independent (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferConstMissBT at h
  obtain ⟨⟨ls, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨us, haus, hi1, hs1, hls⟩ := hlevels self e n tus ls en1 G Δ hc1 hi hn
  obtain ⟨⟨l, en2⟩, hc2, h⟩ := bind_eq_ok h
  obtain ⟨hi2, hs2, hl⟩ := hsubst en1 env ls l en2 G Δ σ us hc2 hi1 (he.mono hs1) hls
  have hs02 := hs1.trans hs2
  obtain ⟨phase, hphase, h⟩ := bind_eq_ok h
  have hguard := inferConstGuard_specBT hcheck hphase hi2 hl
  cases phase with
  | inr errOut =>
    rcases errOut with ⟨err, en⟩
    obtain ⟨heq, herr⟩ := hguard
    change en = en2 at heq
    subst en
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hi2, hs02, fun t ht => False.elim (herr t ht)⟩
  | inl en3 =>
    obtain ⟨hen3, hchecked⟩ := hguard
    subst en3
    obtain ⟨⟨r, en4⟩, hc3, h⟩ := bind_eq_ok h
    obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := ih.const_type en2 n l _ hc3 G Δ (us.map (·.under σ)) hi2 hl
    have hg04 := (GhostExtends.refl G (Rd.ofEngine names self)).trans hg4 hs02
    have hs04 := hs02.trans hs4
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G4, Δ4, hg04, hf4, hi4, hs04, fun _ h => by cases h⟩
    | Ok t =>
      obtain ⟨T, ht, hsc, ho, hat⟩ := hq4 t rfl
      have hclosed : Closed T := fun k => hsc k trivial
      have horig : G4.handles.val t = .independent := LocalOrigin.refines_independentBT Δ4 ho
      have hct := hat.evidence trivial
      have hchecked4 : check = true → ∃ d, W.decl n = some d ∧ d.Safe ∧ ∀ u ∈ us.map (·.under σ), Δ4.Allows u := by
        intro hc
        obtain ⟨d, hd, hsafe, hu⟩ := hchecked hc
        exact ⟨d, hd, hsafe, fun u hm => by simpa only [Ctx.Allows, hf4.extends_.params] using hu u hm⟩
      have hfact := constInferFactBT hi4 (hs04.subst hsub) hn haus (hs4.lvls hl) ht hclosed horig hct hchecked4
      have hval : ValOut σ.Below .independent (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ4 G4 (Rd.ofEngine names en4) t :=
        ⟨T, ht, fun k _ => hclosed k, ho, inferConstAtBT hn haus hct hchecked4⟩
      obtain ⟨G5, Δ5, hg5, hf5, hi5, hs5, hq5⟩ := inferConstFinish_specBT h hi4 hp hfact hval
      exact ⟨G5, Δ5, hg04.trans hg5 hs04, hf4.trans hf5, hi5, hs04.trans hs5, hq5⟩

end Kernel.Proof.Nbe
