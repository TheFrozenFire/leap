import Proof.Nbe.ProjectionTypeBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Application-traversal evidence persists as local declarations grow. -/
theorem InferAppsBT.locals_mono {W Δ Δ' g σ tc args T}
    (h : InferAppsBT W Δ g σ tc args T) (hf : FrameExtends Δ Δ') :
    InferAppsBT W Δ' g σ tc args T := by
  induction h with
  | done hm => exact .done (hm.locals_mono hf)
  | uses hm hw hp hu hc he hi hr ihr =>
    exact .uses (hm.locals_mono hf) (hw.locals_mono hf) hp hu
      (fun hg => ⟨(hc hg).1.locals_mono hf, (hc hg).2.1.locals_mono hf,
        (hc hg).2.2.imp (·.locals_mono hf) (·.locals_mono hf)⟩)
      (he.locals_mono hf) (hi.locals_mono hf) ihr
  | avoids hm hw hp hu hc hi hr ihr =>
    exact .avoids (hm.locals_mono hf) (hw.locals_mono hf) hp hu
      (fun hg => ⟨(hc hg).1.locals_mono hf, (hc hg).2.1.locals_mono hf,
        (hc hg).2.2.imp (·.locals_mono hf) (·.locals_mono hf)⟩)
      (hi.locals_mono hf) ihr

/-- The checking phase of one syntactic application. -/
noncomputable def inferArgCheckBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (p : nbe.Pi) (e : Std.U32) (env : nbe.EnvId) (a : Std.U32) (check : Bool)
    (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U32)) :
    Result (Sum (nbe.Engine × core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U32))
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  if check
  then
    do
    let (r1, self2) ← Proof.Core.pi_domain fs self p
    let s2 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) ×
      _) _ ←
      match r1 with
      | core.result.Result.Ok val1 =>
        do
        let (r2, self3) ← Proof.Core.check_argument fs self2 e env a val1
        match r2 with
        | core.result.Result.Ok _ => ok (Sum.inr (self3, iter))
        | core.result.Result.Err e2 =>
          ok (Sum.inl (core.result.Result.Err e2, self3))
      | core.result.Result.Err _ => ok (Sum.inl (r1, self2))
    match s2 with
    | Sum.inl p => ok (Sum.inr p)
    | Sum.inr p => ok (Sum.inl p)
  else ok (Sum.inl (self, iter))

/-- Argument checking preserves errors and the full-grade inference/conversion premises. -/
theorem inferArgCheck_specBT {W names fs} (ih : CoreSpec W names fs)
    {self p e env a check iter out G Δ σ P key o}
    (h : inferArgCheckBT fs self p e env a check iter = ok out) (hi : Inv W G Δ names self)
    (hp : PiReadsBT (Rd.ofEngine names self) p P) (hscP : ScopedBy key P)
    (hop : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hscTerms : PiTermScopedBT W Δ p)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscE : ∀ k, key k → σ.Below k)
    (hoe : (G.handles.env env).Refines o) (hoa : (termOrigin W Δ a).Refines o)
    (hsa : TermScoped W Δ.termLocals.length a) (hk : key Δ.depth) (hu : o.Allows Δ) :
    match out with
    | .inl (en, it) => it = iter ∧ EnginePost W names G Δ self (.Ok (), en)
        (fun Δ' G' _ _ => AtOrigin G' o Δ' fun Δ'' => check = true →
          ∃ D ta, Derives W Δ'' (.dom P D) ∧ InferD W Δ'' .full σ a ta ∧ (ConvD W Δ'' D ta ∨ ConvD W Δ'' ta D))
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold inferArgCheckBT at h
  cases check with
  | false =>
    cases Result.ok_injective h
    exact ⟨rfl, G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ h => by cases h⟩
  | true =>
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := pi_domain_stateBT ih hc1 hi hp hscP hop hcap hscTerms hk hu
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok dom =>
      obtain ⟨D, hD, hscD, hod, hatD⟩ := hq1 dom rfl
      obtain ⟨⟨r2, en2⟩, hc2, hr⟩ := bind_eq_ok hr
      have hoe1 : (G1.handles.env env).Refines o := by rw [hg1.envBT he]; exact hoe
      have hoa1 : (termOrigin W Δ1 a).Refines o := by rw [termOrigin_frameBT hf1]; exact hoa
      have hoarg : ((G1.termOrigin W Δ1 env a).join (G1.handles.val dom)).Refines o :=
        LocalOrigin.Refines.join (LocalOrigin.Refines.join hoe1 hoa1) hod
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.check_argument en1 e env a dom _ hc2 G1 Δ1 σ D
        hi1 (he.mono hs1) hD (hscE _ (hf1.depth ▸ hk)) (hscD _ (hf1.depth ▸ hk))
        (hoe1 _ (LocalOrigin.allows_frameBT hu hf1)) (hod _ (LocalOrigin.allows_frameBT hu hf1))
        (by rw [hf1.termLocals]; exact hsa)
      cases r2 with
      | Err err =>
        cases Result.ok_injective hr
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ h => by cases h⟩
      | Ok unit =>
        cases Result.ok_injective hr
        cases Result.ok_injective h
        have hd := (hatD.grow hg2.locals).frameBT hf2
        have ha := (hq2 unit rfl).restrict hoarg
        exact ⟨rfl, G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ he => by
          cases he
          exact fun Δ'' hc ho hp hs _ =>
            let ⟨ta, ht, hv⟩ := ha Δ'' hc ho hp hs
            ⟨D, ta, hd Δ'' hc ho hp hs, ht, hv⟩⟩

/-- Only a binder-used syntactic argument is evaluated. -/
noncomputable def inferArgEvalBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (env : nbe.EnvId) (a : Std.U32) (uses : Bool) :
    Result (Sum (nbe.Engine × nbe.V) (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  if uses
  then
    do
    let (r1, self4) ← Proof.Core.eval fs self env a
    match r1 with
    | core.result.Result.Ok val1 => ok (Sum.inl (self4, val1))
    | core.result.Result.Err _ => ok (Sum.inr (r1, self4))
  else ok (Sum.inl (self, nbe.UNUSED))

/-- Used arguments carry evaluation evidence; skipped arguments are the unused value. -/
theorem inferArgEval_specBT {W names fs} (ih : CoreSpec W names fs) (hunused : UnusedValueBT W names)
    {self env a uses out G Δ σ key o}
    (h : inferArgEvalBT fs self env a uses = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscE : ∀ k, key k → σ.Below k)
    (hoe : (G.handles.env env).Refines o) (hoa : (termOrigin W Δ a).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) (hterms : TermScoped W Δ.termLocals.length a) :
    match out with
    | .inl (en, v) => EnginePost W names G Δ self (.Ok v, en)
        (fun Δ' G' => ValOut key o (fun Δ'' A => if uses then EvalD W Δ'' σ a A else A = .unused) Δ' G')
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold inferArgEvalBT at h
  cases uses with
  | false =>
    cases Result.ok_injective h
    obtain ⟨hr, ho⟩ := hunused self G Δ hi
    exact ⟨G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _, fun _ he => by
      cases he
      exact ⟨.unused, hr, fun _ _ => trivial, by rw [ho]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ _ _ => rfl⟩⟩
  | true =>
    obtain ⟨⟨r, en⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ih.eval self env a _ hc G Δ σ hi he (hscE _ hk) (hoe _ hu) hterms
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok v =>
      cases Result.ok_injective h
      obtain ⟨A, hA, hscA, hoA, hatA⟩ := hq1 v rfl
      have ho : (G.termOrigin W Δ env a).Refines o := LocalOrigin.Refines.join hoe hoa
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ he => by
        cases he
        exact ⟨A, hA, fun k hk => hscA k (hscE k hk), hoA.trans ho, hatA.restrict ho⟩⟩

end Kernel.Proof.Nbe
