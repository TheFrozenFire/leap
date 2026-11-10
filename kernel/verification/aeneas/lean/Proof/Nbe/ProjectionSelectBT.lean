import Proof.Nbe.ProjectionFinishBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The dependent-field restriction is checked only for a Prop source. -/
noncomputable def projectionCheckBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (p : nbe.Pi) (prop : Bool) (iter : core.ops.range.Range Std.U32) :
    Result (Sum (nbe.Engine × core.ops.range.Range Std.U32)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  if prop
  then
    do
    let (r2, self3) ← Proof.Core.pi_domain fs self p
    let s14 : _root_.Sum ((core.result.Result nbe.V
      nbe.Failure) × nbe.Engine) (nbe.Engine ×
      (core.ops.range.Range Std.U32)) ←
      match r2 with
      | core.result.Result.Ok p1 =>
        do
        let (r3, self4) ← Proof.Core.is_prop_type fs self3 p1
        let s15 : _root_.Sum ((core.result.Result nbe.V
          nbe.Failure) × _) _ ←
          match r3 with
          | core.result.Result.Ok p2 =>
            if p2
            then ok (Sum.inr (self4, iter))
            else
              do
              let e5 ←
                core.convert.IntoFrom.into
                  nbe.Failure.Insts.CoreConvertFromShared0Str
                  (toStr "projection depends on data in Prop")
              ok (Sum.inl (core.result.Result.Err e5, self4))
          | core.result.Result.Err e5 =>
            ok (Sum.inl (core.result.Result.Err e5, self4))
        match s15 with
        | Sum.inl _ => ok s15
        | Sum.inr _ => ok s15
      | core.result.Result.Err _ => ok (Sum.inl (r2, self3))
    match s14 with
    | Sum.inl p => ok (Sum.inr p)
    | Sum.inr p => ok (Sum.inl p)
  else ok (Sum.inl (self, iter))

/-- A used field is projected after its conditional Prop check; an unused field is skipped. -/
noncomputable def projectionSelectBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (p : nbe.Pi) (s : nbe.V) (n f : Std.U32) (prop uses : Bool) (iter : core.ops.range.Range Std.U32) :
    Result (Sum (nbe.Engine × core.ops.range.Range Std.U32 × nbe.V)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  if uses
  then
    do
    let s13 ←
      projectionCheckBT fs self p prop iter
    let s14 ←
      match s13 with
      | Sum.inl p =>
        do
        let (self3, r2) := p
        let (r3, self4) ← Proof.Core.project fs self3 s n f
        match r3 with
        | core.result.Result.Ok p1 => ok (Sum.inr (self4, r2, p1))
        | core.result.Result.Err _ => ok (Sum.inl (r3, self4))
      | Sum.inr p => ok (Sum.inl p)
    match s14 with
    | Sum.inl p => ok (Sum.inr p)
    | Sum.inr t => ok (Sum.inl t)
  else ok (Sum.inl (self, iter, nbe.UNUSED))

/-- A successful dependent-field restriction records precisely its conditional evidence. -/
theorem projectionCheck_specBT {W names fs} (ih : CoreSpec W names fs)
    {self p prop iter out G Δ key o P}
    (h : projectionCheckBT fs self p prop iter = ok out) (hi : Inv W G Δ names self)
    (hP : PiReadsBT (Rd.ofEngine names self) p P) (hscP : ScopedBy key P)
    (hop : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hscTerms : PiTermScopedBT W Δ p)
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    match out with
    | .inl (en, it) => it = iter ∧ EnginePost W names G Δ self (.Ok (), en)
        (fun Δ' G' _ _ => AtOrigin G' o Δ' fun Δ'' => prop = true →
          ∃ D, Derives W Δ'' (.dom P D) ∧ Derives W Δ'' (.propGuard prop D))
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold projectionCheckBT at h
  cases prop with
  | false =>
    cases Result.ok_injective h
    exact ⟨rfl, G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ he => by cases he⟩
  | true =>
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := pi_domain_stateBT ih hc1 hi hP hscP hop hcap hscTerms hk hu
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    cases r1 with
    | Err err =>
      cases Result.ok_injective hr
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok d =>
      obtain ⟨D, hD, hscD, hod, hatD⟩ := hq1 d rfl
      obtain ⟨⟨r2, en2⟩, hc2, hr⟩ := bind_eq_ok hr
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.is_prop_type en1 d _ hc2 G1 Δ1 D hi1 hD
        (hscD _ (hf1.depth ▸ hk)) (hod _ (LocalOrigin.allows_frameBT hu hf1))
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      obtain ⟨res', hr', hr⟩ := bind_eq_ok hr
      cases r2 with
      | Err err =>
        cases Result.ok_injective hr'
        cases Result.ok_injective hr
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
      | Ok b =>
        cases b with
        | false =>
          obtain ⟨err, _, hr'⟩ := bind_eq_ok hr'
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
        | true =>
          cases Result.ok_injective hr'
          cases Result.ok_injective hr
          cases Result.ok_injective h
          have hd := (hatD.grow hg2.locals).frameBT hf2
          have hp := (hq2 true rfl).restrict hod
          exact ⟨rfl, G2, Δ2, hg02, hf02, hi2, hs02, fun _ he => by
            cases he
            exact fun Δ'' hc ho hps hs _ =>
              ⟨D, hd Δ'' hc ho hps hs, .guardProp (hp Δ'' hc ho hps hs)⟩⟩

/-- Field selection supplies a projected field and its conditional domain test,
or the closed unused placeholder, retaining the traversal iterator. -/
theorem projectionSelect_specBT {W names fs} (ih : CoreSpec W names fs)
    (hunused : UnusedValueBT W names)
    {self p s n f prop uses iter out G Δ key o P S}
    (h : projectionSelectBT fs self p s n f prop uses iter = ok out)
    (hi : Inv W G Δ names self) (hP : PiReadsBT (Rd.ofEngine names self) p P)
    (hscP : ScopedBy key P) (hop : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hscTerms : PiTermScopedBT W Δ p)
    (hS : ReadsVal (Rd.ofEngine names self) s S) (hscS : ScopedBy key S)
    (hos : (G.handles.val s).Refines o) (hk : key Δ.depth) (hu : o.Allows Δ)
    (hnm : ∃ nm, Spec.CNameReads self.env n nm) :
    match out with
    | .inl (en, it, a) => it = iter ∧ EnginePost W names G Δ self (.Ok a, en)
        (fun Δ' G' => ValOut key o (fun Δ'' A =>
          if uses then (prop = true → ∃ D, Derives W Δ'' (.dom P D) ∧
            Derives W Δ'' (.propGuard prop D)) ∧ Derives W Δ'' (.project S n f.val A)
          else A = .unused) Δ' G')
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold projectionSelectBT at h
  cases uses with
  | false =>
    cases Result.ok_injective h
    obtain ⟨ha, hoa⟩ := hunused self G Δ hi
    exact ⟨rfl, G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _,
      fun _ he => by
        cases he
        exact ⟨.unused, ha, fun _ _ => trivial, by rw [hoa]; exact LocalOrigin.Refines.independent o,
          fun _ _ _ _ _ => rfl⟩⟩
  | true =>
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    have hcheck := projectionCheck_specBT ih hr hi hP hscP hop hcap hscTerms hk hu
    cases res with
    | inr out1 =>
      obtain ⟨res', hr', h⟩ := bind_eq_ok h
      cases Result.ok_injective hr'
      cases Result.ok_injective h
      exact hcheck
    | inl res =>
      rcases res with ⟨en1, it⟩
      obtain ⟨hit, G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hcheck
      subst it
      obtain ⟨res', hr', h⟩ := bind_eq_ok h
      obtain ⟨⟨r2, en2⟩, hc2, hr'⟩ := bind_eq_ok hr'
      have hos1 : (G1.handles.val s).Refines o := by rw [hg1.valBT hS]; exact hos
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.project en1 s n f _ hc2 G1 Δ1 S hi1
        (hS.mono hs1) (hscS _ (hf1.depth ▸ hk)) (hos1 _ (LocalOrigin.allows_frameBT hu hf1)) (hnm.imp fun _ h => hs1.cname h)
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        cases Result.ok_injective hr'
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
      | Ok a =>
        cases Result.ok_injective hr'
        cases Result.ok_injective h
        obtain ⟨A, hA, hscA, hoa, hatA⟩ := hq2 a rfl
        have hchecks := ((hq1 () rfl).growPredBT hg2.locals (fun _ _ hf h he => by
          obtain ⟨D, hd, hp⟩ := h he
          exact ⟨D, hd.locals_mono hf, hp.locals_mono hf⟩)).frameBT hf2
        have hproj := hatA.restrict hos1
        exact ⟨rfl, G2, Δ2, hg02, hf02, hi2, hs02, fun _ he => by
          cases he
          exact ⟨A, hA, fun k hk => hscA k (hscS k hk), hoa.trans hos1,
            fun Δ'' hc ho hp hs => ⟨hchecks Δ'' hc ho hp hs, hproj Δ'' hc ho hp hs⟩⟩⟩

end Kernel.Proof.Nbe
