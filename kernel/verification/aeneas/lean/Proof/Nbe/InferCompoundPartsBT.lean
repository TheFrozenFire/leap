import Proof.Nbe.InferAppsBT
import Proof.Inductive.WorldClosure
import Proof.Nbe.UnderInferLam
import Proof.Nbe.UnderInferPi

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The generated inference branch for a app node. -/
noncomputable def inferAppBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (view : nbe.View) :
    Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  let buf := Array.repeat 16#usize 0#u32
  let ((head, args), _) ←
    nbe.View.peel_apps view e buf (alloc.vec.Vec.new Std.U32)
  let (r, self1) ← Proof.Core.infer fs self check1 env1 head
  match r with
  | core.result.Result.Ok val =>
    let i ← core.slice.Slice.iter args
    let iter ←
      core.iter.traits.iterator.Iterator.rev.trait_default
        (core.iter.traits.iterator.IteratorSliceIter Std.U32)
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
        Std.U32) i
    let s : _root_.Sum ((core.result.Result nbe.V nbe.Failure) ×
      nbe.Engine) ((core.result.Result nbe.V nbe.Failure) × nbe.Engine) ←
      Proof.Core.infer_compound_loop fs iter self1 check1 env1 e head args
        (nbe.Ty.Value val) self.env
    match s with
    | Sum.inl p => ok p
    | Sum.inr p => ok p
  | core.result.Result.Err _ => ok (r, self1)

/-- The optional lambda-domain check retains the binder syntax. -/
noncomputable def inferLamGuardBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (dom body : Std.U32) :
    Result (Sum (nbe.Engine × Std.U32 × Std.U32) (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  if check1
  then
    do
    let (r, self1) ← Proof.Core.infer fs self true env1 dom
    match r with
    | core.result.Result.Ok val =>
      let (r1, self2) ← Proof.Core.sort_level fs self1 val
      match r1 with
      | core.result.Result.Ok _ => ok (Sum.inl (self2, dom, body))
      | core.result.Result.Err e1 =>
        ok (Sum.inr (core.result.Result.Err e1, self2))
    | core.result.Result.Err _ => ok (Sum.inr (r, self1))
  else ok (Sum.inl (self, dom, body))

/-- The generated inference branch for a lam node. -/
noncomputable def inferLamBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (dom body : Std.U32) :
    Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  let s : _root_.Sum _ ((core.result.Result nbe.V nbe.Failure) × _) ←
    inferLamGuardBT fs self check1 env1 dom body
  match s with
  | Sum.inl t =>
    let (self1, dom1, body1) := t
    let (r, self2) ← Proof.Core.eval fs self1 env1 dom1
    match r with
    | core.result.Result.Ok val =>
      if check1
      then
        let (r1, self3) ←
          nbe.Engine.under
            ({
              call_once :=
                Proof.Core.infer_compound.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultVFailure.call_once fs
              } :
              core.ops.function.FnOnce
              nbe.Engine.infer_compound.closure
              (nbe.Engine
              ×
              nbe.V)
              ((core.result.Result
              nbe.V
              nbe.Failure)
              ×
              nbe.Engine)) self2 val (env1, body1)
        match r1 with
        | core.result.Result.Ok _ =>
          let (v1, self4) ←
            nbe.Engine.push self3 (nbe.Val.LamType val env1 body1)
          ok (core.result.Result.Ok v1, self4)
        | core.result.Result.Err _ => ok (r1, self3)
      else
        let (v1, self3) ←
          nbe.Engine.push self2 (nbe.Val.LamType val env1 body1)
        ok (core.result.Result.Ok v1, self3)
    | core.result.Result.Err _ => ok (r, self2)
  | Sum.inr p => ok p

/-- The generated inference branch for a pi node. -/
noncomputable def inferPiBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (dom body : Std.U32) :
    Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  let (r, self1) ← Proof.Core.infer fs self check1 env1 dom
  match r with
  | core.result.Result.Ok val =>
    let (r1, self2) ← Proof.Core.sort_level fs self1 val
    match r1 with
    | core.result.Result.Ok val1 =>
      let (r2, self3) ← Proof.Core.eval fs self2 env1 dom
      match r2 with
      | core.result.Result.Ok val2 =>
        let (r3, self4) ←
          nbe.Engine.under
            ({
              call_once :=
                Proof.Core.infer_compound.closure_1.Insts.CoreOpsFunctionFnOncePairMut5EngineVResultU32Failure.call_once fs
              } :
              core.ops.function.FnOnce
              nbe.Engine.infer_compound.closure_1
              (nbe.Engine
              ×
              nbe.V)
              ((core.result.Result
              Std.U32
              nbe.Failure)
              ×
              nbe.Engine)) self3 val2 (env1, check1, body)
        match r3 with
        | core.result.Result.Ok val3 =>
          let (l, u) ← term.Universes.imax self4.s.u val1 val3
          let (v1, self5) ←
            nbe.Engine.sort { self4 with s := { self4.s with u } } l
          ok (core.result.Result.Ok v1, self5)
        | core.result.Result.Err e1 => ok (core.result.Result.Err e1, self4)
      | core.result.Result.Err _ => ok (r2, self3)
    | core.result.Result.Err e1 => ok (core.result.Result.Err e1, self2)
  | core.result.Result.Err _ => ok (r, self1)

/-- The optional annotation and conversion checks for a let binding. -/
noncomputable def inferLetGuardBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (ty value body : Std.U32) :
    Result (Sum (nbe.Engine × Std.U32 × Std.U32) (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
    if check1
    then
      do
      let (r, self1) ← Proof.Core.infer fs self true env1 ty
      match r with
      | core.result.Result.Ok val =>
        let (r1, self2) ← Proof.Core.sort_level fs self1 val
        match r1 with
        | core.result.Result.Ok _ =>
          let (r2, self3) ← Proof.Core.infer fs self2 true env1 value
          match r2 with
          | core.result.Result.Ok val1 =>
            let (r3, self4) ← Proof.Core.eval fs self3 env1 ty
            match r3 with
            | core.result.Result.Ok val2 =>
              let (r4, self5) ← Proof.Core.conv_types fs self4 val2 val1
              match r4 with
              | core.result.Result.Ok val3 =>
                if val3
                then ok (Sum.inl (self5, value, body))
                else
                  let e1 ←
                    core.convert.IntoFrom.into
                      nbe.Failure.Insts.CoreConvertFromShared0Str (toStr
                      "let value type mismatch")
                  ok (Sum.inr (core.result.Result.Err e1, self5))
              | core.result.Result.Err e1 =>
                ok (Sum.inr (core.result.Result.Err e1, self5))
            | core.result.Result.Err _ => ok (Sum.inr (r3, self4))
          | core.result.Result.Err _ => ok (Sum.inr (r2, self3))
        | core.result.Result.Err e1 =>
          ok (Sum.inr (core.result.Result.Err e1, self2))
      | core.result.Result.Err _ => ok (Sum.inr (r, self1))
    else ok (Sum.inl (self, value, body))

/-- The generated inference branch for a let node. -/
noncomputable def inferLetBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (ty value body : Std.U32) :
    Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  let s : _root_.Sum _ ((core.result.Result nbe.V nbe.Failure) × _) ←
    inferLetGuardBT fs self check1 env1 ty value body
  match s with
  | Sum.inl t =>
    let (self1, value1, body1) := t
    let (r, self2) ← Proof.Core.eval fs self1 env1 value1
    match r with
    | core.result.Result.Ok val =>
      let (inner, self3) ← nbe.Engine.extend self2 env1 val
      Proof.Core.infer fs self3 check1 inner body1
    | core.result.Result.Err _ => ok (r, self2)
  | Sum.inr p => ok p

/-- The generated inference branch for a proj node. -/
noncomputable def inferProjBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (check1 : Bool) (env1 : nbe.EnvId) (e : Std.U32) (n1 i s : Std.U32) :
    Result (core.result.Result nbe.V nbe.Failure × nbe.Engine) := do
  let (r, self1) ← Proof.Core.infer fs self check1 env1 s
  match r with
  | core.result.Result.Ok val =>
    let (r1, self2) ← Proof.Core.eval fs self1 env1 s
    match r1 with
    | core.result.Result.Ok val1 =>
      Proof.Core.projection_type fs self2 val1 val n1 i check1
    | core.result.Result.Err _ => ok (r1, self2)
  | core.result.Result.Err _ => ok (r, self1)

/-- Peeling and application traversal reconstruct the complete application's inference. -/
theorem inferApp_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e view out G Δ σ}
    (h : inferAppBT fs self check env e view = ok out) (hi : Inv W G Δ names self)
    (hv : nbe.Engine.view self = ok view) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  unfold inferAppBT at h
  obtain ⟨⟨⟨head, args⟩, rest⟩, hp, h⟩ := bind_eq_ok h
  have hpath := (peelApps_of_worldBT W names) self view e _ G Δ hv hp hi
  have ho := hpath.origins (Δ := Δ)
  let o := G.termOrigin W Δ env e
  have huO : o.Allows Δ := LocalOrigin.join_allows hu (termOrigin_allows W Δ e)
  have hoe : (G.handles.env env).Refines o := LocalOrigin.Refines.join_left _ _
  have hohead : (termOrigin W Δ head).Refines o := ho.1.trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := infer_stateBT ih hc1 hi he (fun _ h => h) hoe hohead hb huO (hpath.scoped hterms).1
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok t =>
    obtain ⟨T, hT, hscT, hot, hatT⟩ := hq1 t rfl
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    simp only [core.slice.Slice.iter] at hit
    cases Result.ok_injective hit
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default] at hiter
    cases Result.ok_injective hiter
    obtain ⟨res, hloop, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.infer_compound_loop _ en1 check env e head args (.Value t) self.env res hloop
      G1 Δ1 σ σ.Below o (.value T) hi1 (he.mono hs1) (fun _ h => h)
      (by rw [hg1.envBT he]; exact hoe) (hf1.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf1)
      (.value hT hscT hot) (fun a ha => by
        rw [termOrigin_frameBT hf1]
        exact (ho.2 a (by simpa using ha)).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e)))
      (fun a ha => by rw [hf1.termLocals]; exact (hpath.scoped hterms).2 a (by simpa using ha))
    have heq : inferLoopResultBT res = out := by cases res <;> exact Result.ok_injective h
    subst out
    have hhead := (hatT.grow hg2.locals).frameBT hf2
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun t ht => ?_⟩
    obtain ⟨U, hU, hscU, hou, hatU⟩ := hq2 t ht
    exact ⟨U, hU, hscU, hou, fun Δ'' hc ho hp hs =>
      hpath.infer (by simpa using hatU Δ'' hc ho hp hs)
        (fun V hm => by cases hm; exact hhead Δ'' hc ho hp hs)⟩

/-- Projection inference retains the inferred structure type and evaluated subject. -/
theorem inferProj_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e n i s out G Δ σ}
    (h : inferProjBT fs self check env e n i s = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Proj n i s)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  let o := G.termOrigin W Δ env e
  have huO : o.Allows Δ := LocalOrigin.join_allows hu (termOrigin_allows W Δ e)
  have hoe : (G.handles.env env).Refines o := LocalOrigin.Refines.join_left _ _
  have hos : (termOrigin W Δ s).Refines o :=
    (termOrigin_childBT hn (by simp [nodeChildren])).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  unfold inferProjBT at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := infer_stateBT ih hc1 hi he (fun _ h => h) hoe hos hb huO (by term_scopeBT)
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok st =>
    obtain ⟨T, hT, hscT, hot, hatT⟩ := hq1 st rfl
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := eval_stateBT ih hc2 hi1 (he.mono hs1) (fun _ h => h)
      (by rw [hg1.envBT he]; exact hoe) (by rw [termOrigin_frameBT hf1]; exact hos)
      (hf1.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf1) (by rw [hf1.termLocals]; term_scopeBT)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
    | Ok sv =>
      obtain ⟨S, hS, hscS, hos, hatS⟩ := hq2 sv rfl
      have hot2 : (G2.handles.val st).Refines o := by rw [hg2.valBT hT]; exact hot
      obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.projection_type en2 sv st n i check _ h G2 Δ2 S T hi2 hS (hT.mono hs2)
        (hscS _ (hf02.depth ▸ hb)) (hscT _ (hf02.depth ▸ hb))
        (hos _ (LocalOrigin.allows_frameBT huO hf02)) (hot2 _ (LocalOrigin.allows_frameBT huO hf02))
      have htype := ((hatT.grow hg2.locals).grow hg3.locals).frameBT (hf2.trans hf3)
      have hval := (hatS.grow hg3.locals).frameBT hf3
      have hopair : (G2.pairOrigin sv st).Refines o := LocalOrigin.Refines.join hos hot2
      refine ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, fun t ht => ?_⟩
      obtain ⟨U, hU, hscU, hou, hatU⟩ := hq3 t ht
      exact ⟨U, hU, fun k hk => hscU k ⟨hscS k hk, hscT k hk⟩, hou.trans hopair,
        fun Δ'' hc ho hp hs => .inferProj hn (htype Δ'' hc ho hp hs) (hval Δ'' hc ho hp hs)
          (hatU.restrict hopair Δ'' hc ho hp hs)⟩

/-- The lambda-domain guard records inference and the sort test when checking. -/
theorem inferLamGuard_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env dom body out G Δ σ o} {key : Nat → Prop}
    (h : inferLamGuardBT fs self check env dom body = ok out) (hi : Inv W G Δ names self)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscE : ∀ k, key k → σ.Below k)
    (hoe : (G.handles.env env).Refines o) (hot : (termOrigin W Δ dom).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) (hterms : TermScoped W Δ.termLocals.length dom) :
    match out with
    | .inl (en, d, b) => d = dom ∧ b = body ∧ EnginePost W names G Δ self (.Ok (), en)
        (fun Δ' G' _ _ => AtOrigin G' o Δ' fun Δ'' => check = true →
          ∃ T u, InferD W Δ'' .full σ dom T ∧ WhnfD W Δ'' T (.sort u))
    | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False) := by
  unfold inferLamGuardBT at h
  cases check with
  | false =>
    cases Result.ok_injective h
    exact ⟨rfl, rfl, G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ he => by cases he⟩
  | true =>
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := infer_stateBT ih hc1 hi he hscE hoe hot hk hu (by term_scopeBT)
    cases r1 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok t =>
      obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 t rfl
      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.sort_level en1 t _ hc2 G1 Δ1 T hi1 hT
        (hscT _ (hf1.depth ▸ hk)) (hoT _ (LocalOrigin.allows_frameBT hu hf1))
      cases r2 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ h => by cases h⟩
      | Ok l =>
        cases Result.ok_injective h
        obtain ⟨u, hlu, hatu⟩ := hq2 l rfl
        have ht := (hatT.grow hg2.locals).frameBT hf2
        have hu := hatu.restrict hoT
        exact ⟨rfl, rfl, G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, fun _ he => by
          cases he
          exact fun Δ'' hc ho hp hs _ => ⟨T, u, ht Δ'' hc ho hp hs, hu Δ'' hc ho hp hs⟩⟩

/-- Interning an inferred lambda type preserves its derivation at the caller's origin. -/
theorem pushLamInfer_specBT {W names}
    {self d env body v en G Δ D σ key o g e}
    (h : nbe.Engine.push self (.LamType d env body) = ok (v, en))
    (hi : Inv W G Δ names self) (hd : ReadsVal (Rd.ofEngine names self) d D)
    (he : EnvRep (Rd.ofEngine names self) env σ) (hscD : ScopedBy key D)
    (hscE : ∀ k, key k → σ.Below k) (hod : (G.handles.val d).Refines o)
    (hoe : (G.handles.env env).Refines o) (hot : (termOrigin W Δ body).Refines o)
    (hk : key Δ.depth) (hu : o.Allows Δ) (hterms : TermScoped W Δ.termLocals.length body)
    (hroot : (W.node body).isSome)
    (hrel : AtOrigin G o Δ fun Δ'' => InferD W Δ'' g σ e (.lamType D σ body)) :
    EnginePost W names G Δ self (.Ok v, en) (fun Δ' G' =>
      ValOut key o (fun Δ'' T => InferD W Δ'' g σ e T) Δ' G') := by
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := pushLamType_of_invBT W names self d env body v en G Δ D σ h hi hd he
    (hscD _ hk) (hscE _ hk) (hod _ hu) (hoe _ hu) hterms hroot
  obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 v rfl
  have ho : (((G.handles.val d).join (G.handles.env env)).join (termOrigin W Δ body)).Refines o :=
    LocalOrigin.Refines.join (LocalOrigin.Refines.join hod hoe) hot
  have hterm := hatT.here hi1.current (LocalOrigin.allows_frameBT (LocalOrigin.join_allows
    (LocalOrigin.join_allows (hod _ hu) (hoe _ hu)) (termOrigin_allows W Δ body)) hf1)
  subst T
  exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ he => by
    cases he
    exact ⟨_, hT, fun k hk => hscT k ⟨hscD k hk, hscE k hk⟩, hoT.trans ho,
      (hrel.grow hg1.locals).frameBT hf1⟩⟩

/-- Lambda inference checks the domain and fresh body at full grade, and stores its captured type. -/
theorem inferLam_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e dom body out G Δ σ}
    (h : inferLamBT fs self check env e dom body = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Lam dom body)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  let o := G.termOrigin W Δ env e
  have huO : o.Allows Δ := LocalOrigin.join_allows hu (termOrigin_allows W Δ e)
  have hoe : (G.handles.env env).Refines o := LocalOrigin.Refines.join_left _ _
  have hod : (termOrigin W Δ dom).Refines o :=
    (termOrigin_childBT hn (by simp [nodeChildren])).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  have hob : (termOrigin W Δ body).Refines o :=
    (termOrigin_childBT hn (by simp [nodeChildren])).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  have hroot := Inductive.inv_closed hi e _ hn body (by simp [nodeChildren])
  unfold inferLamBT at h
  obtain ⟨phase, hphase, h⟩ := bind_eq_ok h
  have hp := inferLamGuard_specBT ih hphase hi he (fun _ h => h) hoe hod hb huO (by term_scopeBT)
  cases phase with
  | inr out1 =>
    cases Result.ok_injective h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun t ht => False.elim (hq1 t ht)⟩
  | inl phase =>
    rcases phase with ⟨en1, d, b⟩
    obtain ⟨hd, hb', G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hp
    subst d b
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := eval_stateBT ih hc2 hi1 (he.mono hs1) (fun _ h => h)
      (by rw [hg1.envBT he]; exact hoe) (by rw [termOrigin_frameBT hf1]; exact hod)
      (hf1.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf1) (by rw [hf1.termLocals]; term_scopeBT)
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
    | Ok domv =>
      obtain ⟨D, hD, hscD, hoD, hatD⟩ := hq2 domv rfl
      have hoe2 : (G2.handles.env env).Refines o := by rw [hg02.envBT he]; exact hoe
      have hob2 : (termOrigin W Δ2 body).Refines o := by rw [termOrigin_frameBT hf02]; exact hob
      cases check with
      | false =>
        obtain ⟨⟨v, en3⟩, hc3, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := pushLamInfer_specBT hc3 hi2 hD (he.mono hs02) hscD (fun _ h => h)
          hoD hoe2 hob2 (hf02.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf02) (by rw [hf02.termLocals]; term_scopeBT) hroot
          (hatD.mono fun _ hd => .lamIO hn hd (Agree.refl _ _ _))
        exact ⟨G3, Δ3, hg02.trans hg3 hs02, hf02.trans hf3, hi3, hs02.trans hs3, hq3⟩
      | true =>
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := under_infer_lam_spec W names fs ih.infer_compound_closure_call_once en2 domv env body _ hc3 G2 Δ2 D σ hi2 hD (he.mono hs02)
          (hscD _ (hf02.depth ▸ hb)) (hf02.depth ▸ hb) (hoD _ (LocalOrigin.allows_frameBT huO hf02))
          (hoe2 _ (LocalOrigin.allows_frameBT huO hf02)) (by rw [hf02.termLocals]; term_scopeBT)
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok unit =>
          obtain ⟨⟨v, en4⟩, hc4, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hoBody : (((G2.handles.val domv).join (G2.handles.env env)).join (termOrigin W Δ2 body)).Refines o :=
            LocalOrigin.Refines.join (LocalOrigin.Refines.join hoD hoe2) hob2
          have hbody := (hq3 unit rfl).restrict hoBody
          have hdom := (hatD.grow hg3.locals).frameBT hf3
          have hguard := ((hq1 () rfl).growPredBT (hg2.trans hg3 hs2).locals (fun _ _ hf h htrue => by
            obtain ⟨T, u, ht, hw⟩ := h htrue
            exact ⟨T, u, ht.locals_mono hf, hw.locals_mono hf⟩)).frameBT (hf2.trans hf3)
          obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := pushLamInfer_specBT hc4 hi3 (hD.mono hs3) (he.mono hs03) hscD (fun _ h => h)
            (by rw [hg3.valBT hD]; exact hoD) (by rw [hg03.envBT he]; exact hoe)
            (by rw [termOrigin_frameBT hf03]; exact hob) (hf03.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf03) (by rw [hf03.termLocals]; term_scopeBT) hroot
            (fun Δ'' hc ho hp hs => by
              obtain ⟨T, u, ht, hw⟩ := hguard Δ'' hc ho hp hs rfl
              obtain ⟨k, B, hDk, hσk, hB⟩ := hbody Δ'' hc ho hp hs
              exact .lamFull hn ht hw (hdom Δ'' hc ho hp hs) hσk hDk hB (Agree.refl _ _ _))
          exact ⟨G4, Δ4, hg03.trans hg4 hs03, hf03.trans hf4, hi4, hs03.trans hs4, hq4⟩

/-- Π inference checks both domain and body sort levels and returns their impredicative maximum. -/
theorem inferPi_specBT {W names fs} (ih : CoreSpec W names fs)
    {self check env e dom body out G Δ σ}
    (h : inferPiBT fs self check env e dom body = ok out) (hi : Inv W G Δ names self)
    (hn : W.node e = some (.Pi dom body)) (he : EnvRep (Rd.ofEngine names self) env σ)
    (hb : σ.Below Δ.depth) (hu : G.UsableEnv Δ env) (hterms : TermScoped W Δ.termLocals.length e) :
    EnginePost W names G Δ self out (fun Δ' G' =>
      ValOut σ.Below (G.termOrigin W Δ env e) (fun Δ'' T => InferD W Δ'' (if check then .full else .io) σ e T) Δ' G') := by
  let o := G.termOrigin W Δ env e
  have huO : o.Allows Δ := LocalOrigin.join_allows hu (termOrigin_allows W Δ e)
  have hoe : (G.handles.env env).Refines o := LocalOrigin.Refines.join_left _ _
  have hod : (termOrigin W Δ dom).Refines o :=
    (termOrigin_childBT hn (by simp [nodeChildren])).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  have hob : (termOrigin W Δ body).Refines o :=
    (termOrigin_childBT hn (by simp [nodeChildren])).trans (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
  unfold inferPiBT at h
  obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := infer_stateBT ih hc1 hi he (fun _ h => h) hoe hod hb huO (by term_scopeBT)
  cases r1 with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
  | Ok t =>
    obtain ⟨T, hT, hscT, hoT, hatT⟩ := hq1 t rfl
    obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
    obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.sort_level en1 t _ hc2 G1 Δ1 T hi1 hT
      (hscT _ (hf1.depth ▸ hb)) (hoT _ (LocalOrigin.allows_frameBT huO hf1))
    have hg02 := hg1.trans hg2 hs1
    have hf02 := hf1.trans hf2
    have hs02 := hs1.trans hs2
    cases r2 with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
    | Ok l1 =>
      obtain ⟨u, hlu, hatu⟩ := hq2 l1 rfl
      obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
      obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := eval_stateBT ih hc3 hi2 (he.mono hs02) (fun _ h => h)
        (by rw [hg02.envBT he]; exact hoe) (by rw [termOrigin_frameBT hf02]; exact hod)
        (hf02.depth ▸ hb) (LocalOrigin.allows_frameBT huO hf02) (by rw [hf02.termLocals]; term_scopeBT)
      have hg03 := hg02.trans hg3 hs02
      have hf03 := hf02.trans hf3
      have hs03 := hs02.trans hs3
      cases r3 with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
      | Ok d =>
        obtain ⟨D, hD, hscD, hoD, hatD⟩ := hq3 d rfl
        have hoe3 : (G3.handles.env env).Refines o := by rw [hg03.envBT he]; exact hoe
        have hob3 : (termOrigin W Δ3 body).Refines o := by rw [termOrigin_frameBT hf03]; exact hob
        obtain ⟨⟨r4, en4⟩, hc4, h⟩ := bind_eq_ok h
        obtain ⟨G4, Δ4, hg4, hf4, hi4, hs4, hq4⟩ := under_infer_pi_spec W names fs ih.infer_compound_closure_1_call_once en3 d env body check _ hc4
          G3 Δ3 D σ hi3 hD (he.mono hs03) (hscD _ (hf03.depth ▸ hb)) (hf03.depth ▸ hb)
          (hoD _ (LocalOrigin.allows_frameBT huO hf03)) (hoe3 _ (LocalOrigin.allows_frameBT huO hf03)) (by rw [hf03.termLocals]; term_scopeBT)
        have hg04 := hg03.trans hg4 hs03
        have hf04 := hf03.trans hf4
        have hs04 := hs03.trans hs4
        cases r4 with
        | Err err =>
          cases Result.ok_injective h
          exact ⟨G4, Δ4, hg04, hf04, hi4, hs04, fun _ h => by cases h⟩
        | Ok l2 =>
          obtain ⟨v, hlv, hatv⟩ := hq4 l2 rfl
          obtain ⟨⟨l, univ⟩, hc5, h⟩ := bind_eq_ok h
          obtain ⟨hi5, hs5, hlimax⟩ := (universeConstructors_of_invBT W names).2 en4 l1 l2 l univ G4 Δ4 u v hc5 hi4 ((hs3.trans hs4).lvl hlu) hlv
          obtain ⟨⟨r, en5⟩, hc6, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨G5, Δ5, hg5, hf5, hi6, hs6, hq6⟩ := sortValue_of_invBT W names _ l r en5 G4 Δ4 (u.imax v) hc6 hi5 hlimax
          obtain ⟨R, hR, hscR, hoR, hatR⟩ := hq6 r rfl
          have hRcode := hatR.here hi6.current trivial
          subst R
          have htype := ((((hatT.grow hg2.locals).grow hg3.locals).grow hg4.locals).grow hg5.locals).frameBT (((hf2.trans hf3).trans hf4).trans hf5)
          have hlevel := ((((hatu.restrict hoT).grow hg3.locals).grow hg4.locals).grow hg5.locals).frameBT ((hf3.trans hf4).trans hf5)
          have hdom := ((hatD.grow hg4.locals).grow hg5.locals).frameBT (hf4.trans hf5)
          have hoBody : (((G3.handles.val d).join (G3.handles.env env)).join (termOrigin W Δ3 body)).Refines o :=
            LocalOrigin.Refines.join (LocalOrigin.Refines.join hoD hoe3) hob3
          have hbody := ((hatv.restrict hoBody).growPredBT hg5.locals (fun _ _ hf h => by
            obtain ⟨k, B, hd, he, hb, hw⟩ := h
            exact ⟨k, B, hd, he, hb.locals_mono hf, hw.locals_mono hf⟩)).frameBT hf5
          refine ⟨G5, Δ5, hg04.trans hg5 (hs04.trans hs5), hf04.trans hf5, hi6, (hs04.trans hs5).trans hs6, fun _ he => ?_⟩
          cases he
          exact ⟨_, hR, fun _ _ => trivial, hoR.trans (LocalOrigin.Refines.independent o),
            fun Δ'' hc ho hp hs => by
              obtain ⟨k, B, hd, he, hb, hw⟩ := hbody Δ'' hc ho hp hs
              exact .inferPi hn (htype Δ'' hc ho hp hs) (hlevel Δ'' hc ho hp hs)
                (hdom Δ'' hc ho hp hs) he hd hb hw⟩

end Kernel.Proof.Nbe
