import Proof.Nbe.TypingSpineBT

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1048576

/-- The argument-checking phase of one spine application. -/
noncomputable def spineArgStepBT (fs : Proof.Core.Functions) (self1 : nbe.Engine)
    (val : nbe.Pi) (a : nbe.V) (check1 : Bool)
    (iter1 : smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim) :
    Result (Sum (nbe.Engine × smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  if check1
  then
    do
    let (r1, self2) ← Proof.Core.pi_domain fs self1 val
    let s7 : _root_.Sum ((core.result.Result nbe.V nbe.Failure)
      × nbe.Engine) (nbe.Engine × (smallvec.IntoIter (Array
      nbe.Elim 8#usize) nbe.Elim)) ←
      match r1 with
      | core.result.Result.Ok val1 =>
        do
        let (r2, self3) ← Proof.Core.checked_type fs self2 a
        let s8 : _root_.Sum ((core.result.Result nbe.V
          nbe.Failure) × nbe.Engine) (nbe.Engine ×
          (smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim)) ←
          match r2 with
          | core.result.Result.Ok val2 =>
            do
            let (r3, self4) ← Proof.Core.conv_types fs self3 val1 val2
            let s9 : _root_.Sum ((core.result.Result nbe.V
              nbe.Failure) × _) _ ←
              match r3 with
              | core.result.Result.Ok val3 =>
                if val3
                then ok (Sum.inr (self4, iter1))
                else
                  do
                  let e4 ←
                    core.convert.IntoFrom.into
                      nbe.Failure.Insts.CoreConvertFromShared0Str
                      (toStr "application type mismatch")
                  ok (Sum.inl (core.result.Result.Err e4, self4))
              | core.result.Result.Err e4 =>
                ok (Sum.inl (core.result.Result.Err e4, self4))
            match s9 with
            | Sum.inl _ => ok s9
            | Sum.inr _ => ok s9
          | core.result.Result.Err _ => ok (Sum.inl (r2, self3))
        match s8 with
        | Sum.inl _ => ok s8
        | Sum.inr _ => ok s8
      | core.result.Result.Err _ => ok (Sum.inl (r1, self2))
    match s7 with
    | Sum.inl p => ok (Sum.inr p)
    | Sum.inr p => ok (Sum.inl p)
  else ok (Sum.inl (self1, iter1))

/-- A spine argument phase either preserves a Rust error, or returns its
unchanged iterator with the argument's complete checking evidence. -/
def SpineArgPostBT (W : World) (names : verified_arena.Arena env.NameKey)
    (G : Ghost) (Δ : Ctx) (self : nbe.Engine) (o : LocalOrigin) (P A : CVal) (check : Bool)
    (iter : smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim)
    (out : Sum (nbe.Engine × smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  match out with
  | .inl (en, it) => it = iter ∧ EnginePost W names G Δ self (.Ok (), en)
      (fun Δ' G' _ _ => AtOrigin G' o Δ' fun Δ'' => SpineArgBT W Δ'' (if check then .full else .io) P A)
  | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False)

private theorem sum_ok_sameBT {α β : Type} (s : Sum α β) :
    (match s with | .inl _ => ok s | .inr _ => ok s) = ok s := by cases s <;> rfl

/-- The checking phase validates an argument against the Π domain and restores
the evaluator invariant on every error path. -/
theorem spineArgStep_specBT {W names fs} (ih : CoreSpec W names fs)
    {self p a check iter out G Δ P A key o}
    (h : spineArgStepBT fs self p a check iter = ok out)
    (hi : Inv W G Δ names self) (hp : PiReadsBT (Rd.ofEngine names self) p P)
    (hscP : ScopedBy key P) (hop : (piOriginBT G p).Refines o) (hcap : PiCapturesBT W o P) (hscTerms : PiTermScopedBT W Δ p)
    (ha : ReadsVal (Rd.ofEngine names self) a A) (hscA : ScopedBy key A)
    (hoa : (G.handles.val a).Refines o) (hk : key Δ.depth) (hu : o.Allows Δ) :
    SpineArgPostBT W names G Δ self o P A check iter out := by
  unfold spineArgStepBT at h
  cases check with
  | false =>
    cases Result.ok_injective h
    exact ⟨rfl, G, Δ, GhostExtends.refl _ _, FrameGrows.refl _, hi, EngineExtends.refl _,
      fun _ he => by cases he; exact fun _ _ _ _ _ hg => by cases hg⟩
  | true =>
    simp only [ite_true] at h
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := pi_domain_stateBT ih hc1 hi hp hscP hop hcap hscTerms hk hu
    cases r1 with
    | Err err =>
      try simp only [Aeneas.Std.uncurry, bind_ok] at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok d =>
      try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at h
      obtain ⟨D, hD, hscD, huD, hatD⟩ := hq1 d rfl
      obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
      obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := (ih.checked_type.exact) en1 a _ hc2 G1 Δ1 A hi1 (ha.mono hs1)
        (hscA _ (hf1.depth ▸ hk)) (by
          change (G1.handles.val a).Allows Δ1
          rw [hg1.valBT ha]
          exact hoa _ (LocalOrigin.allows_frameBT hu hf1))
      have hg02 := hg1.trans hg2 hs1
      have hf02 := hf1.trans hf2
      have hs02 := hs1.trans hs2
      cases r2 with
      | Err err =>
        try simp only [bind_ok] at h
        cases Result.ok_injective h
        exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
      | Ok actual =>
        try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at h
        obtain ⟨TA, hTA, hscTA, huTA, hatTA⟩ := hq2 actual rfl
        change (G2.handles.val actual).Refines (G1.handles.val a) at huTA
        rw [hg1.valBT ha] at huTA hatTA
        have huTA := huTA.trans hoa
        have hatTA := hatTA.restrict hoa
        obtain ⟨⟨r3, en3⟩, hc3, h⟩ := bind_eq_ok h
        have hod : (G2.handles.val d).Refines o := by rw [hg2.valBT hD]; exact huD
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.conv_types en2 d actual _ hc3 G2 Δ2 D TA hi2
          (hD.mono hs2) hTA (hscD _ (hf02.depth ▸ hk))
          (hscTA _ (hscA _ (hf02.depth ▸ hk)))
          (hod _ (LocalOrigin.allows_frameBT hu hf02)) (huTA _ (LocalOrigin.allows_frameBT hu hf02))
        have hg03 := hg02.trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          try simp only [bind_ok] at h
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok answer =>
          cases answer with
          | false =>
            try simp only [] at h
            obtain ⟨res, herr, h⟩ := bind_eq_ok h
            obtain ⟨err, _, herr⟩ := bind_eq_ok herr
            cases Result.ok_injective herr
            try simp only [bind_ok] at h
            cases Result.ok_injective h
            exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
          | true =>
            try simp only [bind_ok, ite_true] at h
            cases Result.ok_injective h
            have hconv := (hq3 true rfl rfl).restrict (LocalOrigin.Refines.join hod huTA)
            have hdom := ((hatD.grow hg2.locals).grow hg3.locals).frameBT (hf2.trans hf3)
            have hactual := (hatTA.grow hg3.locals).frameBT hf3
            exact ⟨rfl, G3, Δ3, hg03, hf03, hi3, hs03, fun _ he => by
              cases he
              intro Δ'' hc ho hp hs _
              exact ⟨D, TA, hdom Δ'' hc ho hp hs, hactual Δ'' hc ho hp hs, .inl (hconv Δ'' hc ho hp hs)⟩⟩

/-- One generated elimination step, before optional prefix interning. -/
noncomputable def spineElimStepBT (fs : Proof.Core.Functions) (self : nbe.Engine)
    (e3 : nbe.Elim) (iter1 : smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim)
    (check1 : Bool) (cur : Option nbe.V) (ty : nbe.Ty) :
    Result (Sum (nbe.Engine × nbe.Ty × smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim × nbe.Elim)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) :=
  match e3 with
  | nbe.Elim.App a =>
    do
    let (r, self1) ← Proof.Core.ty_pi fs self ty
    let s5 : _root_.Sum ((core.result.Result nbe.V nbe.Failure) ×
      nbe.Engine) _ ←
      match r with
      | core.result.Result.Ok val =>
        do
        let s6 ← spineArgStepBT fs self1 val a check1 iter1
        match s6 with
        | Sum.inl p =>
          let (self2, ii) := p
          let (r1, self3) ← Proof.Core.pi_apply fs self2 val a
          match r1 with
          | core.result.Result.Ok val1 =>
            ok (Sum.inr (self3, val1, ii, e3))
          | core.result.Result.Err e4 =>
            ok (Sum.inl (core.result.Result.Err e4, self3))
        | Sum.inr p => ok (Sum.inl p)
      | core.result.Result.Err e4 =>
        ok (Sum.inl (core.result.Result.Err e4, self1))
    match s5 with
    | Sum.inl p => ok (Sum.inr p)
    | Sum.inr t1 => ok (Sum.inl t1)
  | nbe.Elim.Proj n i =>
    do
    let s5 ←
      core.option.Option.expect cur (toStr
        "a spine with projections has its prefix")
    let (r, self1) ← Proof.Core.ty_value fs self ty
    let s6 : _root_.Sum _ (_ × nbe.Ty × _ × _) ←
      match r with
      | core.result.Result.Ok val =>
        do
        let (r1, self2) ←
          Proof.Core.projection_type fs self1 s5 val n i check1
        match r1 with
        | core.result.Result.Ok val1 =>
          ok (Sum.inr (self2, nbe.Ty.Value val1, iter1, e3))
        | core.result.Result.Err _ => ok (Sum.inl (r1, self2))
      | core.result.Result.Err _ => ok (Sum.inl (r, self1))
    match s6 with
    | Sum.inl p => ok (Sum.inr p)
    | Sum.inr t1 => ok (Sum.inl t1)

/-- A single elimination either returns a Rust error or advances the checked prefix. -/
def SpineElimPostBT (W : World) (names : verified_arena.Arena env.NameKey)
    (G : Ghost) (Δ : Ctx) (self : nbe.Engine) (key : Nat → Prop) (o : LocalOrigin)
    (check : Bool) (ch : CHead) (done : List CElim) (ce : CElim) (e : nbe.Elim)
    (iter : smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim)
    (out : Sum (nbe.Engine × nbe.Ty × smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim × nbe.Elim)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  match out with
  | .inl (en, ty, it, e') => it = iter ∧ e' = e ∧
      EnginePost W names G Δ self (.Ok (), en) (fun Δ' G' R _ =>
        ∃ tc, TyRepBT W G' Δ' R key o ty tc ∧
          AtOrigin G' o Δ' (fun Δ'' => SpineTrailBT W Δ'' (if check then .full else .io) ch (done ++ [ce]) tc))
  | .inr out => EnginePost W names G Δ self out (fun _ _ _ _ => False)

/-- Scoping of elimination lists splits across concatenation. -/
theorem belowAll_appendBT {k xs ys} :
    CElim.BelowAll k (xs ++ ys) ↔ CElim.BelowAll k xs ∧ CElim.BelowAll k ys := by
  induction xs with
  | nil => simp [CElim.BelowAll]
  | cons e xs ih =>
    cases e with
    | app a => simp only [List.cons_append, CElim.BelowAll, ih]; tauto
    | proj n i => exact ih

/-- One spine step retains its exact suspended or materialized type and all prior checks. -/
theorem spineElimStep_specBT {W names fs} (ih : CoreSpec W names fs)
    {self e ce iter check cur ty out G Δ key o ch done tc}
    (h : spineElimStepBT fs self e iter check cur ty = ok out)
    (hi : Inv W G Δ names self) (he : Reads (Rd.ofEngine names self) .elim e ce)
    (hoe : ElimUseBT G o e)
    (hpre : ScopedBy key (.neutral ch done))
    (hscE : ∀ k, key k → CElim.BelowAll k [ce])
    (ht : TyRepBT W G Δ (Rd.ofEngine names self) key o ty tc)
    (hcur : CurRepBT (Rd.ofEngine names self) G o ch done cur)
    (htrail : AtOrigin G o Δ (fun Δ'' => SpineTrailBT W Δ'' (if check then .full else .io) ch done tc))
    (hk : key Δ.depth) (hu : o.Allows Δ) :
    SpineElimPostBT W names G Δ self key o check ch done ce e iter out := by
  unfold spineElimStepBT at h
  cases he with
  | @app a A ha =>
    try simp only [Aeneas.Std.uncurry] at h
    obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_pi_stateBT ih hc1 hi ht hk hu
    cases r1 with
    | Err err =>
      try simp only [uncurry_apply_pair, bind_ok] at h
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
    | Ok p =>
      obtain ⟨P, hP, hscP, hop, hatP, hcap, hscTerms⟩ := hq1 p rfl
      try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at h
      obtain ⟨arg, hc2, h2⟩ := bind_eq_ok h
      have hoa : (G1.handles.val a).Refines o := by rw [hg1.valBT ha]; exact hoe
      have hscA : ScopedBy key A := fun k hk => (hscE k hk).1
      have harg := spineArgStep_specBT ih hc2 hi1 hP hscP hop hcap hscTerms (ha.mono hs1) hscA hoa
        (hf1.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf1)
      cases arg with
      | inr out1 =>
        try simp only [bind_ok] at h2
        cases Result.ok_injective h2
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := harg
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, hq2⟩
      | inl arg =>
        rcases arg with ⟨en2, it⟩
        obtain ⟨hit, G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := harg
        subst it
        try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at h2
        obtain ⟨⟨r3, en3⟩, hc3, h3⟩ := bind_eq_ok h2
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        have hop2 : (piOriginBT G2 p).Refines o := by rw [hP.originBT hg2]; exact hop
        have hoa2 : (G2.handles.val a).Refines o := by rw [hg2.valBT (ha.mono hs1)]; exact hoa
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := pi_apply_stateBT ih hc3 hi2 (hP.monoBT hs2)
          hscP hop2 hcap (hscTerms.frameBT hf2) (ha.mono hs02) hscA hoa2 (hf02.depth ▸ hk) (LocalOrigin.allows_frameBT hu hf02)
        have hg03 := (hg1.trans hg2 hs1).trans hg3 hs02
        have hf03 := hf02.trans hf3
        have hs03 := hs02.trans hs3
        cases r3 with
        | Err err =>
          try simp only [bind_ok] at h3
          cases Result.ok_injective h3
          exact ⟨G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => by cases h⟩
        | Ok ty' =>
          try simp only [bind_ok] at h3
          cases Result.ok_injective h3
          obtain ⟨tc', htc', hatInst⟩ := hq3 ty' rfl
          have hprev := (htrail.growPredBT hg03.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf03
          have hpi := ((hatP.growPredBT (hg2.trans hg3 hs2).locals
            (fun _ _ hf h => by
              obtain ⟨T, hm, hw⟩ := h
              exact ⟨T, hm.locals_mono hf, hw.locals_mono hf⟩)).frameBT (hf2.trans hf3))
          have hchecked := ((hq2 () rfl).growPredBT hg3.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf3
          refine ⟨rfl, rfl, G3, Δ3, hg03, hf03, hi3, hs03, fun _ h => ?_⟩
          exact ⟨tc', htc', fun Δ'' hc ho hp hs =>
            let ⟨T, hm, hw⟩ := hpi Δ'' hc ho hp hs
            .app (hprev Δ'' hc ho hp hs) hm hw hP.isPiBT (hchecked Δ'' hc ho hp hs)
              (hatInst Δ'' hc ho hp hs)⟩
  | @proj n i =>
    cases cur with
    | none => simp [core.option.Option.expect, ofOption] at h
    | some c =>
      try simp only [core.option.Option.expect, ofOption, bind_ok] at h
      obtain ⟨⟨r1, en1⟩, hc1, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_value_stateBT ih hc1 hi ht hk hu
      cases r1 with
      | Err err =>
        try simp only [uncurry_apply_pair, bind_ok] at h
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ h => by cases h⟩
      | Ok t =>
        obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 t rfl
        try simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc] at h
        obtain ⟨⟨r2, en2⟩, hc2, h⟩ := bind_eq_ok h
        have hoc : (G1.handles.val c).Refines o := by rw [hg1.valBT hcur.1]; exact hcur.2
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.projection_type en1 c t n i check _ hc2 G1 Δ1
          (.neutral ch done) T hi1 (hcur.1.mono hs1) hT (hpre _ (hf1.depth ▸ hk))
          (hscT _ (hf1.depth ▸ hk)) (hoc _ (LocalOrigin.allows_frameBT hu hf1))
          (huT _ (LocalOrigin.allows_frameBT hu hf1))
        have hg02 := hg1.trans hg2 hs1
        have hf02 := hf1.trans hf2
        have hs02 := hs1.trans hs2
        cases r2 with
        | Err err =>
          try simp only [bind_ok] at h
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => by cases h⟩
        | Ok t' =>
          try simp only [bind_ok] at h
          cases Result.ok_injective h
          obtain ⟨T', hT', hscT', huT', hatT'⟩ := hq2 t' rfl
          have hopair : (G1.pairOrigin c t).Refines o := LocalOrigin.Refines.join hoc huT
          have hprev := (htrail.growPredBT hg02.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf02
          have hmat := (hatT.growPredBT hg2.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf2
          have hproj := hatT'.restrict hopair
          refine ⟨rfl, rfl, G2, Δ2, hg02, hf02, hi2, hs02, fun _ h => ?_⟩
          exact ⟨.value T', .value hT' (fun k hk => hscT' k ⟨hpre k hk, hscT k hk⟩) (huT'.trans hopair),
            fun Δ'' hc ho hp hs => .proj (hprev Δ'' hc ho hp hs) (hmat Δ'' hc ho hp hs) (hproj Δ'' hc ho hp hs)⟩

/-- Prefix interning and recursive continuation of the generated traversal. -/
noncomputable def spineContinueBT (fs : Proof.Core.Functions)
    (s4 : Sum (nbe.Engine × nbe.Ty × smallvec.IntoIter (Array nbe.Elim 8#usize) nbe.Elim × nbe.Elim)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine))
    (h : nbe.Head) (sp : Std.U32) (check1 : Bool) (t : nbe.V) (cur : Option nbe.V)
    (s : Slice expr_ast.Node) (s1 : Slice scope_backend.Meta) (e e1 : env.Environment)
    (s2 : Slice expr_ast.Node) (s3 : Slice scope_backend.Meta) (e2 : env.Environment) :
    Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine)
      (core.result.Result nbe.V nbe.Failure × nbe.Engine)) := do
  let s5 : _root_.Sum _ (_ × _ × _ × _ × _ × (Option nbe.V) × _ × _ × _ × _ ×
    _ × _ × _ × _ × _) ←
    match s4 with
    | Sum.inl t1 =>
      let (self1, ty1, iter2, e4) := t1
      match cur with
      | none =>
        ok (Sum.inr (self1, h, sp, check1, t, none, ty1, iter2, s, s1, e, e1,
          s2, s3, e2))
      | some c =>
        do
        let (v, self2) ← nbe.Engine.neutral_app self1 c e4
        ok (Sum.inr (self2, h, sp, check1, t, some v, ty1, iter2, s, s1, e,
          e1, s2, s3, e2))
    | Sum.inr p => ok (Sum.inl p)
  match s5 with
  | Sum.inl p => ok (Sum.inr p)
  | Sum.inr t1 =>
    let (e4, h1, i, b, v, o1, t2, ii, s6, s7, e5, e6, s8, s9, e7) := t1
    Proof.Core.spine_type_loop fs ii e4 h1 i b v o1 t2 s6 s7 e5 e6 s8 s9 e7

/-- A successful-call postcondition can forget part of its return evidence. -/
theorem EnginePost.monoBT {α : Type} {W names G Δ self out}
    {Q Q' : Ctx → Ghost → Rd → α → Prop}
    (h : EnginePost W names G Δ self out Q)
    (hq : ∀ Δ G R x, Q Δ G R x → Q' Δ G R x) : EnginePost W names G Δ self out Q' := by
  obtain ⟨G', Δ', hg, hf, hi, hs, hret⟩ := h
  exact ⟨G', Δ', hg, hf, hi, hs, fun x hx => hq _ _ _ _ (hret x hx)⟩

/-- Elimination readings and inherited origins persist as the engine grows. -/
theorem elims_monoBT {R R' G G' o xs es}
    (h : List.Forall₂ (fun x ce => Reads R .elim x ce ∧ ElimUseBT G o x) xs es)
    (hg : GhostExtends G G' R) (hs : StoreExtends R R') :
    List.Forall₂ (fun x ce => Reads R' .elim x ce ∧ ElimUseBT G' o x) xs es := by
  induction h with
  | nil => exact .nil
  | @cons x ce xs es he ht ih =>
    refine .cons ⟨he.1.mono hs, ?_⟩ ih
    cases he.1 with
    | app ha => change (G'.handles.val _).Refines o; rw [hg.valBT ha]; exact he.2
    | proj => trivial

/-- The spine traversal consumes every application and projection at either
checking grade, preserving its checked prefix and any suspended body. -/
theorem spine_type_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) (happ : NeutralAppBT W names) :
    Contract.spine_type_loop W names (Proof.Core.body fs) := by
  intro iter self h sp check t cur ty s s1 e e1 s2 s3 e2 out hcall
    G Δ v ch es done rest tc source hi hv hb hu hes helims hty hcur htrail
  dsimp only [Proof.Core.spine_type_loop, Proof.Core.body] at hcall
  change (do
    let (o, it) ← smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      (ArrayT8.Insts.SmallvecArray nbe.Elim) iter
    match o with
    | none =>
      let (r, en) ← Proof.Core.ty_value fs self ty
      ok (Sum.inl (r, en))
    | some el =>
      let step ← spineElimStepBT fs self el it check cur ty
      spineContinueBT fs step h sp check t cur s s1 e e1 s2 s3 e2) = ok out at hcall
  rcases iter with ⟨xs⟩
  cases helims with
  | nil =>
    simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at hcall
    obtain ⟨⟨r, en⟩, hc, hres⟩ := bind_eq_ok hcall
    cases Result.ok_injective hres
    obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := ty_value_stateBT ih hc hi hty hb hu
    refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun val hval => ?_⟩
    obtain ⟨T, hT, hscT, huT, hatT⟩ := hq1 val hval
    have hprev := (htrail.growPredBT hg1.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf1
    refine ⟨T, hT, hscT, huT, fun Δ'' hc ho hp hs => ?_⟩
    obtain ⟨T0, hh, hsp⟩ := (hprev Δ'' hc ho hp hs).materializes (hatT Δ'' hc ho hp hs)
    exact hes ▸ (by simpa using Derives.vNeutral hh hsp)
  | @cons el ce xs rest' he helims =>
    simp only [smallvec.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok] at hcall
    obtain ⟨step, hc, hcont⟩ := bind_eq_ok hcall
    have hpre : ScopedBy (CVal.neutral ch es).Below (.neutral ch done) := by
      intro k hk
      exact ⟨hk.1, (belowAll_appendBT.mp (hes ▸ hk.2)).1⟩
    have hce : ∀ k, (CVal.neutral ch es).Below k → CElim.BelowAll k [ce] := by
      intro k hk
      have hr := (belowAll_appendBT.mp (hes ▸ hk.2)).2
      cases ce with
      | app A => exact ⟨hr.1, trivial⟩
      | proj n i => trivial
    have hpost := spineElimStep_specBT ih hc hi he.1 he.2 hpre hce hty hcur htrail hb hu
    cases step with
    | inr result =>
      simp only [spineContinueBT, bind_ok] at hcont
      cases Result.ok_injective hcont
      unfold SpineElimPostBT at hpost
      simp only [loopResultBT]
      exact EnginePost.monoBT hpost (fun _ _ _ _ hf => hf.elim)
    | inl step =>
      rcases step with ⟨en1, ty1, it, el1⟩
      obtain ⟨hit, hel, G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := hpost
      subst it
      subst el1
      obtain ⟨tc1, hty1, htrail1⟩ := hq1 () rfl
      have ho1 : G1.handles.val v = G.handles.val v := hg1.valBT hv
      have hv1 := hv.mono hs1.toStoreExtends
      have hu1 : G1.UsableVal Δ1 v := by change (G1.handles.val v).Allows Δ1; rw [show G1.handles.val v = _ from ho1]; exact LocalOrigin.allows_frameBT hu hf1
      have hes1 : es = (done ++ [ce]) ++ rest' := by simpa [List.append_assoc] using hes
      have helims1 := elims_monoBT helims hg1 hs1.toStoreExtends
      have hnext (cur1 : Option nbe.V) (hcur1 : CurRepBT (Rd.ofEngine names en1) G1
          (G.handles.val v) ch (done ++ [ce]) cur1)
          (hloop : Proof.Core.spine_type_loop fs ⟨xs⟩ en1 h sp check t cur1 ty1 s s1 e e1 s2 s3 e2 = ok out) :
          EnginePost W names G Δ self (loopResultBT out) (fun Δ' G' =>
            ValOut (CVal.neutral ch es).Below (G.handles.val v)
              (fun Δ'' T => VTypeD W Δ'' (if check then .full else .io) (.neutral ch es) T) Δ' G') := by
        rw [← ho1] at hty1 hcur1 htrail1 helims1
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := ih.spine_type_loop _ en1 h sp check t cur1 ty1
          s s1 e e1 s2 s3 e2 out hloop G1 Δ1 v ch es (done ++ [ce]) rest' tc1 hi1 hv1
          (hf1.depth ▸ hb) hu1 hes1 helims1 hty1 hcur1 htrail1
        rw [ho1] at hq2
        exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hi2, hs1.trans hs2, hq2⟩
      cases cur with
      | none =>
        simp only [spineContinueBT, Aeneas.Std.uncurry, bind_ok] at hcont
        exact hnext none trivial hcont
      | some c =>
        simp only [spineContinueBT, Aeneas.Std.uncurry, bind_ok, Aeneas.Std.bind_assoc] at hcont
        obtain ⟨⟨c1, en2⟩, hc1, hloop⟩ := bind_eq_ok hcont
        have hcur0 := hcur.monoBT hg1 hs1.toStoreExtends
        have he1 := he.1.mono hs1.toStoreExtends
        have hue1 : ElimUseBT G1 (G.handles.val v) el := by
          cases he.1 with
          | app ha => change (G1.handles.val _).Refines _; rw [hg1.valBT ha]; exact he.2
          | proj => trivial
        obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, hq2⟩ := happ en1 c el c1 en2 G1 Δ1 ch done ce _ hc1 hi1
          hcur0.1 he1 hcur0.2 hue1 (LocalOrigin.allows_frameBT hu hf1)
        obtain ⟨hc1rep, hoc1⟩ := hq2 c1 rfl
        have ho2 : G2.handles.val v = G.handles.val v := (hg1.trans hg2 hs1).valBT hv
        have hty2 := hty1.monoBT hg2 hf2 hs2.toStoreExtends
        have htrail2 := (htrail1.growPredBT hg2.locals (fun _ _ hf h => h.locals_mono hf)).frameBT hf2
        have helims2 := elims_monoBT helims1 hg2 hs2.toStoreExtends
        rw [← ho2] at hty2 htrail2 helims2 hoc1
        obtain ⟨G3, Δ3, hg3, hf3, hi3, hs3, hq3⟩ := ih.spine_type_loop _ en2 h sp check t (some c1) ty1
          s s1 e e1 s2 s3 e2 out hloop G2 Δ2 v ch es (done ++ [ce]) rest' tc1 hi2
          (hv1.mono hs2.toStoreExtends) ((hf1.trans hf2).depth ▸ hb)
          (by change (G2.handles.val v).Allows Δ2; rw [show G2.handles.val v = _ from ho2]; exact LocalOrigin.allows_frameBT hu (hf1.trans hf2))
          hes1 helims2 hty2 ⟨hc1rep, hoc1⟩ htrail2
        rw [ho2] at hq3
        exact ⟨G3, Δ3, (hg1.trans hg2 hs1).trans hg3 (hs1.trans hs2),
          (hf1.trans hf2).trans hf3, hi3, (hs1.trans hs2).trans hs3, hq3⟩

end Kernel.Proof.Nbe
