import Layered.Check.Query
import Layered.Check.QuoteSound

/-!
# Reading Queries (`parse/query.rs`: `whnf_under`, `infer_under`)

`Input::whnf_under` and `Input::infer_under` open the first `n` binders of their operand, reduce or infer
its body, read the result back and close it over the opened locals again. Read-back soundness
(`QuoteSound.lean`) gives the returned term a reading definitionally equal to what the query asks for, given
that the returned term's levels use only the query's universe parameters.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Input::whnf_under` with no binders to open (`parse/query.rs:14-24`) answers with `Checker::reduce` on
the operand itself in a fresh checker over the flushed terms and environment, whose terms it keeps. -/
theorem whnf_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ inp1 s ck ck', parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧
      inp' = { inp1 with t := ck'.en.t } := by
  unfold parse.query.Input.whnf_under at h
  obtain ⟨⟨r0, self1⟩, hfl, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    obtain ⟨⟨t, td⟩, ht, h⟩ := bind_eq_ok h
    have htt : t = self1.t := by
      unfold core.mem.take at ht
      obtain ⟨d, -, ht⟩ := bind_eq_ok ht
      exact (Prod.mk.inj (Result.ok_injective ht)).1.symm
    subst htt
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨ck, hck, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, c, cb⟩, hcall, h⟩ := bind_eq_ok h
    unfold parse.query.Input.whnf_under.closure.Insts.CoreOpsFunctionFnMutTupleResultU32ErrorDiagnostic.call_mut
      at hcall
    obtain ⟨sl, hsl, hc1⟩ := bind_eq_ok hcall
    obtain ⟨rc, hop, hc2⟩ := bind_eq_ok hc1
    obtain ⟨r2, c2⟩ := rc
    obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
    subst hr2
    subst hck2
    have hslv : sl.val = [e] := by
      rw [← Result.ok_injective hsl]
      rfl
    obtain ⟨i2, hi2, hc3⟩ := bind_eq_ok hc2
    have h2 := vec_index_usize_val hi2
    rw [hbv, hslv] at h2
    have he2 : e = i2 := Option.some.inj h2
    subst he2
    obtain ⟨⟨r3, c3⟩, hred, hc4⟩ := bind_eq_ok hc3
    cases r3 with
    | Err _ =>
      have hc := Result.ok_injective hc4
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h6)).1
    | Ok val1 =>
      obtain ⟨b, hb, hc5⟩ := bind_eq_ok hc4
      have hbt : b = true := by
        simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.new] at hb
        cases Result.ok_injective hb
        rfl
      subst hbt
      simp only [↓reduceIte] at hc5
      have hc := Result.ok_injective hc5
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
      obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
      unfold check.Checker.into_parts nbe.Engine.into_parts at hip
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hip)
      cases hr1
      exact ⟨self1, s, _, c3, hfl, hs, hck, hred, rfl⟩

#print axioms whnf_under_zero_frame

/-- A fresh checker starts at binder depth `0`. -/
theorem with_safety_d {t : term.Terms} {ev : env.Environment} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety t ev synthetic.Context.LIVE s params unsafe_ = Result.ok ck) : ck.en.d = 0#u32 := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, -, h0⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  exact (engine_new_fields hnew).2.2.2.2.2.2.2

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::whnf_under` with no binders to open (`parse/query.rs:14-24`): after its flush, over a flushed
input satisfying the term-store and environment invariants, the returned term reads back as every typed
reading of the operand, at the operand's type, in every logical world agreeing with the checker's final world
on the operand's names and the materialized local frame, given that the returned term's levels use only the
query's parameters. The checker keeps the flushed input's environment, context and known constants and extends
its term store, which the returned input keeps with its invariants. The hypothesis that no scope record of the
flushed input has a free variable is the one a fresh checker needs (`CheckSoundness.lean:630-631`). -/
theorem whnf_under_zero_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : n.val = 0) (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (inp1 : parse.Input) (s : nbe.Store) (ck ck' : check.Checker),
      parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧ inp' = { inp1 with t := ck'.en.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        (∀ (k : Nat) (m : scope_backend.Meta), arenaCell inp1.t.scope.«meta» k = some m → m.free.val = 0) →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        PinD2StringFallback (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) →
        e.val < arenaLen inp1.t.scope.nodes →
        ck'.en.env = inp1.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends inp1.t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends inp1.t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false → TermLevelsIn (engineWorld ck'.en) params.val w →
          ∀ (e₀ T : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ →
            ExprProjTeleOK L.E L.B L.nodes e e₀ → (L.E[.nil] ⊢ e₀ : T) →
            ∃ w' : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w' ∧
              ExprProjTeleOK L.E L.B L.nodes w w' ∧ (L.E[.nil] ⊢ w' : T) ∧ (L.E[.nil] ⊢ e₀ ≡ w' : T) ∧
              ∀ w₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w₂ →
                L.E[.nil] ⊢ w' ≡ w₂ : T) := by
  obtain ⟨inp1, s, ck, ck', hfl, hs, hck, hred, hout⟩ := whnf_under_zero_frame hn h
  refine ⟨inp1, s, ck, ck', hfl, hs, hck, hred, hout, ?_⟩
  intro hok hlw hinst hpin hE hK hNat hPinD2 he
  have hst := (store_default_inv (W := staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)
    (env := inp1.env) hs).1
  have hck0 : check.Checker.with_safety inp1.t inp1.env synthetic.Context.LIVE s params false = Result.ok ck := by
    unfold check.Checker.new at hck; exact hck
  obtain ⟨G', Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, -, -, hpar, -⟩ :=
    checker_with_safety_ok (rows := rows) hck0 hok hlw hinst hpin hE hK (worldOf_static _ _ _) hNat hPinD2 hst
  have hd0 := with_safety_d hck0
  obtain ⟨G'', hq, -, -, -, hmot⟩ := reduce_sound hF hinv ho (by rw [hckt]; exact he) hred
  have ht' : inp'.t = ck'.en.t := by rw [hout]
  refine ⟨hq.env.trans hcke, hq.context.trans hckc, hq.known.trans hckk, hckt ▸ hq.xN, hckt ▸ hq.xL, ht',
    ?_, ?_, ?_, { Δ with locals := G''.locals Δ.context }, ?_⟩
  · rw [ht']; exact hq.outer.store
  · rw [ht']; exact hq.outer.levels
  · rw [ht']; exact hq.outer.inst
  intro L hL hps hu hlev e₀ T hd hp hty
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context } ck.en.d.val
      .nil VarMap.empty .nil (fun _ => none) Subst.id :=
    ⟨.nil, .nil, fun v => v.elim0, ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ _ _ _ h => (by cases h),
      fun _ h => absurd rfl h, by rw [hd0]; exact Nat.le_refl 0, fun j _ hj => by simp [hd0] at hj⟩
  obtain ⟨w', hdw, hpw, heq, halt⟩ := hmot g (engineWorld ck'.en) G''.locals { Δ with locals := G''.locals Δ.context }
    L (WorldExtends.refl _) (fun _ _ _ h => h) (oframe_of_localTable G''.locals Δ) hL (hps.trans hpar.symm) hu
    (hpar ▸ hlev) .nil VarMap.empty .nil (fun _ => none) Subst.id hfr (fun v => v.elim0)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) e₀ hd hp ⟨T, by rwa [Expr.subst_id]⟩
  rw [Expr.subst_id] at heq halt
  have h1 := heq T hty
  rw [Expr.subst_id] at h1
  exact ⟨w', hdw, hpw, h1.right, h1, fun w₂ h₂ => by simpa [Expr.subst_id] using halt w₂ h₂ T hty⟩

#print axioms whnf_under_zero_sound

/-- `Input::infer_under` with no binders to open (`parse/query.rs:28-38`) answers with `Checker::infer` with
full checking on the operand itself in a fresh checker over the flushed terms and environment, whose terms it keeps. -/
theorem infer_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ inp1 s ck ck', parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧
      inp' = { inp1 with t := ck'.en.t } := by
  unfold parse.query.Input.infer_under at h
  obtain ⟨⟨r0, self1⟩, hfl, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    obtain ⟨⟨t, td⟩, ht, h⟩ := bind_eq_ok h
    have htt : t = self1.t := by
      unfold core.mem.take at ht
      obtain ⟨d, -, ht⟩ := bind_eq_ok ht
      exact (Prod.mk.inj (Result.ok_injective ht)).1.symm
    subst htt
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨ck, hck, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, c, cb⟩, hcall, h⟩ := bind_eq_ok h
    unfold parse.query.Input.infer_under.closure.Insts.CoreOpsFunctionFnMutTupleResultU32ErrorDiagnostic.call_mut
      at hcall
    obtain ⟨sl, hsl, hc1⟩ := bind_eq_ok hcall
    obtain ⟨rc, hop, hc2⟩ := bind_eq_ok hc1
    obtain ⟨r2, c2⟩ := rc
    obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
    subst hr2
    subst hck2
    have hslv : sl.val = [e] := by
      rw [← Result.ok_injective hsl]
      rfl
    obtain ⟨i2, hi2, hc3⟩ := bind_eq_ok hc2
    have h2 := vec_index_usize_val hi2
    rw [hbv, hslv] at h2
    have he2 : e = i2 := Option.some.inj h2
    subst he2
    obtain ⟨⟨r3, c3⟩, hred, hc4⟩ := bind_eq_ok hc3
    cases r3 with
    | Err _ =>
      have hc := Result.ok_injective hc4
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h6)).1
    | Ok val1 =>
      obtain ⟨b, hb, hc5⟩ := bind_eq_ok hc4
      have hbt : b = true := by
        simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.new] at hb
        cases Result.ok_injective hb
        rfl
      subst hbt
      simp only [↓reduceIte] at hc5
      have hc := Result.ok_injective hc5
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
      obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
      unfold check.Checker.into_parts nbe.Engine.into_parts at hip
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hip)
      cases hr1
      exact ⟨self1, s, _, c3, hfl, hs, hck, hred, rfl⟩

#print axioms infer_under_zero_frame

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::infer_under` with no binders to open (`parse/query.rs:28-38`): after its flush, over a flushed
input satisfying the term-store and environment invariants, the operand is well typed and the returned term reads
back as its type, in every logical world agreeing with the checker's final world on the operand's names and the
materialized local frame, given that the returned term's levels use only the query's parameters: the operand has
a reading typed at a reading of the returned term, which is a type, and all readings of either agree. The checker
keeps the flushed input's environment, context and known constants and extends its term store, which the returned
input keeps with its invariants. The hypothesis that no scope record of the flushed input has a free variable is
the one a fresh checker needs (`CheckSoundness.lean:630-631`). -/
theorem infer_under_zero_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : n.val = 0) (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (inp1 : parse.Input) (s : nbe.Store) (ck ck' : check.Checker),
      parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧ inp' = { inp1 with t := ck'.en.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        (∀ (k : Nat) (m : scope_backend.Meta), arenaCell inp1.t.scope.«meta» k = some m → m.free.val = 0) →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        PinD2StringFallback (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) →
        e.val < arenaLen inp1.t.scope.nodes →
        ck'.en.env = inp1.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends inp1.t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends inp1.t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false → TermLevelsIn (engineWorld ck'.en) params.val w →
          ∃ (e₀ T : Expr L.ζ L.ps.length 0) (u : Level L.ps.length),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ ∧
            ExprProjTeleOK L.E L.B L.nodes e e₀ ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T ∧
            ExprProjTeleOK L.E L.B L.nodes w T ∧
            (L.E[.nil] ⊢ e₀ : T) ∧ (L.E[.nil] ⊢ T : .sort u) ∧
            (∀ e₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₂ →
              L.E[.nil] ⊢ e₀ ≡ e₂ : T) ∧
            ∀ T₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w T₂ →
              L.E[.nil] ⊢ T ≡ T₂ : .sort u) := by
  obtain ⟨inp1, s, ck, ck', hfl, hs, hck, hinf, hout⟩ := infer_under_zero_frame hn h
  refine ⟨inp1, s, ck, ck', hfl, hs, hck, hinf, hout, ?_⟩
  intro hok hlw hinst hpin hE hK hNat hPinD2 he
  have hst := (store_default_inv (W := staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)
    (env := inp1.env) hs).1
  have hck0 : check.Checker.with_safety inp1.t inp1.env synthetic.Context.LIVE s params false = Result.ok ck := by
    unfold check.Checker.new at hck; exact hck
  obtain ⟨G', Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, hloc, -, hpar, hus, -⟩ :=
    checker_with_safety_ok (rows := rows) hck0 hok hlw hinst hpin hE hK (worldOf_static _ _ _) hNat hPinD2 hst
  have hd0 := with_safety_d hck0
  obtain ⟨G'', hq, hlocs, -, -, hmot⟩ := infer_sound hF hinv ho hus hinf
  have ht' : inp'.t = ck'.en.t := by rw [hout]
  refine ⟨hq.env.trans hcke, hq.context.trans hckc, hq.known.trans hckk, hckt ▸ hq.xN, hckt ▸ hq.xL, ht',
    ?_, ?_, ?_, { Δ with locals := G''.locals Δ.context }, ?_⟩
  · rw [ht']; exact hq.outer.store
  · rw [ht']; exact hq.outer.levels
  · rw [ht']; exact hq.outer.inst
  intro L hL hps hu hlev
  have hnl : NoLocals { Δ with locals := G''.locals Δ.context } := fun lid => by
    cases hgl : G''.locals Δ.context lid with
    | none => exact hgl
    | some l =>
      obtain ⟨_, hget, _⟩ := hq.inv.extra.openLocals lid l hgl
      rw [hlocs, hloc] at hget
      cases hget
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context } ck.en.d.val
      .nil VarMap.empty .nil (fun _ => none) Subst.id :=
    ⟨.nil, .nil, fun v => v.elim0, ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ _ _ _ h => (by cases h),
      fun _ h => absurd rfl h, by rw [hd0]; exact Nat.le_refl 0, fun j _ hj => by simp [hd0] at hj⟩
  obtain ⟨e', T', hd, hp, hty, halt, r', hdr, hpr, hconv, haltr⟩ := hmot g (engineWorld ck'.en) G''.locals
    { Δ with locals := G''.locals Δ.context } L (WorldExtends.refl _) (fun _ _ _ h => h)
    (oframe_of_localTable G''.locals Δ) hL (hps.trans hpar.symm) hu (hpar ▸ hlev) .nil VarMap.empty .nil
    (fun _ => none) Subst.id hfr (LocalsOK.of_noLocals hnl) (fun v => v.elim0)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  rw [Expr.subst_id] at hty halt
  obtain ⟨u, hTs⟩ := hty.regular
  have hTr := hconv _ hTs
  rw [Expr.subst_id] at hTr haltr
  exact ⟨e', r', u, hd, hp, hdr, hpr, Defeq.defeqDF hTr hty, hTr.right,
    fun e₂ h₂ => Defeq.defeqDF hTr (by simpa [Expr.subst_id] using halt e₂ h₂),
    fun T₂ h₂ => by simpa [Expr.subst_id] using haltr T₂ h₂ _ hTs⟩

#print axioms infer_under_zero_sound

end Layered.Check
