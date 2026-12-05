import Layered.Check.CheckLevels
import Layered.Check.QueryReclose
import Layered.Check.QuoteSound

/-!
# Reading Queries (`parse/query.rs`: `whnf_under`, `infer_under`)

`Input::whnf_under` and `Input::infer_under` open the first `n` binders of their operand, reduce or infer
its body, read the result back and close it over the opened locals again. Read-back soundness
(`QuoteSound.lean`) gives the returned term a reading definitionally equal to what the query asks for, and the
query's level check (`CheckLevels.lean`) certifies that the read-back result's levels use only the query's universe
parameters.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Input::whnf_under` returns the term answer of its query (`parse/query.rs:29-34`). -/
theorem whnf_under_query {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    parse.query.Input.query inp params (.Whnf e) n = Result.ok (.Ok (.Term w), inp') := by
  unfold parse.query.Input.whnf_under at h
  obtain ⟨⟨r, self1⟩, hq, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok ans =>
    cases ans with
    | DefEq _ => simp at h
    | Term v =>
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases h1
      exact hq

/-- A weak-head answer with no binders to open (`parse/query.rs:83-102`) is `Checker::reduce` on the operand itself,
followed by the level check. -/
theorem answer_whnf_zero {ck ck' : check.Checker} {e w : U32} {n : Usize} (hn : n.val = 0)
    (h : parse.query.answer ck (.Whnf e) n = Result.ok (.Ok (.Term w), ck')) :
    check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
  rw [hr2, hck2] at h2
  have hslv : sl.val = [e] := by
    rw [← Result.ok_injective hsl]
    rfl
  obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
  have e2 := vec_index_usize_val hi2
  rw [hbv, hslv] at e2
  have he2 : e = i2 := Option.some.inj e2
  subst he2
  obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
  | Ok val1 =>
    obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
    cases rLv with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
    | Ok u =>
      cases u
      obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
      have hbt : b = true := by
        simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.new] at hb
        cases Result.ok_injective hb
        rfl
      subst hbt
      simp only [↓reduceIte] at h6
      obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
      cases h7
      exact ⟨hop3, hlv⟩

/-- A weak-head answer (`parse/query.rs:83-102`) opens the operand's first `n` binders, answers with `Checker::reduce` on
the opened body and the level check, and closes the result over the opened locals as λs when there are any. -/
theorem answer_whnf {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (h : parse.query.answer ck (.Whnf e) n = Result.ok (.Ok (.Term w), ck')) :
    ∃ ck1 ls bs r w0 ck2,
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck')) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  cases r2 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok p =>
    obtain ⟨ls, bs⟩ := p
    have hrun := open_ok hop
    have hslv : sl.val = e :: List.nil := by
      rw [← Result.ok_injective hsl]
      rfl
    rw [hslv] at hrun
    obtain ⟨rs, hrs, hlen⟩ := openRun_bodies hrun
    simp only [alloc.vec.Vec.new] at hrs
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    have e2 := vec_index_usize_val hi2
    match rs, hlen with
    | [r], _ =>
      rw [hrs] at e2
      obtain rfl : r = i2 := by simpa using e2
      obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
      cases r3 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
      | Ok w0 =>
        obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
        cases rLv with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
        | Ok u =>
          cases u
          obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
          have hbv : b = ls.val.isEmpty := by
            simp only [alloc.vec.Vec.is_empty] at hb
            exact (Result.ok_injective hb).symm
          subst hbv
          cases hls : ls.val.isEmpty with
          | true =>
            rw [hls] at h6
            simp only [↓reduceIte] at h6
            obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
            cases h7
            exact ⟨c2, ls, bs, r, _, c3, hrun, hrs, hop3, hlv, fun _ => ⟨rfl, rfl⟩,
              fun hne => absurd (List.isEmpty_iff.mp hls) hne⟩
          | false =>
            rw [hls] at h6
            simp only [Bool.false_eq_true, ↓reduceIte] at h6
            obtain ⟨⟨val2, c4⟩, hbind, h7⟩ := bind_eq_ok h6
            obtain ⟨h8, rfl⟩ := Prod.mk.inj (Result.ok_injective h7)
            cases h8
            exact ⟨c2, ls, bs, r, w0, c3, hrun, hrs, hop3, hlv, fun hnil => by simp [hnil] at hls, fun _ => hbind⟩

/-- `Input::whnf_under` with no binders to open (`parse/query.rs:29-34`) answers with `Checker::reduce` on the operand
itself in the last pass of its query, whose terms it keeps. -/
theorem whnf_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck', QueryStart inp (.Whnf e) ready store ∧
      QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (whnf_under_query h)
  obtain ⟨hop, hlv⟩ := answer_whnf_zero hn hans
  exact ⟨ready, store, t, s, ck, ck', start, passes, hqc, hop, hlv, hw, hout⟩

#print axioms whnf_under_zero_frame

/-- A checker over a fresh engine starts at binder depth `0`. -/
theorem with_safety_d {t : term.Terms} {ev : env.Environment} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety t ev synthetic.Context.LIVE s params unsafe_ = Result.ok ck) : ck.en.d = 0#u32 := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, -, h0⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  exact (engine_new_fields hnew).2.2.2.2.2.2.2.1

/-- The checker of a query pass starts at binder depth `0`. -/
theorem QueryChecker.d {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms} {s : nbe.Store}
    {ck : check.Checker} (hq : QueryChecker ev params t s ck) : ck.en.d = 0#u32 := by
  obtain ⟨v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new at hck
  exact (with_safety_d hck :)

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::whnf_under` with no binders to open (`parse/query.rs:29-34`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, the returned
term reads back as every typed reading of the operand, at the operand's type, in every logical world agreeing
with the checker's final world on the operand's names and the materialized local frame. The checker keeps the
pass's environment, context and known constants and extends its terms, which the returned input keeps with their
invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem whnf_under_zero_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : n.val = 0) (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck' : check.Checker),
      QueryStart inp (.Whnf e) ready store ∧ QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      check.Checker.reduce ck e = Result.ok (.Ok w, ck') ∧ ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < arenaLen t.scope.nodes →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (e₀ T : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e e₀ →
            ExprProjTeleOK L.E L.B L.nodes e e₀ → (L.E[.nil] ⊢ e₀ : T) →
            ∃ w' : Expr L.ζ L.ps.length 0,
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w' ∧
              ExprProjTeleOK L.E L.B L.nodes w w' ∧ (L.E[.nil] ⊢ w' : T) ∧ (L.E[.nil] ⊢ e₀ ≡ w' : T) ∧
              ∀ w₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w₂ →
                L.E[.nil] ⊢ w' ≡ w₂ : T) := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, hqc, hred, hlv, hw, hout⟩ := whnf_under_zero_frame hn h
  refine ⟨ready, store, s, t, ck, ck', start, passes, hqc, hred, hw, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst he
  obtain ⟨G', Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, -, -, hpar, -⟩ :=
    query_checker_ok (rows := rows) hqc hok hlw hinst hE hK hNat hst
  have hd0 := hqc.d
  obtain ⟨G'', hq, -, -, -, hmot⟩ := reduce_sound hF hinv ho (by rw [hckt]; exact he) hred
  have ht' : inp'.t = ck'.en.t := by rw [hout]
  refine ⟨hq.env.trans hcke, hq.context.trans hckc, hq.known.trans hckk, hckt ▸ hq.xN, hckt ▸ hq.xL, ht',
    ?_, ?_, ?_, { Δ with locals := G''.locals Δ.context }, ?_⟩
  · rw [ht']; exact hq.outer.store
  · rw [ht']; exact hq.outer.levels
  · rw [ht']; exact hq.outer.inst
  intro L hL hps hu e₀ T hd hp hty
  have hlev : TermLevelsIn (engineWorld ck'.en) params.val w :=
    hq.inv.frame.params.trans hpar ▸ check_levels_sound hq.outer.store hq.outer.levels hlv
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

/-- `Input::infer_under` returns the term answer of its query (`parse/query.rs:38-43`). -/
theorem infer_under_query {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    parse.query.Input.query inp params (.Infer e) n = Result.ok (.Ok (.Term w), inp') := by
  unfold parse.query.Input.infer_under at h
  obtain ⟨⟨r, self1⟩, hq, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok ans =>
    cases ans with
    | DefEq _ => simp at h
    | Term v =>
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases h1
      exact hq

/-- A type-inference answer with no binders to open (`parse/query.rs:83-102`) is `Checker::infer` on the operand itself,
followed by the level check. -/
theorem answer_infer_zero {ck ck' : check.Checker} {e w : U32} {n : Usize} (hn : n.val = 0)
    (h : parse.query.answer ck (.Infer e) n = Result.ok (.Ok (.Term w), ck')) :
    check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
  rw [hr2, hck2] at h2
  have hslv : sl.val = [e] := by
    rw [← Result.ok_injective hsl]
    rfl
  obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
  have e2 := vec_index_usize_val hi2
  rw [hbv, hslv] at e2
  have he2 : e = i2 := Option.some.inj e2
  subst he2
  obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
  cases r3 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
  | Ok val1 =>
    obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
    cases rLv with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
    | Ok u =>
      cases u
      obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
      have hbt : b = true := by
        simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.new] at hb
        cases Result.ok_injective hb
        rfl
      subst hbt
      simp only [↓reduceIte] at h6
      obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
      cases h7
      exact ⟨hop3, hlv⟩

/-- A type-inference answer (`parse/query.rs:83-102`) opens the operand's first `n` binders, answers with `Checker::infer` on
the opened body and the level check, and closes the result over the opened locals as Πs when there are any. -/
theorem answer_infer {ck ck' : check.Checker} {e w : U32} {n : Usize}
    (h : parse.query.answer ck (.Infer e) n = Result.ok (.Ok (.Term w), ck')) :
    ∃ ck1 ls bs r w0 ck2,
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck')) := by
  unfold parse.query.answer at h
  obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
  obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
  cases r2 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h2)).1
  | Ok p =>
    obtain ⟨ls, bs⟩ := p
    have hrun := open_ok hop
    have hslv : sl.val = e :: List.nil := by
      rw [← Result.ok_injective hsl]
      rfl
    rw [hslv] at hrun
    obtain ⟨rs, hrs, hlen⟩ := openRun_bodies hrun
    simp only [alloc.vec.Vec.new] at hrs
    obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
    have e2 := vec_index_usize_val hi2
    match rs, hlen with
    | [r], _ =>
      rw [hrs] at e2
      obtain rfl : r = i2 := by simpa using e2
      obtain ⟨⟨r3, c3⟩, hop3, h4⟩ := bind_eq_ok h3
      cases r3 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h4)).1
      | Ok w0 =>
        obtain ⟨rLv, hlv, h5⟩ := bind_eq_ok h4
        cases rLv with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h5)).1
        | Ok u =>
          cases u
          obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
          have hbv : b = ls.val.isEmpty := by
            simp only [alloc.vec.Vec.is_empty] at hb
            exact (Result.ok_injective hb).symm
          subst hbv
          cases hls : ls.val.isEmpty with
          | true =>
            rw [hls] at h6
            simp only [↓reduceIte] at h6
            obtain ⟨h7, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
            cases h7
            exact ⟨c2, ls, bs, r, _, c3, hrun, hrs, hop3, hlv, fun _ => ⟨rfl, rfl⟩,
              fun hne => absurd (List.isEmpty_iff.mp hls) hne⟩
          | false =>
            rw [hls] at h6
            simp only [Bool.false_eq_true, ↓reduceIte] at h6
            obtain ⟨⟨val2, c4⟩, hbind, h7⟩ := bind_eq_ok h6
            obtain ⟨h8, rfl⟩ := Prod.mk.inj (Result.ok_injective h7)
            cases h8
            exact ⟨c2, ls, bs, r, w0, c3, hrun, hrs, hop3, hlv, fun hnil => by simp [hnil] at hls, fun _ => hbind⟩

/-- `Input::infer_under` with no binders to open (`parse/query.rs:38-43`) answers with `Checker::infer` on the operand
itself in the last pass of its query, whose terms it keeps. -/
theorem infer_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck', QueryStart inp (.Infer e) ready store ∧
      QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧ parse.query.check_levels ck' w = Result.ok (.Ok ()) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (infer_under_query h)
  obtain ⟨hop, hlv⟩ := answer_infer_zero hn hans
  exact ⟨ready, store, t, s, ck, ck', start, passes, hqc, hop, hlv, hw, hout⟩

#print axioms infer_under_zero_frame

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::infer_under` with no binders to open (`parse/query.rs:38-43`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, the operand
is well typed and the returned term reads back as its type, in every logical world agreeing with the checker's
final world on the operand's names and the materialized local frame: the operand has a reading typed at a reading
of the returned term, which is a type, and all readings of either agree. The checker keeps the pass's environment,
context and known constants and extends its terms, which the returned input keeps with their invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem infer_under_zero_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : n.val = 0) (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck' : check.Checker),
      QueryStart inp (.Infer e) ready store ∧ QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      check.Checker.infer ck e true = Result.ok (.Ok w, ck') ∧ ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < arenaLen t.scope.nodes →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => CTermNames (engineWorld ck'.en).node e c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) L →
          L.ps = params.val → L.unsafe_ = false →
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
  obtain ⟨ready, store, t, s, ck, ck', start, passes, hqc, hinf, hlv, hw, hout⟩ := infer_under_zero_frame hn h
  refine ⟨ready, store, s, t, ck, ck', start, passes, hqc, hinf, hw, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst he
  obtain ⟨G', Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, hloc, -, hpar, hus, -⟩ :=
    query_checker_ok (rows := rows) hqc hok hlw hinst hE hK hNat hst
  have hd0 := hqc.d
  obtain ⟨G'', hq, hlocs, -, -, hmot⟩ := infer_sound hF hinv ho hus hinf
  have ht' : inp'.t = ck'.en.t := by rw [hout]
  refine ⟨hq.env.trans hcke, hq.context.trans hckc, hq.known.trans hckk, hckt ▸ hq.xN, hckt ▸ hq.xL, ht',
    ?_, ?_, ?_, { Δ with locals := G''.locals Δ.context }, ?_⟩
  · rw [ht']; exact hq.outer.store
  · rw [ht']; exact hq.outer.levels
  · rw [ht']; exact hq.outer.inst
  intro L hL hps hu
  have hlev : TermLevelsIn (engineWorld ck'.en) params.val w :=
    hq.inv.frame.params.trans hpar ▸ check_levels_sound hq.outer.store hq.outer.levels hlv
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

/-- `Input::whnf_under` (`parse/query.rs:29-34`): in the last pass of its query, the pass's checker opens the
operand's first `n` binders, `Checker::reduce` answers on the opened body, and the result is closed over the opened
locals as λs when there are any. -/
theorem whnf_under_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck1 ls bs r w0 ck2 ck', QueryStart inp (.Whnf e) ready store ∧
      QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck')) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (whnf_under_query h)
  obtain ⟨ck1, ls, bs, r, w0, ck2, hrun, hbs, hop, hlv, hnil, hbind⟩ := answer_whnf hans
  exact ⟨ready, store, t, s, ck, ck1, ls, bs, r, w0, ck2, ck', start, passes, hqc, hrun, hbs, hop, hlv, hnil, hbind,
    hw, hout⟩

#print axioms whnf_under_frame

/-- `Input::infer_under` (`parse/query.rs:38-43`): in the last pass of its query, the pass's checker opens the
operand's first `n` binders, `Checker::infer` answers on the opened body, and the result is closed over the opened
locals as Πs when there are any. -/
theorem infer_under_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ ready store t s ck ck1 ls bs r w0 ck2 ck', QueryStart inp (.Infer e) ready store ∧
      QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧ QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      parse.query.check_levels ck2 w0 = Result.ok (.Ok ()) ∧ (ls.val = [] → w = w0 ∧ ck' = ck2) ∧
      (ls.val ≠ [] → check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck')) ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } := by
  obtain ⟨ready, store, t, s, ck, ck', start, passes, ⟨hqc, hans, hw⟩, hout⟩ := query_last_pass (infer_under_query h)
  obtain ⟨ck1, ls, bs, r, w0, ck2, hrun, hbs, hop, hlv, hnil, hbind⟩ := answer_infer hans
  exact ⟨ready, store, t, s, ck, ck1, ls, bs, r, w0, ck2, ck', start, passes, hqc, hrun, hbs, hop, hlv, hnil, hbind,
    hw, hout⟩

#print axioms infer_under_frame

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::whnf_under` with binders to open (`parse/query.rs:29-34`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, in every
logical world agreeing with the final checker's world on the opened body, the opened locals' types and the
materialized local frame: for every well-formed telescope read from the operand's peeled binders and every typed
reading of the peeled body, the returned term has `n` λs whose domains match the source binders as `QueryPost`
asks, and a body read in the telescope as a term definitionally equal to the body's reading. The checker keeps the
pass's environment, context and known constants and extends its terms, which the returned input keeps with their
invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem whnf_under_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (h : parse.query.Input.whnf_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck1 ck2 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      QueryStart inp (.Whnf e) ready store ∧ QueryPasses ready.env params (.Whnf e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.reduce ck1 r = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 true = Result.ok (w, ck') ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < arenaLen t.scope.nodes →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
          ∀ (e₁ : Expr L.ζ L.ps.length n.val) (T : Expr L.ζ L.ps.length m),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₁ →
            ExprProjTeleOK L.E L.B L.nodes body₁ e₁ → (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
            ∃ (lamDoms : List U32) (resBody : U32) (w' : Expr L.ζ L.ps.length n.val),
              peelWrittenLams L.nodes n.val w = some (lamDoms, resBody) ∧
              (∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ lamDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody w' T ∧
              ExprProjTeleOK L.E L.B L.nodes resBody w' ∧
              (L.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ w'.subst Ξ.letSubst : T)) := by
  obtain ⟨ready, store, t, s, ck, ck1, ls, bs, r, w0, ck2, ck', start, passes, hqc, hrun, hbs, hred, hlv, -, hbind, hw, hout⟩ :=
    whnf_under_frame h
  have hrun0 := hrun
  cases hrun with
  | @cons _ _ _ _ _ _ q1 c1 ls1 bodyA r1 t1 bs1 _ _ _ hsA hsubA hpushA _ hrun2 =>
  cases hrun2 with
  | nil =>
  obtain rfl : r1 = r := by
    have e1 := vec_push_val hpushA
    rw [e1] at hbs
    simpa [alloc.vec.Vec.new] using hbs
  obtain ⟨ysl, hysl, hyslen⟩ := openSteps_locals hsA
  have hysl0 : ls.val = ysl := by simpa [alloc.vec.Vec.new] using hysl
  have hlsne : ls.val ≠ [] := by
    intro h0
    have := hyslen rfl
    rw [← hysl0, h0] at this
    simp at this
    omega
  have hbind' := hbind hlsne
  refine ⟨ready, store, s, t, ck, _, ck2, ck', ls, bs, r1, w0, start, passes, hqc, hrun0, hbs, hred, hbind', hw, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst hlt
  obtain ⟨G', Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, hloc, hmeta, hpar, -⟩ :=
    query_checker_ok (rows := rows) hqc hok hlw hinst hE hK hNat hst
  have hd0 := hqc.d
  obtain ⟨ta, hta⟩ := ho.decodes (by rw [hckt]; exact hlt)
  have hnil : List.Forall₂ (RawTermDenotes (arenaCell ck.en.t.scope.nodes)) (alloc.vec.Vec.new U32).val
      ([] : List RawTerm) := .nil
  have hne0 : (alloc.vec.Vec.new U32).val ≠ [] → ck.en.locals.val ≠ [] := fun h => absurd rfl h
  obtain ⟨hpA, hmA, -, hneA, tbA, fsA, htbA, hfsA⟩ := openSteps_post hF hsA hinv ho hmeta hta hnil hne0
  obtain ⟨hpSA, hrA⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hpA.inv hpA.outer
    hmA (by simpa [alloc.vec.Vec.deref] using hneA) htbA (by simpa [alloc.vec.Vec.deref] using hfsA) hsubA
  obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hlocs1, hxs, hob⟩ :=
    openSteps_first hF hsA hinv ho hmeta hta hnil hne0 rfl
  have hp1 : QuotePost rows G' Δ ck.en { c1.en with t := t1 } G' := hpA.trans hpSA
  have hrlt : r1.val < arenaLen t1.scope.nodes := by
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hrA
    exact arenaCell_some_lt hp1.outer.store.terms.nodesWF hnd
  obtain ⟨G'', hq, hlocs2, -, hw0lt, hmot⟩ := reduce_sound hF hp1.inv hp1.outer hrlt hred
  have hlen0 : ck.en.locals.val.length = 0 := by rw [hloc]; rfl
  rw [hlen0] at hob
  have hfsE : fsA = ids.map .free := by
    have h1 : List.Forall₂ (RawTermDenotes (arenaCell c1.en.t.scope.nodes)) xs fsA := by
      have := hfsA; rw [hls1] at this; simpa [alloc.vec.Vec.new] using this
    exact freeArgs_eq hxs h1
  subst hfsE
  have hx12 : ArenaExtends c1.en.t.scope.nodes ck2.en.t.scope.nodes := hpSA.xN.trans hq.xN
  have hloc2 : ck2.en.locals.val = [] ++ zs := by
    rw [hlocs2]
    change c1.en.locals.val = [] ++ zs
    rw [hlocs1, hloc]
  have hxslen : xs.length = n.val := by
    have h1 : ls.val = xs := by simpa [alloc.vec.Vec.new] using hls1
    rw [← h1, hysl0]
    exact hyslen rfl
  have hzlen : zs.length = n.val := by
    rw [(hob.length).2, ← (hob.length).1, ← hxs.length_eq, hxslen]
  obtain ⟨ys, hys, hfst, hyraw⟩ := opened_varOK (a := ck2.en.t.scope.nodes) (locals := ck2.en.locals)
    (hxs.imp fun _ _ h => hx12 _ _ h) (hob.mono hx12) hloc2 rfl
  have hnd_ids := (OpenedBinders.ids_ge hob).2
  have hn' : n.val = (n.val - 1) + 1 := by omega
  have hsmall : (alloc.vec.Vec.deref ls).val.length < 2 ^ 32 := by
    have := opened_vars_small hxs hnd_ids (k := n.val - 1) (by rw [← hn']; exact hpeelA)
    simpa [alloc.vec.Vec.deref, hls1, alloc.vec.Vec.new] using this
  obtain ⟨rw0, hrw0⟩ := hq.outer.decodes hw0lt
  obtain ⟨hpB, -, hwraw⟩ := checker_bind_post hF hq.inv hq.outer (by rw [hq.meta]; exact hmA)
    (by rw [hloc2]; intro h0; simp only [List.nil_append] at h0; rw [h0] at hzlen; simp at hzlen; omega)
    (by simpa [alloc.vec.Vec.deref, hls1, alloc.vec.Vec.new] using hys) hsmall hrw0 hbind'
  have hpAll : QuotePost rows G' Δ ck.en ck'.en G'' := (hp1.trans hq).trans hpB
  have ht' : inp'.t = ck'.en.t := by rw [hout]
  refine ⟨hpAll.env.trans hcke, hpAll.context.trans hckc, hpAll.known.trans hckk, hckt ▸ hpAll.xN,
    hckt ▸ hpAll.xL, ht', ?_, ?_, ?_, { Δ with locals := G''.locals Δ.context }, ?_⟩
  · rw [ht']; exact hpAll.outer.store
  · rw [ht']; exact hpAll.outer.levels
  · rw [ht']; exact hpAll.outer.inst
  intro L hL hps hu bs₁ body₁ hpeel1 m Ξ hP hwf e₁ T hd1 hp1' ht1
  have hlev : TermLevelsIn (engineWorld ck'.en) params.val w0 :=
    TermLevelsIn.mono_world hpB.wx
      (hq.inv.frame.params.trans hpar ▸ check_levels_sound hq.outer.store hq.outer.levels hlv)
  have hnd : ∀ u : U32, (engineWorld ck'.en).node u = L.nodes u.val := by
    intro u
    cases hw : (engineWorld ck'.en).node u with
    | some nd => exact (hL.nodesAgree u nd hw).symm
    | none =>
      cases hl : L.nodes u.val with
      | none => rfl
      | some nd => rw [hL.nodesAgreeInv u nd hl] at hw; cases hw
  have hnd' : ∀ u : U32, arenaCell ck'.en.t.scope.nodes u.val = L.nodes u.val := hnd
  have hxA : ArenaExtends c1.en.t.scope.nodes ck'.en.t.scope.nodes := hx12.trans hpB.xN
  have hA1 : peelWrittenBinders L.nodes n.val e = some (bsA, bodyA) := by
    rw [← peelWrittenBinders_congr hnd' n.val e]; exact peelWrittenBinders_mono hxA n.val e hpeelA
  rw [hA1] at hpeel1
  obtain ⟨rfl, rfl⟩ : bsA = bs₁ ∧ bodyA = body₁ := by simpa using hpeel1
  have hobL : OpenedBinders L.nodes List.nil 0 bsA ids zs := OpenedBinders.congr hnd' (hob.mono hxA)
  have hlenids : ids.length = n.val := by rw [(OpenedBinders.length hobL).1, hP.length]
  have hlocB : ck'.en.locals = ck2.en.locals := by
    obtain ⟨tb, hckB, -⟩ := checker_bind_scope hbind'
    subst hckB
    rfl
  have hlocF : ck'.en.locals.val = zs := by rw [hlocB, hloc2]; rfl
  have hOL : ∀ lid l, G''.locals Δ.context lid = some l → ∃ tyExpr, zs[l.index]? = some (tyExpr, l.value) ∧
      Replays (engineWorld ck'.en) G''.locals Δ (.eval CEnv.empty tyExpr l.ty) := by
    intro lid l hl
    obtain ⟨tyExpr, hget, hev⟩ := hpAll.inv.extra.openLocals lid l hl
    rw [hlocF] at hget
    exact ⟨tyExpr, hget, Evidence.replays hev rfl⟩
  obtain ⟨ρ, hΓ, hEnv, hrig, hfresh, hFree, hLoc⟩ := openedTele_sound hL.knownMatch hL hnd hOL
    (fun c hc => .inl (.inr hc)) (fun z hz c hc => .inr ⟨z, by rw [hlocF]; exact hz, hc⟩) hP hwf hlenids hobL
    (List.prefix_refl _)
  have hbodyA : RawTermDenotes L.nodes bodyA tbA := rawTermDenotes_congr hnd' (htbA.mono hxA)
  have hraL : RawTermDenotes L.nodes r1 (tbA.substBlock (ids.map .free) 0) :=
    rawTermDenotes_congr hnd' (hrA.mono (hq.xN.trans hpB.xN))
  have hmbA := exprDenotes_maxBound hd1 hbodyA
  obtain ⟨hdA, hpA'⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids (fun _ _ => rfl) hnd_ids hd1 hp1'
    0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hbodyA (by omega) hraL
  have havA : ∀ i, i < n.val → Avoids (engineWorld ck'.en) r1 i :=
    fun i _ => avoids_of_maxBound hnd hraL (d := 0)
      (by simpa using maxBound_substBlock_free ids tbA 0 (by omega)) (Nat.zero_le i)
  have hids : ∀ j (hj : j < ids.length), ids[j].val = j := fun j hj => by
    simpa using OpenedBinders.ids_val hobL j hj
  obtain ⟨hfa, -⟩ := freeMapAgrees_of_opened hlenids hnd_ids hids hfresh hFree
  have hd1' : ({ c1.en with t := t1 } : nbe.Engine).d = 0#u32 := by rw [hp1.d]; exact hd0
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context }
      ({ c1.en with t := t1 } : nbe.Engine).d.val Ξ.toCtx ρ Ξ _ Ξ.letSubst :=
    ⟨hΓ, CtxEquiv.refl hΓ, fun _ => .inl rfl, hfa, hLoc, fun lvl h => absurd (hrig lvl) h,
      by rw [hd1']; exact Nat.zero_le _, fun j _ _ h => by rw [hrig j] at h; cases h⟩
  obtain ⟨r', hdr, hpr, hconv, -⟩ := hmot g (engineWorld ck'.en) G''.locals { Δ with locals := G''.locals Δ.context }
    L hpB.wx (fun _ _ _ h => h) (oframe_of_localTable G''.locals Δ) (hL.of_sub fun c hc => .inl hc)
    (hps.trans hpar.symm) hu (hpar ▸ hlev) Ξ.toCtx ρ Ξ _ Ξ.letSubst hfr hEnv havA e₁ hdA hpA' ⟨T, ht1⟩
  have hwL : RawTermDenotes L.nodes w (closeStack (bindRaw true ys rw0) List.nil 0) :=
    rawTermDenotes_congr hnd' hwraw
  obtain ⟨ds, bodyw, hR, hdslen, hdsraw, hbodyraw⟩ := bindRaw_reclosed true ys List.nil hwL
  have hyslen : ys.length = n.val := by
    have := congrArg List.length hfst
    simpa [hlenids] using this
  have hD := domainsRead_of_opened hP hobL (by rw [hdslen, hyslen, hP.length]) fun i hd hz =>
    ⟨ys[i].2, rawTermDenotes_congr hnd' ((hyraw i (by omega) hz).mono hpB.xN), by
      have := hdsraw i hd (by omega)
      simpa [List.map_take, hfst] using this⟩
  obtain ⟨-, hRDM⟩ := returnedDomainsMatch_of_domainsRead hD hwf
  have hrw0L : RawTermDenotes L.nodes w0 rw0 := rawTermDenotes_congr hnd' (hrw0.mono hpB.xN)
  obtain ⟨hdb, hpb⟩ := exprDenotes_reclose hlenids hnd_ids hdr hpr hrw0L (by simpa [hfst] using hbodyraw)
  have hconvT := hconv T ht1
  refine ⟨ds, bodyw, r', ?_, hRDM, ⟨hdb, hconvT.right, fun w₂ h₂ =>
    exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hdb h₂ hconvT.right⟩, hpb, hconvT⟩
  rw [← hyslen, ← hdslen]
  exact hR.peelLams

#print axioms whnf_under_sound

open Metalean Metalean.Checker.Value Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::infer_under` with binders to open (`parse/query.rs:38-43`): at the last pass of its query, over terms
satisfying the term-store and environment invariants and any store invariant of the pass's store, in every
logical world agreeing with the final checker's world on the opened body, the opened locals' types and the
materialized local frame: for safely scoped input and every well-formed telescope read from its peeled binders,
the returned term has `n` Πs whose domains match the source binders as `QueryPost` asks, and a body read in the
telescope as a type of a reading of the peeled body. The checker keeps the pass's environment, context and known
constants and extends its terms, which the returned input keeps with their invariants. The store invariant's native field
is the receipt for the store's verdict map; `VerdictsOK` of that map at the pass's terms gives it
(`VerdictsOK.nativeOK_static`). -/
theorem infer_under_sound (hF : NativeAuthorizedFrame) {g : GenContextC} {rows : U32 → Option env.Decl}
    {kn : nbe.Known} {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {e w : U32} {n : Usize}
    (hn : 0 < n.val) (h : parse.query.Input.infer_under inp params e n = Result.ok (.Ok w, inp')) :
    ∃ (ready : parse.Input) (store s : nbe.Store) (t : term.Terms) (ck ck1 ck2 ck' : check.Checker) (ls bs : alloc.vec.Vec U32) (r w0 : U32),
      QueryStart inp (.Infer e) ready store ∧ QueryPasses ready.env params (.Infer e) n ready.t store (t, s) ∧
      QueryChecker ready.env params t s ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [r] ∧ check.Checker.infer ck1 r true = Result.ok (.Ok w0, ck2) ∧
      check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 false = Result.ok (w, ck') ∧
      ck'.en.wanted = none ∧ inp' = { ready with t := ck'.en.t } ∧
      ∀ G, (StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
        EnvOK t ready.env synthetic.Context.LIVE rows →
        nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld t ready.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld t ready.env synthetic.Context.LIVE kn)) →
        StoreInv (staticWorld t ready.env synthetic.Context.LIVE kn) G s ready.env →
        e.val < arenaLen t.scope.nodes →
        ck'.en.env = ready.env ∧ ck'.en.context = synthetic.Context.LIVE ∧ ck'.en.known = kn ∧
        ArenaExtends t.scope.nodes ck'.en.t.scope.nodes ∧ ArenaExtends t.u.levels ck'.en.t.u.levels ∧
        inp'.t = ck'.en.t ∧ StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
        ∃ Δfin : Ctx, ∀ (L : LogicalWorld),
          WorldAgreesC (engineWorld ck'.en) g (fun c => (CTermNames (engineWorld ck'.en).node r c ∨
            CCtxNames (engineWorld ck'.en).node Δfin c) ∨
            ∃ z ∈ ck'.en.locals.val, CTermNames (engineWorld ck'.en).node z.1 c) L →
          L.ps = params.val → L.unsafe_ = false →
          ∀ {pre' : punitEnv.as ⟶ L.E.as} (B' : BindingTable L.E pre') (A : CapturedArenas),
            A.nodes = L.nodes → SafeScopedExpr B' A L.ps 0 e →
          ∀ (bs₁ : List (U32 ⊕ (U32 × U32))) (body₁ : U32),
            peelWrittenBinders L.nodes n.val e = some (bs₁, body₁) →
          ∀ (m : Nat) (Ξ : LocalTele L.ζ L.ps.length n.val m), PeelTeleReads L bs₁ Ξ → LocalTeleWF L.E Ξ →
            ∃ (piDoms : List U32) (resBody : U32) (e₀ T : Expr L.ζ L.ps.length n.val) (uT : Level L.ps.length),
              peelWrittenPis L.nodes n.val w = some (piDoms, resBody) ∧
              (∀ A' : CapturedArenas, A'.nodes = L.nodes → A'.levels = L.srcLevels →
                ReturnedDomainsMatch L.E L.B A' L.ps L.hnodup Ξ piDoms) ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) resBody T (.sort uT) ∧
              ExprProjTeleOK L.E L.B L.nodes resBody T ∧
              TypedRead L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) body₁ e₀
                (T.subst Ξ.letSubst) ∧
              ExprProjTeleOK L.E L.B L.nodes body₁ e₀ ∧
              (L.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
              (L.E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T.subst Ξ.letSubst)) := by
  obtain ⟨ready, store, t, s, ck, ck1, ls, bs, r, w0, ck2, ck', start, passes, hqc, hrun, hbs, hinf, hlv, -, hbind, hw, hout⟩ :=
    infer_under_frame h
  have hrun0 := hrun
  cases hrun with
  | @cons _ _ _ _ _ _ q1 c1 ls1 bodyA r1 t1 bs1 _ _ _ hsA hsubA hpushA _ hrun2 =>
  cases hrun2 with
  | nil =>
  obtain rfl : r1 = r := by
    have e1 := vec_push_val hpushA
    rw [e1] at hbs
    simpa [alloc.vec.Vec.new] using hbs
  obtain ⟨ysl, hysl, hyslen⟩ := openSteps_locals hsA
  have hysl0 : ls.val = ysl := by simpa [alloc.vec.Vec.new] using hysl
  have hlsne : ls.val ≠ [] := by
    intro h0
    have := hyslen rfl
    rw [← hysl0, h0] at this
    simp at this
    omega
  have hbind' := hbind hlsne
  refine ⟨ready, store, s, t, ck, _, ck2, ck', ls, bs, r1, w0, start, passes, hqc, hrun0, hbs, hinf, hbind', hw, hout, ?_⟩
  intro G hok hlw hinst hE hK hNat hst hlt
  obtain ⟨G', Δ, hinv, ho, -, -, hckt, hcke, hckc, hckk, hloc, hmeta, hpar, hus, -⟩ :=
    query_checker_ok (rows := rows) hqc hok hlw hinst hE hK hNat hst
  have hd0 := hqc.d
  obtain ⟨ta, hta⟩ := ho.decodes (by rw [hckt]; exact hlt)
  have hnil : List.Forall₂ (RawTermDenotes (arenaCell ck.en.t.scope.nodes)) (alloc.vec.Vec.new U32).val
      ([] : List RawTerm) := .nil
  have hne0 : (alloc.vec.Vec.new U32).val ≠ [] → ck.en.locals.val ≠ [] := fun h => absurd rfl h
  obtain ⟨hpA, hmA, -, hneA, tbA, fsA, htbA, hfsA⟩ := openSteps_post hF hsA hinv ho hmeta hta hnil hne0
  obtain ⟨hpSA, hrA⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hpA.inv hpA.outer
    hmA (by simpa [alloc.vec.Vec.deref] using hneA) htbA (by simpa [alloc.vec.Vec.deref] using hfsA) hsubA
  obtain ⟨bsA, xs, ids, zs, hpeelA, hls1, hlocs1, hxs, hob⟩ :=
    openSteps_first hF hsA hinv ho hmeta hta hnil hne0 rfl
  have hp1 : QuotePost rows G' Δ ck.en { c1.en with t := t1 } G' := hpA.trans hpSA
  have hrlt : r1.val < arenaLen t1.scope.nodes := by
    obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hrA
    exact arenaCell_some_lt hp1.outer.store.terms.nodesWF hnd
  obtain ⟨G'', hq, hlocs2, -, hw0lt, hmot⟩ := infer_sound hF hp1.inv hp1.outer hus hinf
  have hlen0 : ck.en.locals.val.length = 0 := by rw [hloc]; rfl
  rw [hlen0] at hob
  have hfsE : fsA = ids.map .free := by
    have h1 : List.Forall₂ (RawTermDenotes (arenaCell c1.en.t.scope.nodes)) xs fsA := by
      have := hfsA; rw [hls1] at this; simpa [alloc.vec.Vec.new] using this
    exact freeArgs_eq hxs h1
  subst hfsE
  have hx12 : ArenaExtends c1.en.t.scope.nodes ck2.en.t.scope.nodes := hpSA.xN.trans hq.xN
  have hloc2 : ck2.en.locals.val = [] ++ zs := by
    rw [hlocs2]
    change c1.en.locals.val = [] ++ zs
    rw [hlocs1, hloc]
  have hxslen : xs.length = n.val := by
    have h1 : ls.val = xs := by simpa [alloc.vec.Vec.new] using hls1
    rw [← h1, hysl0]
    exact hyslen rfl
  have hzlen : zs.length = n.val := by
    rw [(hob.length).2, ← (hob.length).1, ← hxs.length_eq, hxslen]
  obtain ⟨ys, hys, hfst, hyraw⟩ := opened_varOK (a := ck2.en.t.scope.nodes) (locals := ck2.en.locals)
    (hxs.imp fun _ _ h => hx12 _ _ h) (hob.mono hx12) hloc2 rfl
  have hnd_ids := (OpenedBinders.ids_ge hob).2
  have hn' : n.val = (n.val - 1) + 1 := by omega
  have hsmall : (alloc.vec.Vec.deref ls).val.length < 2 ^ 32 := by
    have := opened_vars_small hxs hnd_ids (k := n.val - 1) (by rw [← hn']; exact hpeelA)
    simpa [alloc.vec.Vec.deref, hls1, alloc.vec.Vec.new] using this
  obtain ⟨rw0, hrw0⟩ := hq.outer.decodes hw0lt
  obtain ⟨hpB, -, hwraw⟩ := checker_bind_post hF hq.inv hq.outer (by rw [hq.meta]; exact hmA)
    (by rw [hloc2]; intro h0; simp only [List.nil_append] at h0; rw [h0] at hzlen; simp at hzlen; omega)
    (by simpa [alloc.vec.Vec.deref, hls1, alloc.vec.Vec.new] using hys) hsmall hrw0 hbind'
  have hpAll : QuotePost rows G' Δ ck.en ck'.en G'' := (hp1.trans hq).trans hpB
  have ht' : inp'.t = ck'.en.t := by rw [hout]
  refine ⟨hpAll.env.trans hcke, hpAll.context.trans hckc, hpAll.known.trans hckk, hckt ▸ hpAll.xN,
    hckt ▸ hpAll.xL, ht', ?_, ?_, ?_, { Δ with locals := G''.locals Δ.context }, ?_⟩
  · rw [ht']; exact hpAll.outer.store
  · rw [ht']; exact hpAll.outer.levels
  · rw [ht']; exact hpAll.outer.inst
  intro L hL hps hu pre' B' Ar hAr hsafe bs₁ body₁ hpeel1 m Ξ hP hwf
  have hlev : TermLevelsIn (engineWorld ck'.en) params.val w0 :=
    TermLevelsIn.mono_world hpB.wx
      (hq.inv.frame.params.trans hpar ▸ check_levels_sound hq.outer.store hq.outer.levels hlv)
  have hnd : ∀ u : U32, (engineWorld ck'.en).node u = L.nodes u.val := by
    intro u
    cases hw : (engineWorld ck'.en).node u with
    | some nd => exact (hL.nodesAgree u nd hw).symm
    | none =>
      cases hl : L.nodes u.val with
      | none => rfl
      | some nd => rw [hL.nodesAgreeInv u nd hl] at hw; cases hw
  have hnd' : ∀ u : U32, arenaCell ck'.en.t.scope.nodes u.val = L.nodes u.val := hnd
  have hxA : ArenaExtends c1.en.t.scope.nodes ck'.en.t.scope.nodes := hx12.trans hpB.xN
  have hA1 : peelWrittenBinders L.nodes n.val e = some (bsA, bodyA) := by
    rw [← peelWrittenBinders_congr hnd' n.val e]; exact peelWrittenBinders_mono hxA n.val e hpeelA
  rw [hA1] at hpeel1
  obtain ⟨rfl, rfl⟩ : bsA = bs₁ ∧ bodyA = body₁ := by simpa using hpeel1
  have hobL : OpenedBinders L.nodes List.nil 0 bsA ids zs := OpenedBinders.congr hnd' (hob.mono hxA)
  have hlenids : ids.length = n.val := by rw [(OpenedBinders.length hobL).1, hP.length]
  have hlocB : ck'.en.locals = ck2.en.locals := by
    obtain ⟨tb, hckB, -⟩ := checker_bind_scope hbind'
    subst hckB
    rfl
  have hlocF : ck'.en.locals.val = zs := by rw [hlocB, hloc2]; rfl
  have hOL : ∀ lid l, G''.locals Δ.context lid = some l → ∃ tyExpr, zs[l.index]? = some (tyExpr, l.value) ∧
      Replays (engineWorld ck'.en) G''.locals Δ (.eval CEnv.empty tyExpr l.ty) := by
    intro lid l hl
    obtain ⟨tyExpr, hget, hev⟩ := hpAll.inv.extra.openLocals lid l hl
    rw [hlocF] at hget
    exact ⟨tyExpr, hget, Evidence.replays hev rfl⟩
  obtain ⟨ρ, hΓ, hEnv, hrig, hfresh, hFree, hLoc⟩ := openedTele_sound hL.knownMatch hL hnd hOL
    (fun c hc => .inl (.inr hc)) (fun z hz c hc => .inr ⟨z, by rw [hlocF]; exact hz, hc⟩) hP hwf hlenids hobL
    (List.prefix_refl _)
  have hbodyA : RawTermDenotes L.nodes bodyA tbA := rawTermDenotes_congr hnd' (htbA.mono hxA)
  have hraL : RawTermDenotes L.nodes r1 (tbA.substBlock (ids.map .free) 0) :=
    rawTermDenotes_congr hnd' (hrA.mono (hq.xN.trans hpB.xN))
  have hsafeB := safeScoped_peel n.val hsafe (by rw [hAr]; exact hA1)
  obtain ⟨hfreeA, hmbA⟩ := safeScoped_raw hsafeB (by rw [hAr]; exact hbodyA)
  have havA : ∀ i, i < n.val → Avoids (engineWorld ck'.en) r1 i :=
    fun i _ => avoids_of_maxBound hnd hraL (d := 0)
      (by simpa using maxBound_substBlock_free ids tbA 0 (by omega)) (Nat.zero_le i)
  have hids : ∀ j (hj : j < ids.length), ids[j].val = j := fun j hj => by
    simpa using OpenedBinders.ids_val hobL j hj
  obtain ⟨hfa, htot⟩ := freeMapAgrees_of_opened hlenids hnd_ids hids hfresh hFree
  have hlocOK : LocalsOK (engineWorld ck'.en) L Ξ.toCtx ρ ({ Δ with locals := G''.locals Δ.context } : Ctx).locals :=
    ⟨fun lid l hl => by
      obtain ⟨tyExpr, hget, -⟩ := hOL lid l hl
      have := (List.getElem?_eq_some_iff.mp hget).1
      exact htot l.index (by omega), hLoc⟩
  have hd1' : ({ c1.en with t := t1 } : nbe.Engine).d = 0#u32 := by rw [hp1.d]; exact hd0
  have hfr : QuoteFrame (engineWorld ck'.en) L { Δ with locals := G''.locals Δ.context }
      ({ c1.en with t := t1 } : nbe.Engine).d.val Ξ.toCtx ρ Ξ _ Ξ.letSubst :=
    ⟨hΓ, CtxEquiv.refl hΓ, fun _ => .inl rfl, hfa, hLoc, fun lvl h => absurd (hrig lvl) h,
      by rw [hd1']; exact Nat.zero_le _, fun j _ _ h => by rw [hrig j] at h; cases h⟩
  obtain ⟨e', T', hde, hpe, htyE, -, r', hdr, hpr, hconv, -⟩ := hmot g (engineWorld ck'.en) G''.locals
    { Δ with locals := G''.locals Δ.context } L hpB.wx (fun _ _ _ h => h) (oframe_of_localTable G''.locals Δ)
    (hL.of_sub fun c hc => .inl hc) (hps.trans hpar.symm) hu (hpar ▸ hlev) Ξ.toCtx ρ Ξ _ Ξ.letSubst hfr hlocOK
    hEnv havA
  have hid := closeStack_substBlock_free hnd_ids tbA 0 hfreeA (by omega)
  obtain ⟨hd0', hp0'⟩ := exprDenotes_reclose hlenids hnd_ids hde hpe hraL (by rw [hid]; exact hbodyA)
  have hwL : RawTermDenotes L.nodes w (closeStack (bindRaw false ys rw0) List.nil 0) :=
    rawTermDenotes_congr hnd' hwraw
  obtain ⟨ds, bodyw, hR, hdslen, hdsraw, hbodyraw⟩ := bindRaw_reclosed false ys List.nil hwL
  have hyslen : ys.length = n.val := by
    have := congrArg List.length hfst
    simpa [hlenids] using this
  have hD := domainsRead_of_opened hP hobL (by rw [hdslen, hyslen, hP.length]) fun i hd hz =>
    ⟨ys[i].2, rawTermDenotes_congr hnd' ((hyraw i (by omega) hz).mono hpB.xN), by
      have := hdsraw i hd (by omega)
      simpa [List.map_take, hfst] using this⟩
  obtain ⟨-, hRDM⟩ := returnedDomainsMatch_of_domainsRead hD hwf
  have hrw0L : RawTermDenotes L.nodes w0 rw0 := rawTermDenotes_congr hnd' (hrw0.mono hpB.xN)
  obtain ⟨hdb, hpb⟩ := exprDenotes_reclose hlenids hnd_ids hdr hpr hrw0L (by simpa [hfst] using hbodyraw)
  obtain ⟨u, hTs⟩ := htyE.regular
  have hTr := hconv _ hTs
  have hty0 := Defeq.defeqDF hTr htyE
  refine ⟨ds, bodyw, e', r', u, ?_, hRDM,
    ⟨hdb, hTr.right, fun w₂ h₂ => exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hdb h₂ hTr.right⟩,
    hpb, ⟨hd0', hty0, fun e₂ h₂ => exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hd0' h₂ hty0⟩,
    hp0', hTr.right, hty0⟩
  rw [← hyslen, ← hdslen]
  exact hR.peelPis

#print axioms infer_under_sound

end Layered.Check
