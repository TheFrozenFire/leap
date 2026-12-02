import Layered.Check.Transaction
import Layered.Check.CheckBlockNested

/-!
# Queries (`parse/query.rs`)

`Input::whnf_under`, `Input::infer_under` and `Input::is_def_eq_under` flush, open the first `n` binders
of their operands as locals of a fresh checker and run reduction, inference or conversion on the
bodies. Without binders to open, `open` gives back the operands themselves and leaves the checker as
it is.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- `Terms::subst_many` with no values returns its term and keeps the terms. -/
theorem subst_many_nil_eq {t t' : term.Terms} {e r : U32} {values : Slice U32} (hvs : values.val = [])
    (h : term.Terms.subst_many t e values = Result.ok (r, t')) : r = e ∧ t' = t := by
  refine ⟨?_, subst_many_nil hvs h⟩
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · rename_i hone
    have hlen : values.val.length = 1 := by simpa [Slice.len] using congrArg UScalar.val hone
    rw [hvs] at hlen
    cases hlen
  · obtain ⟨v, hvv, h⟩ := bind_eq_ok h
    have hvval : v.val = values.val := by
      have hsp := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 values (fun _ _ => rfl)
      rw [hvv, WP.spec_ok] at hsp
      rw [hsp]
      rfl
    obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.many at hs
    obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hs
    · cases Result.ok_injective hs
      simp only [core.option.Option.expect] at hi
      exact (Result.ok_injective hi).symm
    · rename_i hne
      simp [hvval, hvs] at hne

/-- Opening no binders stops at once with the term itself. -/
theorem open_loop0_loop0_stop (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out → ¬ i.val < n.val →
        out = Sum.inr (c, locals, e) := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h hge
  have hlt : ¬ i < n := hge
  simp only [hlt, ↓reduceIte] at h
  exact (Result.ok_injective h).symm

theorem open_loop0_zero (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out → n.val = 0 → locals.val = [] →
        ∃ bodies' : alloc.vec.Vec U32, out = (.Ok (locals, bodies'), c) ∧
          bodies'.val = bodies.val ++ iter.iter.slice.val.drop iter.iter.i := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h hn hl
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, -⟩
  · refine ⟨bodies, (Result.ok_injective h).symm, ?_⟩
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases open_loop0_loop0_stop _ _ _ _ _ _ _ hs (by rw [hn]; exact Nat.not_lt_zero _)
    obtain ⟨⟨i0, t1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨hi0, ht1⟩ := subst_many_nil_eq (h := hsub) (by simpa [alloc.vec.Vec.deref] using hl)
    subst hi0
    subst ht1
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨bodies', hout, hval⟩ := ih iter1 c locals b1 out h hn hl
    refine ⟨bodies', hout, ?_⟩
    rw [hval, Leap.Refinement.Models.vec_push_val hb1, hsl, hi, List.append_assoc]
    congr 1
    exact (List.drop_eq_getElem_cons hlt).symm

/-- `open` with no binders to open (`parse/query.rs:54-84`) gives back the operands as bodies, with
no locals, and leaves the checker as it is. -/
theorem open_zero {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hn : n.val = 0) (h : parse.query.open ck es n = Result.ok (r, ck')) :
    ∃ bodies : alloc.vec.Vec U32, r = .Ok (alloc.vec.Vec.new U32, bodies) ∧ bodies.val = es.val ∧ ck' = ck := by
  unfold parse.query.open at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  obtain ⟨bodies', hout, hval⟩ := open_loop0_zero _ _ _ _ _ _ h hn rfl
  obtain ⟨hr, rfl⟩ := Prod.mk.inj hout
  exact ⟨bodies', hr, by simpa [alloc.vec.Vec.new] using hval, rfl⟩

#print axioms open_zero

theorem vec_index_usize_val {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  cases hg : v.val[i.val]? with
  | none => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; exact absurd h (by simp)
  | some y => rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at h; cases Result.ok_injective h; rfl

/-- `Input::is_def_eq_under` with no binders to open (`parse/query.rs:41-50`) answers `true` only after
a successful flush, from `Checker::defeq` on the operands themselves in a fresh checker over the
flushed terms and environment, whose terms it keeps. -/
theorem is_def_eq_under_zero_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32}
    {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')) :
    ∃ inp1 s ck ck', parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      check.Checker.defeq ck a b = Result.ok (.Ok true, ck') ∧
      inp' = { inp1 with t := ck'.en.t } := by
  unfold parse.query.Input.is_def_eq_under at h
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
    unfold parse.query.Input.is_def_eq_under.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolErrorDiagnostic.call_mut
      at hcall
    obtain ⟨sl, hsl, hc1⟩ := bind_eq_ok hcall
    obtain ⟨rc, hop, hc2⟩ := bind_eq_ok hc1
    obtain ⟨r2, c2⟩ := rc
    obtain ⟨bodies, hr2, hbv, hck2⟩ := open_zero hn hop
    subst hr2
    subst hck2
    have hslv : sl.val = [a, b] := by
      rw [← Result.ok_injective hsl]
      rfl
    obtain ⟨i3, hi3, hc3⟩ := bind_eq_ok hc2
    obtain ⟨i4, hi4, hc4⟩ := bind_eq_ok hc3
    have h3 := vec_index_usize_val hi3
    have h4 := vec_index_usize_val hi4
    rw [hbv, hslv] at h3 h4
    have ha3 : a = i3 := Option.some.inj h3
    have hb4 : b = i4 := Option.some.inj h4
    subst ha3
    subst hb4
    obtain ⟨⟨r3, c3⟩, hdef, hc5⟩ := bind_eq_ok hc4
    have hc := Result.ok_injective hc5
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
    obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
    unfold check.Checker.into_parts nbe.Engine.into_parts at hip
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hip)
    rw [hr1] at hdef
    exact ⟨self1, s, _, c3, hfl, hs, hck, hdef, rfl⟩

#print axioms is_def_eq_under_zero_frame

open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound Leap.Refinement.Levels in
/-- `Input::is_def_eq_under` answering `true` with no binders to open (`parse/query.rs:41-50`): after its
flush, over a flushed input satisfying the term-store and environment invariants, any two typed
readings of the operands are definitionally equal in every logical world agreeing with the flushed
input's static world on the operands' names. -/
theorem is_def_eq_under_zero_sound {g : GenContextC} {rows : U32 → Option env.Decl} {kn : nbe.Known}
    {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32} {n : Usize} (hn : n.val = 0)
    (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')) :
    ∃ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧ inp' = { inp1 with t := inp'.t } ∧
      (StoreOK inp1.t.u.levels inp1.t.scope → LevelArenaWF inp1.t.u.levels → InstOK inp1.t →
        (∀ (k : Nat) (m : scope_backend.Meta), arenaCell inp1.t.scope.«meta» k = some m → m.free.val = 0) →
        EnvOK inp1.t inp1.env synthetic.Context.LIVE rows →
        nbe.Known.new inp1.env synthetic.Context.LIVE = Result.ok kn →
        (∀ m, (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).authorized m →
          NatReservedOK (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)) →
        PinD2StringFallback (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) →
        GenKnownMatch (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) g →
        ∀ (L : LogicalWorld),
          WorldAgreesC (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) g
            (fun c => CTermNames (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).node a c ∨
              CTermNames (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn).node b c) L →
          ∀ (a' b' Ta Tb : Expr L.ζ L.ps.length 0),
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) a a' →
            ExprProjTeleOK L.E L.B L.nodes a a' →
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) b b' →
            ExprProjTeleOK L.E L.B L.nodes b b' →
            (L.E[.nil] ⊢ a' : Ta) → (L.E[.nil] ⊢ b' : Tb) → L.E[.nil] ⊢ a' ≡ b' : Ta) := by
  obtain ⟨inp1, s, ck, ck', hfl, hs, hck, hdef, hout⟩ := is_def_eq_under_zero_frame hn h
  refine ⟨inp1, hfl, by rw [hout], ?_⟩
  intro hok hlw hinst hpin hE hK hNat hPinD2 hkm L hL a' b' Ta Tb hdA hpA hdB hpB htA htB
  have hst := (store_default_inv (W := staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)
    (env := inp1.env) hs).1
  obtain ⟨G', Δ, hinv, -, hWe, -, -, -, -, -, hloc, -⟩ :=
    checker_with_safety_ok (rows := rows) (by unfold check.Checker.new at hck; exact hck) hok hlw hinst hpin hE hK
      (worldOf_static _ _ _) hNat hPinD2 hst
  rw [hWe] at hinv
  obtain ⟨G'', va, vb, hpost, -, hEvA, hEvB, hConv⟩ := checker_defeq_true _ hPinD2 hinv hdef
  have hnl : ∀ lid, G''.locals Δ.context lid = none := fun lid => by
    cases hgl : G''.locals Δ.context lid with
    | none => rfl
    | some l =>
      obtain ⟨_, hget, _⟩ := hpost.inv.extra.openLocals lid l hgl
      rw [hpost.sameLocalsVec, hloc] at hget
      cases hget
  have hL' : WorldAgreesC (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn) g
      (OpenPairNames (staticWorld inp1.t inp1.env synthetic.Context.LIVE kn)
        { Δ with locals := G''.locals Δ.context } a b) L :=
    hL.of_sub fun c hc => by
      rcases hc with hctx | ha | hb
      · obtain ⟨lid, l, hl, _⟩ := hctx
        change G''.locals Δ.context lid = some l at hl
        rw [hnl] at hl
        cases hl
      · exact .inl ha
      · exact .inr hb
  have hEq := checker_defeq_sound hkm hEvA hEvB hConv L hL' 0 .nil VarMap.empty .nil (fun _ => none) Subst.id
    a' b' Ta Tb .nil (fun v => v.elim0) (fun _ h => absurd rfl h) (fun _ _ _ _ h => by cases h)
    FreeMapSound.empty (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    hdA hpA hdB hpB (by rwa [Expr.subst_id]) (by rwa [Expr.subst_id])
  rw [Expr.subst_id, Expr.subst_id] at hEq
  exact hEq.1

#print axioms is_def_eq_under_zero_sound

/-! ### Opening binders -/

/-- The binders `open` peels off a query operand (`parse/query.rs:54-84`): on the first operand
(`q = 0`) every λ or let opens a checker local over its type, and its value for a let, with the earlier
locals substituted for the bound variables; on the others it only steps under the binder. -/
inductive OpenSteps (q : Usize) :
    check.Checker → alloc.vec.Vec U32 → U32 → Nat → check.Checker → alloc.vec.Vec U32 → U32 → Prop
  | done {c ls e} : OpenSteps q c ls e 0 c ls e
  | lamFirst {c ls e ty b ty1 t1 x c1 ls1 k c' ls' body} :
      q = 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Lam ty b) →
      term.Terms.subst_many c.en.t ty (alloc.vec.Vec.deref ls) = Result.ok (ty1, t1) →
      check.Checker.local { c with en := { c.en with t := t1 } } ty1 none none = Result.ok (x, c1) →
      alloc.vec.Vec.push ls x = Result.ok ls1 →
      OpenSteps q c1 ls1 b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | letFirst {c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body} :
      q = 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Let ty v b) →
      term.Terms.subst_many c.en.t ty (alloc.vec.Vec.deref ls) = Result.ok (ty1, t1) →
      term.Terms.subst_many t1 v (alloc.vec.Vec.deref ls) = Result.ok (v1, t2) →
      check.Checker.local { c with en := { c.en with t := t2 } } ty1 (some v1) none = Result.ok (x, c1) →
      alloc.vec.Vec.push ls x = Result.ok ls1 →
      OpenSteps q c1 ls1 b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | lamLater {c ls e ty b k c' ls' body} :
      q ≠ 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Lam ty b) →
      OpenSteps q c ls b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body
  | letLater {c ls e ty v b k c' ls' body} :
      q ≠ 0#usize →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index c.en.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (.Let ty v b) →
      OpenSteps q c ls b k c' ls' body → OpenSteps q c ls e (k + 1) c' ls' body

theorem usize_add_one_val {x y : Usize} (h : x + 1#usize = Result.ok y) : y.val = x.val + 1 := by
  have hs := UScalar.add_equiv x 1#usize
  rw [h] at hs
  simp only [Result.match.ok] at hs
  simpa using hs.2.1

/-- The binder loop of `open` (`parse/query.rs:60-78`) peels the binders from position `i` to `n`. -/
theorem open_loop0_loop0_ok (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out → i.val ≤ n.val →
        ∀ c' ls' body, out = Sum.inr (c', ls', body) → OpenSteps q c locals e (n.val - i.val) c' ls' body := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h hle c' ls' body hout
  subst hout
  by_cases hlt : i < n
  · have hlt' : i.val < n.val := hlt
    simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have hk : n.val - i.val = (n.val - (i.val + 1)) + 1 := by omega
    cases n1 with
    | Lam ty b =>
      by_cases hq : q = 0#usize
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective h3
        obtain ⟨⟨ty1, t1⟩, hty, hin1⟩ := bind_eq_ok hin
        obtain ⟨⟨x, ck⟩, hloc, hin2⟩ := bind_eq_ok hin1
        obtain ⟨ls2, hpush, hin3⟩ := bind_eq_ok hin2
        cases Result.ok_injective hin3
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .lamFirst hq hn1 hty hloc hpush ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective hx
        cases Result.ok_injective h3
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .lamLater hq hn1 ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
    | Let ty v b =>
      by_cases hq : q = 0#usize
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective h3
        obtain ⟨⟨ty1, t1⟩, hty, hin1⟩ := bind_eq_ok hin
        obtain ⟨⟨v1, t2⟩, hv1, hin2⟩ := bind_eq_ok hin1
        obtain ⟨⟨x, ck⟩, hloc, hin3⟩ := bind_eq_ok hin2
        obtain ⟨ls2, hpush, hin4⟩ := bind_eq_ok hin3
        cases Result.ok_injective hin4
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .letFirst hq hn1 hty hv1 hloc hpush ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
      · simp only [hq, ↓reduceIte] at hs1
        obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
        cases Result.ok_injective hx
        cases Result.ok_injective h3
        obtain ⟨i2, hi2, h6⟩ := bind_eq_ok h2
        rw [hk]
        refine .letLater hq hn1 ?_
        have := usize_add_one_val hi2
        have h' := ih _ _ _ _ _ h6 (by omega) _ _ _ rfl
        rwa [this] at h'
    | _ =>
      iterate 6 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective h2
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have : n.val - i.val = 0 := by have : ¬ i.val < n.val := hlt; omega
    rw [this]
    exact .done

#print axioms open_loop0_loop0_ok

/-- `open` over the operands from the `q`-th on (`parse/query.rs:54-84`): each operand's binders are
peeled, its body has the opened locals substituted for its bound variables and is collected. -/
inductive OpenRun (n : Usize) :
    check.Checker → alloc.vec.Vec U32 → alloc.vec.Vec U32 → List U32 → Usize →
      check.Checker → alloc.vec.Vec U32 → alloc.vec.Vec U32 → Prop
  | nil {c ls bs q} : OpenRun n c ls bs List.nil q c ls bs
  | cons {c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs'} :
      OpenSteps q c ls e n.val c1 ls1 body →
      term.Terms.subst_many c1.en.t body (alloc.vec.Vec.deref ls1) = Result.ok (r, t1) →
      alloc.vec.Vec.push bs r = Result.ok bs1 →
      q'.val = q.val + 1 →
      OpenRun n { c1 with en := { c1.en with t := t1 } } ls1 bs1 es q' c' ls' bs' →
      OpenRun n c ls bs (e :: es) q c' ls' bs'

theorem open_loop0_ok (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out →
        ∀ ls' bs' c', out = (.Ok (ls', bs'), c') →
          OpenRun n c locals bodies (iter.iter.slice.val.drop iter.iter.i) iter.count c' ls' bs' := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h ls' bs' c' hout
  subst hout
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  rcases enumerate_next_cases' hnext with ⟨hge, rfl⟩ | ⟨hlt, rfl, hsl, hi, hc⟩
  · obtain ⟨h1a, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
    cases h1a
    rw [List.drop_eq_nil_of_le hge]
    exact .nil
  · obtain ⟨sm, hs, h2⟩ := bind_eq_ok h1
    cases sm with
    | inl p =>
      obtain ⟨e1, c1⟩ := p
      cases (Prod.mk.inj (Result.ok_injective h2)).1
    | inr p =>
      obtain ⟨c1, ls1, body⟩ := p
      have hsteps := open_loop0_loop0_ok n _ _ _ _ _ _ hs (Nat.zero_le _) _ _ _ rfl
      obtain ⟨⟨r, t1⟩, hsub, h3⟩ := bind_eq_ok h2
      obtain ⟨bs1, hpush, h4⟩ := bind_eq_ok h3
      have hrun := ih _ _ _ _ _ h4 _ _ _ rfl
      rw [List.drop_eq_getElem_cons hlt]
      rw [hsl, hi] at hrun
      exact .cons (by simpa using hsteps) hsub hpush hc hrun

/-- `open` (`parse/query.rs:54-84`) peels each operand in turn, opening locals on the first. -/
theorem open_ok {ck ck' : check.Checker} {es : Slice U32} {n : Usize} {ls bs : alloc.vec.Vec U32}
    (h : parse.query.open ck es n = Result.ok (.Ok (ls, bs), ck')) :
    OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) es.val 0#usize ck' ls bs := by
  unfold parse.query.open at h
  obtain ⟨it, hit, h1⟩ := bind_eq_ok h
  obtain ⟨en, hen, h2⟩ := bind_eq_ok h1
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hen
  cases Result.ok_injective hen
  simpa using open_loop0_ok n _ _ _ _ _ h2 _ _ _ rfl

#print axioms open_ok

theorem rtd_lam_of_cell {nodes : Nat → Option expr_ast.Node} {e t b : U32} {te : RawTerm}
    (hc : nodes e.val = some (.Lam t b)) (h : RawTermDenotes nodes e te) :
    ∃ rt rb, te = .lam rt rb ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes b rb := by
  cases h <;> simp_all

theorem rtd_let_of_cell {nodes : Nat → Option expr_ast.Node} {e t v b : U32} {te : RawTerm}
    (hc : nodes e.val = some (.Let t v b)) (h : RawTermDenotes nodes e te) :
    ∃ rt rv rb, te = .letE rt rv rb ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes v rv ∧
      RawTermDenotes nodes b rb := by
  cases h <;> simp_all

open Layered.Nbe Layered.Nbe.Physical in
/-- `open`'s binder steps keep the checker invariants, leave the gadgets alone and give the body and the
opened locals raw readings in the final term store. -/
theorem openSteps_post (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {q : Usize}
    {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (hs : OpenSteps q c ls e k c' ls' body) :
    ∀ {te : RawTerm} {fs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      RawTermDenotes (arenaCell c.en.t.scope.nodes) e te →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) ls.val fs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) →
      QuotePost rows G Δ c.en c'.en G ∧ c'.en.«meta».val = [] ∧ c'.gadgets = c.gadgets ∧
        (ls'.val ≠ [] → c'.en.locals.val ≠ []) ∧
        ∃ tb fs', RawTermDenotes (arenaCell c'.en.t.scope.nodes) body tb ∧
          List.Forall₂ (RawTermDenotes (arenaCell c'.en.t.scope.nodes)) ls'.val fs' := by
  induction hs with
  | done =>
    intro te fs hinv ho hmeta he hfs hne
    exact ⟨QuotePost.refl hinv ho, hmeta, rfl, hne, te, fs, he, hfs⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body _ hidx hty hloc hpush _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, rfl, hrt, hrb⟩ := rtd_lam_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨x', -, hl1, hxc, hg1, hp2, hm2⟩ := checker_local_post hF (ck := { c with en := { c.en with t := t1 } }) hp1.inv hp1.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := hp1.xN.trans hp2.xN
    obtain ⟨hp3, hm3, hg3, hne3, tb, fs', htb, hfs'⟩ := ih hp2.inv hp2.outer hm2
      (RawTermDenotes.mono hx2 hrb)
      (fs := fs ++ [.free x']) (by
        rw [hls1]
        exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil))
      (fun _ => by rw [hl1]; simp)
    exact ⟨(hp1.trans hp2).trans hp3, hm3, hg3.trans hg1, hne3, tb, fs', htb, hfs'⟩
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body _ hidx hty hv1 hloc hpush _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, _, rfl, hrt, hrv, hrb⟩ := rtd_let_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨hp1v, hr1v⟩ := subst_many_post hF (rows := rows) (en := { c.en with t := t1 }) (values := alloc.vec.Vec.deref ls)
      hp1.inv hp1.outer hmeta (by simpa [alloc.vec.Vec.deref] using hne) (RawTermDenotes.mono hp1.xN hrv)
      (by simpa [alloc.vec.Vec.deref] using hfs.imp (fun _ _ h => RawTermDenotes.mono hp1.xN h)) hv1
    obtain ⟨x', -, hl1, hxc, hg1, hp2, hm2⟩ := checker_local_post hF (ck := { c with en := { c.en with t := t2 } }) hp1v.inv hp1v.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := (hp1.xN.trans hp1v.xN).trans hp2.xN
    obtain ⟨hp3, hm3, hg3, hne3, tb, fs', htb, hfs'⟩ := ih hp2.inv hp2.outer hm2
      (RawTermDenotes.mono hx2 hrb)
      (fs := fs ++ [.free x']) (by
        rw [hls1]
        exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil))
      (fun _ => by rw [hl1]; simp)
    exact ⟨((hp1.trans hp1v).trans hp2).trans hp3, hm3, hg3.trans hg1, hne3, tb, fs', htb, hfs'⟩
  | @lamLater c ls e ty b k c' ls' body _ hidx _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, rfl, hrt, hrb⟩ := rtd_lam_of_cell hcell he
    exact ih hinv ho hmeta hrb hfs hne
  | @letLater c ls e ty v b k c' ls' body _ hidx _ ih =>
    intro te fs hinv ho hmeta he hfs hne
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨_, _, _, rfl, hrt, hrv, hrb⟩ := rtd_let_of_cell hcell he
    exact ih hinv ho hmeta hrb hfs hne

#print axioms openSteps_post

open Layered.Nbe Layered.Nbe.Physical in
/-- `open` over the operands keeps the checker invariants and gives every collected body and every
opened local a raw reading in the final term store. -/
theorem openRun_post (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {n q : Usize} {c c' : check.Checker} {ls bs ls' bs' : alloc.vec.Vec U32} {es : List U32}
    (hr : OpenRun n c ls bs es q c' ls' bs') :
    ∀ {tes fs gs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) es tes →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) ls.val fs →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) bs.val gs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) →
      QuotePost rows G Δ c.en c'.en G ∧ c'.en.«meta».val = [] ∧ c'.gadgets = c.gadgets ∧
        ∃ fs' gs', List.Forall₂ (RawTermDenotes (arenaCell c'.en.t.scope.nodes)) ls'.val fs' ∧
          List.Forall₂ (RawTermDenotes (arenaCell c'.en.t.scope.nodes)) bs'.val gs' := by
  induction hr with
  | nil =>
    intro tes fs gs hinv ho hmeta _ hfs hgs _
    exact ⟨QuotePost.refl hinv ho, hmeta, rfl, fs, gs, hfs, hgs⟩
  | @cons c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs' hs hsub hpush _ _ ih =>
    intro tes fs gs hinv ho hmeta hes hfs hgs hne
    cases hes with
    | cons he hes =>
      obtain ⟨hp1, hm1, hg1, hne1, tb, fs1, htb, hfs1⟩ := openSteps_post hF hs hinv ho hmeta he hfs hne
      obtain ⟨hp2, hr2⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls1) hp1.inv
        hp1.outer hm1 (by simpa [alloc.vec.Vec.deref] using hne1) htb
        (by simpa [alloc.vec.Vec.deref] using hfs1) hsub
      have hx := hp1.xN.trans hp2.xN
      have hbs1 := vec_push_val hpush
      obtain ⟨hp3, hm3, hg3, fs', gs', hfs', hgs'⟩ := ih (tes := _) (fs := fs1) (gs := gs ++ [_]) hp2.inv
        hp2.outer hm1 (hes.imp (fun _ _ h => RawTermDenotes.mono hx h))
        (hfs1.imp (fun _ _ h => RawTermDenotes.mono hp2.xN h))
        (by
          rw [hbs1]
          exact List.rel_append (hgs.imp (fun _ _ h => RawTermDenotes.mono hx h)) (.cons hr2 .nil))
        hne1
      exact ⟨(hp1.trans hp2).trans hp3, hm3, hg3.trans hg1, fs', gs', hfs', hgs'⟩

#print axioms openRun_post

/-- One binder opened by `open`'s first operand: the local's recorded type, and value for a let, is
the binder's type, and value, with the arguments `args` substituted for its bound variables. -/
def OpenedBinder (nodes : Nat → Option expr_ast.Node) (args : List RawTerm) :
    (U32 ⊕ (U32 × U32)) → (U32 × Option U32) → Prop
  | .inl t, z => z.2 = none ∧ ∃ rt, RawTermDenotes nodes t rt ∧ RawTermDenotes nodes z.1 (rt.substBlock args 0)
  | .inr (t, v), z => ∃ rt rv v1, z.2 = some v1 ∧ RawTermDenotes nodes t rt ∧
      RawTermDenotes nodes z.1 (rt.substBlock args 0) ∧ RawTermDenotes nodes v rv ∧
      RawTermDenotes nodes v1 (rv.substBlock args 0)

/-- The binders opened by `open`'s first operand, outermost first: each opens the local slot `p` with
free identity `p`, substituting the free variables opened so far. -/
def OpenedBinders (nodes : Nat → Option expr_ast.Node) :
    List RawTerm → Nat → List (U32 ⊕ (U32 × U32)) → List U32 → List (U32 × Option U32) → Prop
  | _, _, [], [], [] => True
  | args, p, b :: bs, i :: ids, z :: zs =>
    i.val = p ∧ OpenedBinder nodes args b z ∧ OpenedBinders nodes (args ++ [.free i]) (p + 1) bs ids zs
  | _, _, _, _, _ => False

theorem OpenedBinders.mono {a a' : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends a a') :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)},
      OpenedBinders (arenaCell a) args p bs ids zs → OpenedBinders (arenaCell a') args p bs ids zs
  | _, _, [], [], [], _ => trivial
  | _, _, .inl _ :: _, _ :: _, _ :: _, ⟨hi, ⟨hz, rt, h1, h2⟩, hr⟩ =>
    ⟨hi, ⟨hz, rt, h1.mono hx, h2.mono hx⟩, OpenedBinders.mono hx hr⟩
  | _, _, .inr _ :: _, _ :: _, _ :: _, ⟨hi, ⟨rt, rv, v1, hz, h1, h2, h3, h4⟩, hr⟩ =>
    ⟨hi, ⟨rt, rv, v1, hz, h1.mono hx, h2.mono hx, h3.mono hx, h4.mono hx⟩, OpenedBinders.mono hx hr⟩

theorem peelWrittenBinders_mono {a a' : verified_arena.Arena expr_ast.Node} (hx : ArenaExtends a a') :
    ∀ (k : Nat) (e : U32) {r}, peelWrittenBinders (arenaCell a) k e = some r →
      peelWrittenBinders (arenaCell a') k e = some r
  | 0, _, _, h => h
  | k + 1, e, r, h => by
    unfold peelWrittenBinders at h ⊢
    cases hc : arenaCell a e.val with
    | none => rw [hc] at h; cases h
    | some nd =>
      rw [hc] at h
      rw [hx _ _ hc]
      cases nd <;> try cases h
      all_goals
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [peelWrittenBinders_mono hx k _ hq]

theorem peelWrittenBinders_lam {nodes : Nat → Option expr_ast.Node} {e t b body : U32} {k : Nat}
    {bs : List (U32 ⊕ (U32 × U32))} (hc : nodes e.val = some (.Lam t b))
    (h : peelWrittenBinders nodes k b = some (bs, body)) :
    peelWrittenBinders nodes (k + 1) e = some (.inl t :: bs, body) := by
  simp [peelWrittenBinders, hc, h]

theorem peelWrittenBinders_let {nodes : Nat → Option expr_ast.Node} {e t v b body : U32} {k : Nat}
    {bs : List (U32 ⊕ (U32 × U32))} (hc : nodes e.val = some (.Let t v b))
    (h : peelWrittenBinders nodes k b = some (bs, body)) :
    peelWrittenBinders nodes (k + 1) e = some (.inr (t, v) :: bs, body) := by
  simp [peelWrittenBinders, hc, h]

/-- On a later operand `open` only steps under the binders. -/
theorem openSteps_later {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32}
    {k : Nat} (hs : OpenSteps q c ls e k c' ls' body) (hq : q ≠ 0#usize)
    (hwf : InMemoryArenaWF c.en.t.scope.nodes) :
    c' = c ∧ ls' = ls ∧ ∃ bs, peelWrittenBinders (arenaCell c.en.t.scope.nodes) k e = some (bs, body) := by
  induction hs with
  | done => exact ⟨rfl, rfl, [], rfl⟩
  | lamFirst h0 => exact absurd h0 hq
  | letFirst h0 => exact absurd h0 hq
  | lamLater _ hidx _ ih =>
    obtain ⟨rfl, rfl, bs, hp⟩ := ih hwf
    have hcell := arena_index_cell hwf hidx
    rw [cast_usize_val] at hcell
    exact ⟨rfl, rfl, _, peelWrittenBinders_lam hcell hp⟩
  | letLater _ hidx _ ih =>
    obtain ⟨rfl, rfl, bs, hp⟩ := ih hwf
    have hcell := arena_index_cell hwf hidx
    rw [cast_usize_val] at hcell
    exact ⟨rfl, rfl, _, peelWrittenBinders_let hcell hp⟩

#print axioms openSteps_later

open Layered.Nbe Layered.Nbe.Physical in
/-- On the first operand `open` peels the written binders and opens one local per binder, in order,
over the binder's type, and value, with the locals opened so far substituted. -/
theorem openSteps_first (hF : NativeAuthorizedFrame) {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (hs : OpenSteps q c ls e k c' ls' body) :
    ∀ {te : RawTerm} {fs : List RawTerm},
      Inv (engineWorld c.en) G Δ c.en → OuterOK rows c.en → c.en.«meta».val = [] →
      RawTermDenotes (arenaCell c.en.t.scope.nodes) e te →
      List.Forall₂ (RawTermDenotes (arenaCell c.en.t.scope.nodes)) ls.val fs →
      (ls.val ≠ [] → c.en.locals.val ≠ []) → q = 0#usize →
      ∃ bs xs ids zs, peelWrittenBinders (arenaCell c'.en.t.scope.nodes) k e = some (bs, body) ∧
        ls'.val = ls.val ++ xs ∧ c'.en.locals.val = c.en.locals.val ++ zs ∧
        List.Forall₂ (fun (x i : U32) => arenaCell c'.en.t.scope.nodes x.val = some (.Free i)) xs ids ∧
        OpenedBinders (arenaCell c'.en.t.scope.nodes) fs c.en.locals.val.length bs ids zs := by
  induction hs with
  | done =>
    intro te fs _ _ _ _ _ _ _
    exact ⟨[], [], [], [], rfl, by simp, by simp, .nil, trivial⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body h0 hidx hty hloc hpush htail ih =>
    intro te fs hinv ho hmeta he hfs hne _
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨rt, rb, rfl, hrt, hrb⟩ := rtd_lam_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨x', hxv, hl1, hxc, -, hp2, hm2⟩ :=
      checker_local_post hF (ck := { c with en := { c.en with t := t1 } }) hp1.inv hp1.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := hp1.xN.trans hp2.xN
    have hfs1 : List.Forall₂ (RawTermDenotes (arenaCell c1.en.t.scope.nodes)) ls1.val (fs ++ [.free x']) := by
      rw [hls1]
      exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil)
    have hne1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hl1]; simp
    obtain ⟨hp3, -, -, -, -⟩ := openSteps_post hF htail hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1
    obtain ⟨bs, xs, ids, zs, hpeel, hls', hlocs, hxs, hob⟩ :=
      ih hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1 h0
    have hx3 := hp3.xN
    refine ⟨.inl ty :: bs, x :: xs, x' :: ids, (ty1, none) :: zs,
      peelWrittenBinders_lam (hx2.trans hx3 _ _ hcell) hpeel, ?_, ?_, .cons (hx3 _ _ hxc) hxs, ?_⟩
    · rw [hls', hls1]; simp
    · rw [hlocs, hl1]; simp
    · have hlen : c1.en.locals.val.length = c.en.locals.val.length + 1 := by rw [hl1]; simp
      rw [hlen] at hob
      exact ⟨hxv, ⟨rfl, rt, (hrt.mono (hx2.trans hx3)), hr1.mono (hp2.xN.trans hx3)⟩, hob⟩
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body h0 hidx hty hv1 hloc hpush htail ih =>
    intro te fs hinv ho hmeta he hfs hne _
    have hcell := arena_index_cell ho.store.terms.nodesWF hidx
    rw [cast_usize_val] at hcell
    obtain ⟨rt, rv, rb, rfl, hrt, hrv, hrb⟩ := rtd_let_of_cell hcell he
    obtain ⟨hp1, hr1⟩ := subst_many_post hF (rows := rows) (values := alloc.vec.Vec.deref ls) hinv ho hmeta
      (by simpa [alloc.vec.Vec.deref] using hne) hrt (by simpa [alloc.vec.Vec.deref] using hfs) hty
    obtain ⟨hp1v, hr1v⟩ := subst_many_post hF (rows := rows) (en := { c.en with t := t1 })
      (values := alloc.vec.Vec.deref ls) hp1.inv hp1.outer hmeta (by simpa [alloc.vec.Vec.deref] using hne)
      (RawTermDenotes.mono hp1.xN hrv)
      (by simpa [alloc.vec.Vec.deref] using hfs.imp (fun _ _ h => RawTermDenotes.mono hp1.xN h)) hv1
    obtain ⟨x', hxv, hl1, hxc, -, hp2, hm2⟩ :=
      checker_local_post hF (ck := { c with en := { c.en with t := t2 } }) hp1v.inv hp1v.outer hmeta hloc
    have hls1 := vec_push_val hpush
    have hx2 := (hp1.xN.trans hp1v.xN).trans hp2.xN
    have hfs1 : List.Forall₂ (RawTermDenotes (arenaCell c1.en.t.scope.nodes)) ls1.val (fs ++ [.free x']) := by
      rw [hls1]
      exact List.rel_append (hfs.imp (fun _ _ h => RawTermDenotes.mono hx2 h)) (.cons (.free hxc) .nil)
    have hne1 : ls1.val ≠ [] → c1.en.locals.val ≠ [] := fun _ => by rw [hl1]; simp
    obtain ⟨hp3, -, -, -, -⟩ := openSteps_post hF htail hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1
    obtain ⟨bs, xs, ids, zs, hpeel, hls', hlocs, hxs, hob⟩ :=
      ih hp2.inv hp2.outer hm2 (hrb.mono hx2) hfs1 hne1 h0
    have hx3 := hp3.xN
    refine ⟨.inr (ty, v) :: bs, x :: xs, x' :: ids, (ty1, some v1) :: zs,
      peelWrittenBinders_let (hx2.trans hx3 _ _ hcell) hpeel, ?_, ?_, .cons (hx3 _ _ hxc) hxs, ?_⟩
    · rw [hls', hls1]; simp
    · rw [hlocs, hl1]; simp
    · have hlen : c1.en.locals.val.length = c.en.locals.val.length + 1 := by rw [hl1]; simp
      rw [hlen] at hob
      exact ⟨hxv, ⟨rt, rv, v1, rfl, hrt.mono (hx2.trans hx3),
        hr1.mono ((hp1v.xN.trans hp2.xN).trans hx3), hrv.mono (hx2.trans hx3),
        hr1v.mono (hp2.xN.trans hx3)⟩, hob⟩
  | lamLater h0 => intro _ _ _ _ _ _ _ _ hq; exact absurd hq h0
  | letLater h0 => intro _ _ _ _ _ _ _ _ hq; exact absurd hq h0

#print axioms openSteps_first

theorem openRun_bodies {n q : Usize} {c c' : check.Checker} {ls bs ls' bs' : alloc.vec.Vec U32}
    {es : List U32} (hr : OpenRun n c ls bs es q c' ls' bs') :
    ∃ rs, bs'.val = bs.val ++ rs ∧ rs.length = es.length := by
  induction hr with
  | nil => exact ⟨[], by simp, rfl⟩
  | @cons c ls bs e es q q' c1 ls1 body r t1 bs1 c' ls' bs' _ _ hpush _ _ ih =>
    obtain ⟨rs, hrs, hl⟩ := ih
    rw [vec_push_val hpush] at hrs
    exact ⟨r :: rs, by simp [hrs], by simp [hl]⟩

/-- `Input::is_def_eq_under` answering `true` (`parse/query.rs:41-50`): after a successful flush, a fresh
checker opens the operands' first `n` binders and `Checker::defeq` answers `true` on the opened bodies. -/
theorem is_def_eq_under_frame {inp inp' : parse.Input} {params : alloc.vec.Vec U32} {a b : U32}
    {n : Usize} (h : parse.query.Input.is_def_eq_under inp params a b n = Result.ok (.Ok true, inp')) :
    ∃ inp1 s ck ck1 ls bs ra rb ck', parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new inp1.t inp1.env synthetic.Context.LIVE s params = Result.ok ck ∧
      OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (a :: b :: List.nil) 0#usize ck1 ls bs ∧
      bs.val = [ra, rb] ∧
      check.Checker.defeq ck1 ra rb = Result.ok (.Ok true, ck') ∧
      inp' = { inp1 with t := ck'.en.t } := by
  unfold parse.query.Input.is_def_eq_under at h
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
    unfold parse.query.Input.is_def_eq_under.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolErrorDiagnostic.call_mut
      at hcall
    obtain ⟨sl, hsl, hc1⟩ := bind_eq_ok hcall
    obtain ⟨rc, hop, hc2⟩ := bind_eq_ok hc1
    obtain ⟨r2, c2⟩ := rc
    cases r2 with
    | Err e =>
      simp only at hc2
      cases Result.ok_injective hc2
      obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h6)).1
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hop
      have hslv : sl.val = a :: b :: List.nil := by
        rw [← Result.ok_injective hsl]
        rfl
      rw [hslv] at hrun
      obtain ⟨rs, hrs, hlen⟩ := openRun_bodies hrun
      simp only [alloc.vec.Vec.new] at hrs
      obtain ⟨i3, hi3, hc3⟩ := bind_eq_ok hc2
      obtain ⟨i4, hi4, hc4⟩ := bind_eq_ok hc3
      have h3 := vec_index_usize_val hi3
      have h4 := vec_index_usize_val hi4
      match rs, hlen with
      | [ra, rb], _ =>
        rw [hrs] at h3 h4
        obtain rfl : ra = i3 := by simpa using h3
        obtain rfl : rb = i4 := by simpa using h4
        obtain ⟨⟨r3, c3⟩, hdef, hc5⟩ := bind_eq_ok hc4
        have hc := Result.ok_injective hc5
        simp only [Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨⟨t1, st⟩, hip, h6⟩ := bind_eq_ok h
        obtain ⟨hr1, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
        unfold check.Checker.into_parts nbe.Engine.into_parts at hip
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hip)
        rw [hr1] at hdef
        exact ⟨self1, s, _, c2, ls, bs, ra, rb, _, hfl, hs, hck, hrun, hrs, hdef, rfl⟩

#print axioms is_def_eq_under_frame

/-! ### Reading opened bodies -/

section
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Sound

theorem revLen (xs : List U32) : xs.reverse.length = xs.length := by simp

theorem extendFreeStack_getElem {k : Nat} (φ₀ : U32 → Option (Var k)) :
    ∀ (clos : List U32), clos.Nodup → ∀ (j : Nat) (hj : j < clos.length),
      extendFreeStack φ₀ clos (clos[j]'hj) = some ⟨k + clos.length - 1 - j, by omega⟩
  | [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | x :: xs, hnd, j, hj => by
    cases j with
    | zero => simp [extendFreeStack, extendFree]
    | succ j =>
      have hne : xs[j]'(by simp at hj; omega) ≠ x := by
        intro he
        exact (List.nodup_cons.mp hnd).1 (he ▸ List.getElem_mem _)
      have ih := extendFreeStack_getElem φ₀ xs (List.nodup_cons.mp hnd).2 j (by simp at hj; omega)
      simp only [List.getElem_cons_succ, extendFreeStack, extendFree, hne, ↓reduceIte, liftFree, ih,
        Option.map_some]
      congr 1
      ext
      simp only [Fin.val_castSucc, List.length_cons]
      omega

theorem extendFreeStack_not_mem {k : Nat} (φ₀ : U32 → Option (Var k)) :
    ∀ (clos : List U32) (fv : U32), fv ∉ clos →
      extendFreeStack φ₀ clos fv = (φ₀ fv).map (fun v => ⟨v.val, by omega⟩)
  | [], fv, _ => by cases h : φ₀ fv <;> simp [extendFreeStack, h]
  | x :: xs, fv, hfv => by
    have hne : fv ≠ x := fun he => hfv (he ▸ List.mem_cons_self)
    have ih := extendFreeStack_not_mem φ₀ xs fv (fun hm => hfv (List.mem_cons_of_mem _ hm))
    simp only [extendFreeStack, extendFree, hne, ↓reduceIte, liftFree, ih, Option.map_map]
    cases φ₀ fv <;> rfl

/-- **Opening invariance (`RawTerm.substBlock` of fresh free variables):** replacing the bound
variables `d, …, d + xs.length - 1` of a term by the fresh free variables `xs` gives the same
`Metalean.Expr`, reading the frees through `extendFreeStack φ₀ xs.reverse`. -/
theorem exprDenotes_openFree_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (xs : List U32) (hfresh : ∀ x ∈ xs, φ₀ x = none)
    (hnd : xs.Nodup) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + xs.length + d),
      (∀ fv, φ fv = (liftFreeN d (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩)) →
      ∀ {rb : RawTerm} {e2 : U32},
      RawTermDenotes nodes e rb →
      rb.maxBound ≤ d + xs.length →
      RawTermDenotes nodes e2 (rb.substBlock (xs.map .free) d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map (fun v => ⟨v.val, by have := revLen xs; omega⟩)) e2 e' ∧
      ExprProjTeleOK E B nodes e2 e' := by
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d hn _ rb e2 hrb hmb he2
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound] at hmb
      by_cases hltD : idx.val < d
      · simp only [RawTerm.substBlock, hltD, ↓reduceIte] at he2
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv he2
        have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
        subst hidx
        exact ⟨.bound hlt hc2, .bound hc2⟩
      · have hrel : idx.val - d < (xs.map RawTerm.free).length := by simp; omega
        simp only [RawTerm.substBlock, hltD, ↓reduceIte, hrel, ↓reduceDIte, List.getElem_map,
          RawTerm.shift] at he2
        cases he2 with | free hc2 =>
        have hj : idx.val - d < xs.reverse.length := by simp; omega
        have hget : xs.reverse[idx.val - d]'hj = xs[xs.length - 1 - (idx.val - d)]'(by omega) := by
          rw [List.getElem_reverse]
        have hmem := extendFreeStack_getElem φ₀ xs.reverse (List.nodup_reverse.mpr hnd) (idx.val - d) hj
        rw [hget] at hmem
        have hmap : (liftFreeN d (extendFreeStack φ₀ xs.reverse) (xs[xs.length - 1 - (idx.val - d)]'(by omega))).map
            (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n)) = some ⟨n - 1 - idx.val, by omega⟩ := by
          rw [liftFreeN_apply, hmem]
          simp only [Option.map_some, List.length_reverse]
          congr 1
          ext
          simp only
          omega
        simp only [List.length_map] at hc2
        exact ⟨.free hc2 hmap, .free hc2⟩
    | _ => simp_all
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb e2 hrb _ he2
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | free hc2 =>
      have hnm : fv ∉ xs := by
        intro hm
        rw [hφ fv, liftFreeN_apply, liftFreeN_apply, hfresh fv hm] at hfv
        simp at hfv
      have hfv' : (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map (fun v => ⟨v.val, by have := revLen xs; omega⟩) = some v := by
        rw [← hfv, hφ fv, liftFreeN_apply, liftFreeN_apply, liftFreeN_apply,
          extendFreeStack_not_mem φ₀ xs.reverse fv (by simpa using hnm)]
        simp only [Option.map_map]
        rfl
      exact ⟨.free hc2 hfv', .free hc2⟩
    | _ => simp_all
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv he2
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hmb.1 hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra hmb.2 ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFreeN xs.length φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (extendFreeStack φ₀ xs.reverse) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFreeN xs.length φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (extendFreeStack φ₀ xs.reverse) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hmb.2.1 hv2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFreeN xs.length φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (extendFreeStack φ₀ xs.reverse) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv he2
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.maxBound] at hmb
      simp only [RawTerm.substBlock] at he2
      cases he2 with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hmb hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

#print axioms exprDenotes_openFree_aux

/-- A term read under a telescope of `n` binders has no loose bound variable at or above `n`. -/
theorem exprDenotes_maxBound {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {e' : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e e') :
    ∀ {rb : RawTerm}, RawTermDenotes nodes e rb → rb.maxBound ≤ n := by
  induction h with
  | @bound n m Ξ φ e idx hlt hc =>
    intro rb hrb
    cases hrb with
    | bound hc' => rw [hc] at hc'; cases hc'; simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | free hc =>
    intro rb hrb
    cases hrb with
    | free _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | sort hc =>
    intro rb hrb
    cases hrb with
    | sort _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | const hc =>
    intro rb hrb
    cases hrb with
    | const _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro rb hrb
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      have h1 := ihf hrf
      have h2 := iha hra
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro rb hrb
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro rb hrb
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro rb hrb
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      have h1 := iht hrt
      have h2 := ihv hrv
      have h3 := ihb hrb'
      simp only [RawTerm.maxBound]; omega
    | _ => simp_all
  | natLit hc =>
    intro rb hrb
    cases hrb with
    | natLit _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | strLit hc =>
    intro rb hrb
    cases hrb with
    | strLit _ => simp [RawTerm.maxBound]
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro rb hrb
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      simpa only [RawTerm.maxBound] using ihs hrs
    | _ => simp_all

/-- Substituting free variables for the block of bound variables at `d` leaves no loose bound
variable at or above `d`. -/
theorem maxBound_substBlock_free (xs : List U32) :
    ∀ (rb : RawTerm) (d : Nat), rb.maxBound ≤ d + xs.length →
      (rb.substBlock (xs.map .free) d).maxBound ≤ d
  | .bound i, d, h => by
    simp only [RawTerm.maxBound] at h
    by_cases hi : i < d
    · simp [RawTerm.substBlock, hi, RawTerm.maxBound]
    · have hr : i - d < (xs.map RawTerm.free).length := by simp; omega
      simp only [RawTerm.substBlock, hi, ↓reduceIte, hr, ↓reduceDIte, List.getElem_map, RawTerm.shift,
        RawTerm.maxBound]
      omega
  | .free _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .sort _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .const _ _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .natLit _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .strLit _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .app f a, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs f d (by omega)
    have h2 := maxBound_substBlock_free xs a d (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .lam t b, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs t d (by omega)
    have h2 := maxBound_substBlock_free xs b (d + 1) (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .pi t b, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs t d (by omega)
    have h2 := maxBound_substBlock_free xs b (d + 1) (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .letE t v b, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs t d (by omega)
    have h2 := maxBound_substBlock_free xs v d (by omega)
    have h3 := maxBound_substBlock_free xs b (d + 1) (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .proj _ _ s, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs s d h
    simpa only [RawTerm.substBlock, RawTerm.maxBound] using h1

end

end Layered.Check
