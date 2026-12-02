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


end Layered.Check
