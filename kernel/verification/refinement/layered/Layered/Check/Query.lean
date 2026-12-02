import Layered.Check.Transaction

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

end Layered.Check
