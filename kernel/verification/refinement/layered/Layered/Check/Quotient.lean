import Layered.Check.QuotientSteps
import Layered.Check.Checker

/-!
# Quotient Signatures (`quotient.rs`: `check_quotient_type`)

An accepted quotient declaration's type is, as a raw term, exactly the canonical signature of
`Quot`, `Quot.mk`, `Quot.lift` or `Quot.ind` over the declaration's universe levels.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `{α : Sort u} → α → α → Prop` below `α`: the relation type `α → α → Prop`. -/
def quotRelRaw : RawTerm := .pi (.bound 0) (.pi (.bound 1) (.sort 0#u32))

/-- `Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u`. -/
def quotTypeRaw (u : U32) : RawTerm := .pi (.sort u) (.pi quotRelRaw (.sort u))

/-- `Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → @Quot α r`. -/
def quotCtorRaw (quot u : U32) : RawTerm :=
  .pi (.sort u) (.pi quotRelRaw (.pi (.bound 1) (.app (.app (.const quot [u]) (.bound 2)) (.bound 1))))

/-- `Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
(∀ a b, r a b → f a = f b) → @Quot α r → β`. -/
def quotLiftRaw (quot eq u v : U32) : RawTerm :=
  .pi (.sort u) (.pi quotRelRaw (.pi (.sort v) (.pi (.pi (.bound 2) (.bound 1))
    (.pi (.pi (.bound 3) (.pi (.bound 4) (.pi (.app (.app (.bound 4) (.bound 1)) (.bound 0))
      (.app (.app (.app (.const eq [v]) (.bound 4)) (.app (.bound 3) (.bound 2)))
        (.app (.bound 3) (.bound 1))))))
      (.pi (.app (.app (.const quot [u]) (.bound 4)) (.bound 3)) (.bound 3))))))

/-- `Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : @Quot α r → Prop} →
(∀ a, β (@Quot.mk α r a)) → ∀ q, β q`. -/
def quotIndRaw (quot mk u : U32) : RawTerm :=
  .pi (.sort u) (.pi quotRelRaw (.pi (.pi (.app (.app (.const quot [u]) (.bound 1)) (.bound 0)) (.sort 0#u32))
    (.pi (.pi (.bound 2) (.app (.bound 1) (.app (.app (.app (.const mk [u]) (.bound 3)) (.bound 2)) (.bound 0))))
      (.pi (.app (.app (.const quot [u]) (.bound 3)) (.bound 2)) (.app (.bound 2) (.bound 0))))))

/-- The canonical signature of quotient constant `kind`. -/
def quotSigRaw (kind : Str) (quot mk eq u v : U32) : RawTerm :=
  if kind = toStr "type" then quotTypeRaw u
  else if kind = toStr "ctor" then quotCtorRaw quot u
  else if kind = toStr "lift" then quotLiftRaw quot eq u v
  else quotIndRaw quot mk u

@[simp] theorem to_slice_make_val {α : Type} {n : Usize} {l : List α} {h : l.length = n.val} :
    (Array.to_slice (Array.make n l h)).val = l := by
  simp [Array.val_to_slice, Array.make]

theorem str_eq_ok {a b : Str} {r : Bool} (h : Str.Insts.CoreCmpPartialEqStr.eq a b = Result.ok r) :
    r = decide (a = b) := by
  unfold Str.Insts.CoreCmpPartialEqStr.eq at h
  exact (Result.ok_injective h).symm

/-- Membership in a concrete list of recorded handles. -/
macro "qmem" : tactic => `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

/-- Closes binders over pairwise distinct concrete locals. -/
macro "qclose" : tactic => `(tactic|
  simp (disch := omega) only [bindRaw, binderRaw, List.foldr, List.foldl, RawTerm.close,
    u32_eq_false, eq_self, ↓reduceIte, Nat.reduceAdd, to_slice_make_val, quotTypeRaw, quotCtorRaw, quotLiftRaw, quotIndRaw, quotRelRaw])

/-- Two concrete handles' raw terms, for the selected `expected` signature. -/
private def SigOK (ck0 ck : check.Checker) (ty expected : U32) (T E : RawTerm) : Prop :=
  Grown ck0 ck ∧ ck.en.locals.val ≠ [] ∧ TermArenasExtend ck0.en.t.scope ck.en.t.scope ∧
    ScopeOnly ck0.en.t ck.en.t ∧ StoreOK ck.en.t.u.levels ck.en.t.scope ∧ RawTermDenotes (termCell ck.en.t.scope) ty T ∧
    RawTermDenotes (termCell ck.en.t.scope) expected E

/-- `check_quotient_type` (`quotient.rs:128-216`) on every verdict: the checker builds the expected
signature by scope writes and locals, then either refuses a type of another shape, returning that checker,
or the declared type is the canonical quotient signature and the result is the type's `infer_sort` on that
checker, accepting exactly when `infer_sort` does. -/
theorem check_quotient_type_frame {ck ck' : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {T : RawTerm} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hty : RawTermDenotes (termCell ck.en.t.scope) d.ty T)
    (h : quotient.check_quotient_type ck d kind quot mk eq u v = Result.ok (r, ck')) :
    ∃ ck6, Grown ck ck6 ∧ ck6.en.locals.val ≠ [] ∧ TermArenasExtend ck.en.t.scope ck6.en.t.scope ∧
      ScopeOnly ck.en.t ck6.en.t ∧ StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧
      RawTermDenotes (termCell ck6.en.t.scope) d.ty T ∧
      ((ck' = ck6 ∧ ∃ e, r = .Err e) ∨
        (T = quotSigRaw kind quot mk eq u v ∧ ∃ r', check.Checker.infer_sort ck6 d.ty true = Result.ok (r', ck') ∧
          (r = .Ok () → ∃ l, r' = .Ok l))) := by
  sorry

/-- `check_quotient_type` (`quotient.rs:128-216`): on acceptance, the declared type is the canonical
quotient signature, and acceptance is the type's `infer_sort` succeeding on the checker that built it. -/
theorem check_quotient_type_sig {ck ck' : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {T : RawTerm} (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hty : RawTermDenotes (termCell ck.en.t.scope) d.ty T)
    (h : quotient.check_quotient_type ck d kind quot mk eq u v = Result.ok (.Ok (), ck')) :
    T = quotSigRaw kind quot mk eq u v ∧
      ∃ ck6 l, Grown ck ck6 ∧ ck6.en.locals.val ≠ [] ∧ TermArenasExtend ck.en.t.scope ck6.en.t.scope ∧
        ScopeOnly ck.en.t ck6.en.t ∧ StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧
        RawTermDenotes (termCell ck6.en.t.scope) d.ty T ∧
        check.Checker.infer_sort ck6 d.ty true = Result.ok (.Ok l, ck') := by
  obtain ⟨ck6, hg6, hne6, hxk, hsk, hok6, hT6, hc⟩ := check_quotient_type_frame hok hty h
  rcases hc with ⟨-, e, he⟩ | ⟨hTE, r', hinf, hr⟩
  · cases he
  · obtain ⟨l, rfl⟩ := hr rfl
    exact ⟨hTE, ck6, l, hg6, hne6, hxk, hsk, hok6, hT6, hinf⟩

/-- `check_quotient_type` (`quotient.rs:128-216`) from a checker whose grown engines satisfy `Inv`
given their world (`checker_with_safety_grown_inv`): the declared type is the canonical
signature, and, in the world of the engine that checked it, the type infers to a sort in a frame
of the checker's scope with no locals. -/
theorem check_quotient_type_sound (W : World)
    {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {T : RawTerm} (hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hty : RawTermDenotes (termCell ck.en.t.scope) d.ty T)
    (hgrown : ∀ (t' : term.Terms) (lv : alloc.vec.Vec (U32 × Option U32))
        (lb : alloc.vec.Vec (U32 × U32)),
      WorldMatches W { ck.en with t := t', locals := lv, local_binders := lb } →
      Inv W G Δ { ck.en with t := t', locals := lv, local_binders := lb })
    (h : quotient.check_quotient_type ck d kind quot mk eq u v = Result.ok (.Ok (), ck')) :
    T = quotSigRaw kind quot mk eq u v ∧
      ∃ ck6, Grown ck ck6 ∧ ck6.en.locals.val ≠ [] ∧ (WorldMatches W ck6.en → ¬ HasFree W d.ty →
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = Δ.depth ∧
          Δ0.params = Δ.params ∧ Δ0.scope = Δ.scope ∧ Δ0.unsafe_ = Δ.unsafe_ ∧
          Δ0.partial_ = Δ.partial_ ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u'))) := by
  obtain ⟨hT, ck6, l, hg, hne, -, -, -, -, hinf⟩ := check_quotient_type_sig hok hty h
  refine ⟨hT, ck6, hg, hne, fun hw hnf => ?_⟩
  obtain ⟨t6, lv, lb, xs, rfl, _⟩ := hg
  obtain ⟨_, _, _, _, _, _, τ, u', Δ0, hD⟩ :=
    infer_sort_closed_sound W (hgrown t6 lv lb hw) hnf hinf
  exact ⟨τ, u', Δ0, hD⟩

#print axioms check_quotient_type_sound

end Layered.Check
