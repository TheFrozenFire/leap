import Proof.Terms.ScopeShape

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A scope operation preserves the store, retains old readings, and reads as its expression operation whenever it returns a handle. -/
structure ScopeResult (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (x : ConLeche.Expr)
    (out : Option U32 × scope_backend.Storage) : Prop where
  wf : TermsWF {t with scope := out.2} env locals
  extension : ArenaExtends s.nodes out.2.nodes
  reads : ∀ i, out.1 = some i → ExprReads {t with scope := out.2} env locals i x

/-- An unchanged successful scope result. -/
theorem ScopeResult.keep {t env locals s i x}
    (hw : TermsWF {t with scope := s} env locals)
    (hr : ExprReads {t with scope := s} env locals i x) :
    ScopeResult t env locals s x (some i, s) :=
  ⟨hw, .refl _, fun j hj => by cases Option.some.inj hj; exact hr⟩

/-- A representation-capacity failure retains the invariant and any previous extension. -/
theorem ScopeResult.none {t env locals s s' x}
    (hw : TermsWF {t with scope := s'} env locals) (he : ArenaExtends s.nodes s'.nodes) :
    ScopeResult t env locals s x (none, s') := ⟨hw, he, by simp⟩

/-- Scope-result preservation composes across successive recursive calls. -/
theorem ScopeResult.prefix {t env locals s s' x out}
    (h : ScopeResult t env locals s' x out) (he : ArenaExtends s.nodes s'.nodes) :
    ScopeResult t env locals s x out := ⟨h.wf, he.trans h.extension, h.reads⟩

/-- A traversal branch either supplies a shape to intern or returns directly. -/
inductive ScopeChoice (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (x : ConLeche.Expr) :
    Sum (scope_backend.Storage × scope_store.Shape) (Option U32 × scope_backend.Storage) → Prop
  | rebuild {s' shape} : TermsWF {t with scope := s'} env locals →
      ArenaExtends s.nodes s'.nodes → ShapeReads {t with scope := s'} env locals shape x →
      ScopeChoice t env locals s x (.inl (s', shape))
  | done {out} : ScopeResult t env locals s x out → ScopeChoice t env locals s x (.inr out)

/-- Interning completes a recursive traversal branch without changing its expression contract. -/
theorem ScopeChoice.finish {t env locals s x choice out}
    (h : (match choice with
      | .inl p =>
        let (s', shape) := p
        do
        let (r, s'') ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s' shape
        match r with
        | some val => ok (r, s'')
        | none => ok (none, s'')
      | .inr p => ok p) = ok out)
    (hc : ScopeChoice t env locals s x choice) :
    ScopeResult t env locals s x out := by
  cases hc with
  | done hs => cases Result.ok_injective h; exact hs
  | rebuild hw he hr =>
    obtain ⟨⟨result, next⟩, hi, h⟩ := bind_eq_ok h
    obtain ⟨hw', he', hr'⟩ := scope_intern_spec hw hr hi
    cases result <;> cases Result.ok_injective h
    all_goals exact ⟨hw', he.trans he', hr'⟩

/-- A zero shift is the identity, including on open expressions. -/
theorem liftLooseBVars_zero (x : ConLeche.Expr) (cutoff : Nat) :
    x.liftLooseBVars 0 cutoff = x := by
  induction x generalizing cutoff <;> simp_all [ConLeche.Expr.liftLooseBVars]

/-- Loose-variable bounds justify the shift traversal's metadata fast path. -/
theorem liftLooseBVars_closed {x : ConLeche.Expr} {cutoff : Nat}
    (h : x.bvarBound ≤ cutoff) (amount : Nat) : x.liftLooseBVars amount cutoff = x := by
  induction x generalizing cutoff <;>
    simp_all [ConLeche.Expr.bvarBound, ConLeche.Expr.liftLooseBVars]

/-- Rigid leaves contain no loose bound variable. Their annotated local types are opaque to scope operations. -/
theorem RigidExpr.lift {x : ConLeche.Expr} (h : RigidExpr x) (amount cutoff : Nat) :
    x.liftLooseBVars amount cutoff = x := by cases h <;> rfl

/-- Checked index shifting agrees with the mathematical index offset when it succeeds. -/
theorem shifted_index_spec {i cutoff amount result}
    (h : verified_scope.shifted_index i cutoff amount = ok (some result)) :
    result.val = if i.val < cutoff.val then i.val else i.val + amount.val := by
  unfold verified_scope.shifted_index at h
  split at h
  · cases Option.some.inj (Result.ok_injective h); simp_all only [UScalar.lt_equiv, ↓reduceIte]
  · have he : U32.checked_add i amount = some result := Result.ok_injective h
    have hs := U32.checked_add_bv_spec i amount
    rw [he] at hs
    have hge : ¬i.val < cutoff.val := by scalar_tac
    simpa only [ite_eq_right hge] using hs.2.1

end Kernel.Proof.Terms
