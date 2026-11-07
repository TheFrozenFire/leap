import Proof.Terms.SubstMemo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A substitution result preserves storage and the persistent substitution memo. -/
structure SubstResult (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (x : ConLeche.Expr)
    (out : Option U32 × scope_backend.Storage) : Prop extends ScopeResult t env locals s x out where
  memo : SubstMemoWF {t with scope := out.2} env locals out.2.subst_cache

theorem SubstResult.keep {t env locals s i x}
    (hw : TermsWF {t with scope := s} env locals)
    (hm : SubstMemoWF {t with scope := s} env locals s.subst_cache)
    (hr : ExprReads {t with scope := s} env locals i x) :
    SubstResult t env locals s x (some i, s) := ⟨.keep hw hr, hm⟩

theorem SubstResult.none {t env locals s s' x}
    (hw : TermsWF {t with scope := s'} env locals) (he : ArenaExtends s.nodes s'.nodes)
    (hm : SubstMemoWF {t with scope := s'} env locals s'.subst_cache) :
    SubstResult t env locals s x (none, s') := ⟨.none hw he, hm⟩

/-- A substitution traversal branch carries cache soundness along with the shape to intern. -/
inductive SubstChoice (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (x : ConLeche.Expr) :
    Sum (scope_backend.Storage × scope_store.Shape) (Option U32 × scope_backend.Storage) → Prop
  | rebuild {s' shape} : TermsWF {t with scope := s'} env locals →
      ArenaExtends s.nodes s'.nodes → ShapeReads {t with scope := s'} env locals shape x →
      SubstMemoWF {t with scope := s'} env locals s'.subst_cache →
      SubstChoice t env locals s x (.inl (s', shape))
  | done {out} : SubstResult t env locals s x out → SubstChoice t env locals s x (.inr out)

/-- Interning and saving a substitution branch preserve its expression and memo contracts. -/
theorem SubstChoice.finish {t env locals s x v e value depth choice out}
    (hx : ExprReads {t with scope := s} env locals e x)
    (hv : ExprReads {t with scope := s} env locals value v)
    (h : (match choice with
      | .inl (next, shape) => do
        let (r, final) ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern next shape
        match r with
        | some i => do
          let saved ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst final e value depth i
          ok (r, saved)
        | none => ok (none, final)
      | .inr p => ok p) = ok out)
    (hc : SubstChoice t env locals s (x.instantiate1Lift v depth.val) choice) :
    SubstResult t env locals s (x.instantiate1Lift v depth.val) out := by
  cases hc with
  | done hs => cases Result.ok_injective h; exact hs
  | @rebuild next shape hw he hr hm =>
    obtain ⟨⟨result, final⟩, hi, h⟩ := bind_eq_ok h
    obtain ⟨hw', he', hr'⟩ := scope_intern_spec hw hr hi
    have hm' := hm.mono (scope_extends (t := t) (env := env) he')
    rw [← (scope_intern_frame hi).subst] at hm'
    cases result with
    | none => cases Result.ok_injective h; exact .none hw' (he.trans he') hm'
    | some index =>
      obtain ⟨saved, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hg := scope_extends (t := t) (env := env) (he.trans he')
      obtain ⟨hw'', he'', hm'', hr''⟩ := save_subst_spec hw' hm' (hx.mono hg) (hv.mono hg) (hr' index rfl) hs
      exact ⟨⟨hw'', (he.trans he').trans he'', fun i h => by cases Option.some.inj h; exact hr''⟩, hm''⟩

end Kernel.Proof.Terms
