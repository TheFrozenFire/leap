import Proof.Terms.AbstractMemo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A abstraction result preserves storage and the persistent abstraction memo. -/
structure AbstractResult (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (x : ConLeche.Expr)
    (out : Option U32 × scope_backend.Storage) : Prop extends ScopeResult t env locals s x out where
  memo : AbstractMemoWF {t with scope := out.2} env locals out.2.abstract_cache

theorem AbstractResult.keep {t env locals s i x}
    (hw : TermsWF {t with scope := s} env locals)
    (hm : AbstractMemoWF {t with scope := s} env locals s.abstract_cache)
    (hr : ExprReads {t with scope := s} env locals i x) :
    AbstractResult t env locals s x (some i, s) := ⟨.keep hw hr, hm⟩

theorem AbstractResult.none {t env locals s s' x}
    (hw : TermsWF {t with scope := s'} env locals) (he : ArenaExtends s.nodes s'.nodes)
    (hm : AbstractMemoWF {t with scope := s'} env locals s'.abstract_cache) :
    AbstractResult t env locals s x (none, s') := ⟨.none hw he, hm⟩

/-- A abstraction traversal branch carries cache soundness along with the shape to intern. -/
inductive AbstractChoice (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (x : ConLeche.Expr) :
    Sum (scope_backend.Storage × scope_store.Shape) (Option U32 × scope_backend.Storage) → Prop
  | rebuild {s' shape} : TermsWF {t with scope := s'} env locals →
      ArenaExtends s.nodes s'.nodes → ShapeReads {t with scope := s'} env locals shape x →
      AbstractMemoWF {t with scope := s'} env locals s'.abstract_cache →
      AbstractChoice t env locals s x (.inl (s', shape))
  | done {out} : AbstractResult t env locals s x out → AbstractChoice t env locals s x (.inr out)

/-- Interning and saving an abstraction branch preserve its expression and memo contracts. -/
theorem AbstractChoice.finish {t env locals s x ty e target depth choice out} {var : U32}
    (hx : ExprReads {t with scope := s} env locals e x)
    (hv : ExprReads {t with scope := s} env locals target (.fvar var.val ty))
    (h : (match choice with
      | .inl (next, shape) => do
        let (r, final) ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern next shape
        match r with
        | some i => do
          let saved ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract final e target depth i
          ok (r, saved)
        | none => ok (none, final)
      | .inr p => ok p) = ok out)
    (hc : AbstractChoice t env locals s (x.abstract1 var.val depth.val) choice) :
    AbstractResult t env locals s (x.abstract1 var.val depth.val) out := by
  cases hc with
  | done hs => cases Result.ok_injective h; exact hs
  | @rebuild next shape hw he hr hm =>
    obtain ⟨⟨result, final⟩, hi, h⟩ := bind_eq_ok h
    obtain ⟨hw', he', hr'⟩ := scope_intern_spec hw hr hi
    have hm' := hm.mono (scope_extends (t := t) (env := env) he')
    rw [← (scope_intern_frame hi).abstract] at hm'
    cases result with
    | none => cases Result.ok_injective h; exact .none hw' (he.trans he') hm'
    | some index =>
      obtain ⟨saved, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hg := scope_extends (t := t) (env := env) (he.trans he')
      obtain ⟨hw'', he'', hm'', hr''⟩ := save_abstract_spec hw' hm' (hx.mono hg) (hv.mono hg) (hr' index rfl) hs
      exact ⟨⟨hw'', (he.trans he').trans he'', fun i h => by cases Option.some.inj h; exact hr''⟩, hm''⟩

end Kernel.Proof.Terms
