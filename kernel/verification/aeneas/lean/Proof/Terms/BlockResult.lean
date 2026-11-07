import Proof.Terms.BlockMemo

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- A substitution result preserves storage and the persistent substitution memo. -/
structure BlockResult (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (xs : List ConLeche.Expr) (x : ConLeche.Expr)
    (out : Option U32 × scope_backend.Storage) : Prop extends ScopeResult t env locals s x out where
  memo : BlockMemoWF {t with scope := out.2} env locals xs out.2.block_cache
  values : out.2.values = s.values

theorem BlockResult.keep {t env locals s xs i x}
    (hw : TermsWF {t with scope := s} env locals)
    (hm : BlockMemoWF {t with scope := s} env locals xs s.block_cache)
    (hr : ExprReads {t with scope := s} env locals i x) :
    BlockResult t env locals s xs x (some i, s) := ⟨.keep hw hr, hm, rfl⟩

theorem BlockResult.none {t env locals s s' xs x}
    (hw : TermsWF {t with scope := s'} env locals) (he : ArenaExtends s.nodes s'.nodes)
    (hm : BlockMemoWF {t with scope := s'} env locals xs s'.block_cache) (hf : s'.values = s.values) :
    BlockResult t env locals s xs x (none, s') := ⟨.none hw he, hm, hf⟩

/-- Argument readings extend across a simultaneous-substitution traversal. -/
theorem BlockResult.arguments {t env locals s xs x out}
    (h : BlockResult t env locals s xs x out)
    (ha : List.Forall₂ (ExprReads {t with scope := s} env locals) s.values.val xs) :
    List.Forall₂ (ExprReads {t with scope := out.2} env locals) out.2.values.val xs := by
  rw [h.values]
  exact ha.imp fun _ _ hr => hr.mono (scope_extends h.extension)

/-- A substitution traversal branch carries cache soundness along with the shape to intern. -/
inductive BlockChoice (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (s : scope_backend.Storage) (xs : List ConLeche.Expr) (x : ConLeche.Expr) :
    Sum (scope_backend.Storage × scope_store.Shape) (Option U32 × scope_backend.Storage) → Prop
  | rebuild {s' shape} : TermsWF {t with scope := s'} env locals →
      ArenaExtends s.nodes s'.nodes → ShapeReads {t with scope := s'} env locals shape x →
      BlockMemoWF {t with scope := s'} env locals xs s'.block_cache → s'.values = s.values →
      BlockChoice t env locals s xs x (.inl (s', shape))
  | done {out} : BlockResult t env locals s xs x out → BlockChoice t env locals s xs x (.inr out)

/-- Interning and saving a simultaneous-substitution branch retain its argument context. -/
theorem BlockChoice.finish {t env locals s xs x e depth choice out}
    (hx : ExprReads {t with scope := s} env locals e x)
    (h : (match choice with
      | .inl (next, shape) => do
        let (r, final) ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern next shape
        match r with
        | some i => do
          let saved ← scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block final e depth i
          ok (r, saved)
        | none => ok (none, final)
      | .inr p => ok p) = ok out)
    (hc : BlockChoice t env locals s xs (instantiateMany xs depth.val x) choice) :
    BlockResult t env locals s xs (instantiateMany xs depth.val x) out := by
  cases hc with
  | done hs => cases Result.ok_injective h; exact hs
  | @rebuild next shape hw he hr hm hf =>
    obtain ⟨⟨result, final⟩, hi, h⟩ := bind_eq_ok h
    obtain ⟨hw', he', hr'⟩ := scope_intern_spec hw hr hi
    have hm' := hm.mono (scope_extends (t := t) (env := env) he')
    have hframe := scope_intern_frame hi
    rw [← hframe.block] at hm'
    have hf' := hframe.values.trans hf
    cases result with
    | none => cases Result.ok_injective h; exact .none hw' (he.trans he') hm' hf'
    | some index =>
      obtain ⟨saved, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hg := scope_extends (t := t) (env := env) (he.trans he')
      obtain ⟨hw'', he'', hm'', hr'', hf''⟩ := save_block_spec hw' hm' (hx.mono hg) (hr' index rfl) hs
      exact ⟨⟨hw'', (he.trans he').trans he'', fun i h => by cases Option.some.inj h; exact hr''⟩,
        hm'', hf''.trans hf'⟩

end Kernel.Proof.Terms
