import Proof.Core.Specs

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Proof.CoreExample

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem lamArgsPost_ok (i : Usize) (env : nbe.EnvId) (body : U32) (s : nbe.Engine) :
    LamArgsPost i (core.result.Result.Ok (env, body, i), s) := by
  refine ⟨stateBound s, ?_⟩
  intro env' body' remaining h
  cases h
  exact Nat.le_refl _

theorem lamArgsPost_err (i : Usize) (e : error_ast.Error) (s : nbe.Engine) :
    LamArgsPost i (core.result.Result.Err e, s) := by
  refine ⟨stateBound s, ?_⟩
  intro env body remaining h
  cases h

/-- One argument-peeling body preserves the state bound and decreases the remaining count, assuming the simultaneous contracts for recursive calls. -/
theorem lamArgsLoop_body (fs : Core.Functions) (ih : CoreSpec fs) :
    LamArgsLoopSpec (Core.body fs) := by
  intro args self env i lenv body out h
  dsimp only [Core.eval_lam_args_loop, Core.body] at h
  split at h
  · obtain ⟨v, _, h⟩ := bind_eq_ok h
    obtain ⟨n, _, h⟩ := bind_eq_ok h
    cases n <;> simp only at h
    case Lam a b hn =>
      obtain ⟨i1, hsub, h⟩ := bind_eq_ok h
      obtain ⟨i2, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨r, self1⟩, _, h⟩ := bind_eq_ok h
      cases r with
      | Ok val =>
        obtain ⟨⟨lenv1, self2⟩, _, h⟩ := bind_eq_ok h
        have post := ih.1 args self2 env i1 lenv1 b out h
        refine ⟨post.1, ?_⟩
        intro env' body' remaining hr
        have hle := post.2 env' body' remaining hr
        have hs := UScalar.sub_equiv i (1#usize)
        rw [hsub] at hs
        simp only [Result.match.ok] at hs
        scalar_tac
      | Err e =>
        have heq := Result.ok_injective h
        subst out
        exact lamArgsPost_err i e self1
    all_goals
      have heq := Result.ok_injective h
      subst out
      exact lamArgsPost_ok i lenv body self
  · have heq := Result.ok_injective h
    subst out
    exact lamArgsPost_ok i lenv body self

end Proof.CoreExample
