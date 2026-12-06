import Layered.Check.HoldsRefusal
import Layered.Check.QueryLoop

/-!
# The checker's operations on every verdict

A query pass that requests a native authorization continues with the terms and value store it ended with, whatever
its verdict was. `Checker::reduce`, `Checker::infer` and `Checker::defeq` run the engine's public operations, each
followed by `diagnostic::verdict`: an accepted result passes through, and a refusal is read back. On every verdict
each operation is a readback step of the engine (`ReadbackPostIn`), in either authorization mode.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Session

namespace Layered.Check

variable {rows : U32 → Option env.Decl} {A : Bool} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}

/-! ### The engine's public operations -/

theorem weak_head_frameIn {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.weak_head en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ w, r = .Ok w → ValAt G' Δ (EngineRd out) out.d w := by
  unfold nbe.Engine.weak_head at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨a, ra, ba, aa⟩ := hv
  obtain ⟨G1, pre, result⟩ := engine_whnf_sound _ inv ra ba aa run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun w okW => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success w okW
  obtain ⟨b, read, bound, use, _⟩ := result
  exact ⟨b, read, by rw [pre.sameD]; exact bound _ ba, use Δ aa⟩

theorem read_back_frameIn {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.read_back en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ x, r = .Ok x → x.val < arenaLen out.t.scope.nodes := by
  unfold nbe.Engine.read_back at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨G1, pre, hout, hf⟩ := quote_valIn inv outer hv run
  obtain ⟨G', post, success⟩ := read_verdictIn pre.inv pre.outer hf diag
  refine ⟨G', pre.trans post, fun x hx => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success x hx
  exact hout x rfl

theorem infer_term_frameIn {e : U32} {chk : Bool} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : nbe.Engine.infer_term en chk e = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_infer_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allows)⟩

/-! ### The checker's operations -/

theorem reduce_frameIn {ck ck' : check.Checker} {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.reduce ck e = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } := by
  unfold check.Checker.reduce at call
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G, .refl inv outer, rfl⟩
  · obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
    obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G1, p1, rfl⟩
    | Ok val =>
      obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
      obtain ⟨G2, p2, v2⟩ := weak_head_frameIn p1.inv p1.outer (v1 val rfl) h2
      cases r2 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G2, p1.trans p2, rfl⟩
      | Ok val1 =>
        obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
        obtain ⟨G3, p3, -⟩ := read_back_frameIn p2.inv p2.outer (v2 val1 rfl) h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G3, (p1.trans p2).trans p3, rfl⟩

theorem infer_frameIn {ck ck' : check.Checker} {e : U32} {chk : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.infer ck e chk = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } := by
  unfold check.Checker.infer at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := infer_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl⟩
  | Ok val =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, -⟩ := read_back_frameIn p1.inv p1.outer (v1 val rfl) h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G2, p1.trans p2, rfl⟩

theorem defeq_frameIn {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.defeq ck a b = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } := by
  unfold check.Checker.defeq at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl⟩
  | Ok x =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, v2⟩ := eval_term_frameIn p1.inv p1.outer h2
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G2, p1.trans p2, rfl⟩
    | Ok y =>
      obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
      obtain ⟨G3, p3⟩ := types_agree_frameIn p2.inv p2.outer (valAt_post p2 (v1 x rfl)) (v2 y rfl) h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G3, (p1.trans p2).trans p3, rfl⟩

end Layered.Check
