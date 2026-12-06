import Layered.Session.Readback
import Layered.Check.CheckTyped

/-! Public checker verdicts and the engines returned by diagnostic readback. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Layered.Session

namespace Layered.Check

variable {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}

private theorem read_verdict {α : Type} {inner : core.result.Result α nbe.Failure}
    {result : core.result.Result α (error_ast.Error error.Diagnostic)}
    (spec : ReadbackSpecs rows) (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (overlay : en.«meta».val = []) (failure : ∀ f, inner = .Err f → FailureAt G Δ en f)
    (call : nbe.diagnostic.verdict en inner = Result.ok (result, out)) :
    ∃ G', QuotePost rows G Δ en out G' ∧
      (∀ a, result = .Ok a → inner = .Ok a ∧ out = en ∧ G' = G) := by
  cases inner with
  | Ok a =>
    obtain ⟨rfl, rfl⟩ := verdict_ok call
    exact ⟨G, .refl inv outer, fun _ eq => by cases eq; exact ⟨rfl, rfl, rfl⟩⟩
  | Err f =>
    obtain ⟨G', post⟩ := verdict_frame spec inv outer overlay (failure f rfl) call
    obtain ⟨_, rfl⟩ := verdict_err call
    exact ⟨G', post, fun _ eq => by cases eq⟩

private theorem read_engine_verdict {α : Type} {G1 : Ghost} {mid : nbe.Engine}
    {inner : core.result.Result α nbe.Failure} {result : core.result.Result α (error_ast.Error error.Diagnostic)}
    (spec : ReadbackSpecs rows) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (pre : EnginePost (engineWorld en) G Δ en mid G1)
    (failure : ∀ f, inner = .Err f → FailureIn (engineWorld en) G1 Δ mid f)
    (call : nbe.diagnostic.verdict mid inner = Result.ok (result, out)) :
    ∃ G', QuotePost rows G Δ en out G' ∧
      (∀ a, result = .Ok a → inner = .Ok a ∧ out = mid ∧ G' = G1) := by
  have pm := QuotePost.of_engine outer pre
  obtain ⟨G', post, okCase⟩ := read_verdict spec pm.inv pm.outer (pre.sameMeta ▸ overlay)
    (fun f hf => FailureIn.arena pm.outer ((outer.of_post pre).2 ▸ failure f hf)) call
  exact ⟨G', pm.trans post, okCase⟩

theorem worker_type_verdict {ty r} (spec : ReadbackSpecs rows)
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (call : nbe.Engine.check_decl_type en ty = Result.ok (r, out)) :
    ∃ G', QuotePost rows G Δ en out G' ∧
      ∀ l, r = .Ok l → ∃ u, (EngineRd out).LvlReads l u := by
  unfold nbe.Engine.check_decl_type at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨G1, pre, levels, failure⟩ := check_telescope_sound _ inv run
  obtain ⟨G', post, success⟩ := read_engine_verdict spec outer overlay pre failure diag
  refine ⟨G', post, fun l accepted => ?_⟩
  obtain ⟨hi, rfl, _⟩ := success l accepted
  obtain ⟨_, u, reads, _⟩ := levels l hi
  exact ⟨u, reads⟩

theorem worker_value_verdict {v ty r} (spec : ReadbackSpecs rows)
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (call : nbe.Engine.check_decl_value en v ty = Result.ok (r, out)) :
    ∃ G', QuotePost rows G Δ en out G' := by
  unfold nbe.Engine.check_decl_value at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨_, pre, _, failure⟩ := check_value_sound _ inv run
  obtain ⟨G', post, _⟩ := read_engine_verdict spec outer overlay pre failure diag
  exact ⟨G', post⟩

theorem worker_infer_verdict {e r} (spec : ReadbackSpecs rows)
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (call : nbe.Engine.infer_term en true e = Result.ok (r, out)) :
    ∃ G', QuotePost rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_infer_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdict spec outer overlay pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allows)⟩

theorem worker_eval_verdict {e r} (spec : ReadbackSpecs rows)
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (call : nbe.Engine.eval_term en e = Result.ok (r, out)) :
    ∃ G', QuotePost rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.eval_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_eval_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdict spec outer overlay pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env (pre.ghost.envOrigin root ▸ allows))⟩

theorem worker_agree_verdict {x y r} (spec : ReadbackSpecs rows)
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (vx : ValAt G Δ (EngineRd en) en.d x) (vy : ValAt G Δ (EngineRd en) en.d y)
    (call : nbe.Engine.types_agree en x y = Result.ok (r, out)) : ∃ G', QuotePost rows G Δ en out G' := by
  unfold nbe.Engine.types_agree at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨_, rx, bx, ax⟩ := vx
  obtain ⟨_, ry, by', ay⟩ := vy
  obtain ⟨_, pre, result⟩ := engine_conv_types_sound _ inv rx ry bx by' ax ay run
  obtain ⟨G', post, _⟩ := read_engine_verdict spec outer overlay pre (fun f eq => by cases eq; exact result) diag
  exact ⟨G', post⟩

theorem worker_readback_verdict {v r} (spec : ReadbackSpecs rows)
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (val : ValAt G Δ (EngineRd en) en.d v) (call : nbe.Engine.read_back en v = Result.ok (r, out)) :
    ∃ G', QuotePost rows G Δ en out G' := by
  unfold nbe.Engine.read_back at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨_, pre, _, failure⟩ := quote_val spec inv outer val run
  obtain ⟨G', post, _⟩ := read_verdict spec pre.inv pre.outer (pre.meta ▸ overlay) failure diag
  exact ⟨G', pre.trans post⟩

/-- Every public exit of the typed checker carries the state returned by the last engine operation. -/
theorem worker_check_typed_frame {d value thm result} (spec : ReadbackSpecs rows)
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en) (overlay : en.«meta».val = [])
    (call : check.check_typed en d value thm = Result.ok (result, out)) : ∃ G', QuotePost rows G Δ en out G' := by
  unfold check.check_typed at call
  obtain ⟨⟨r₁, e₁⟩, ht, call⟩ := bind_eq_ok call
  obtain ⟨G₁, typePost, levels⟩ := worker_type_verdict spec inv outer overlay ht
  obtain ⟨mapped, mapErr, call⟩ := bind_eq_ok call
  unfold core.result.Result.map_err at mapErr
  cases r₁ with
  | Err err =>
    obtain ⟨_, _, mapErr⟩ := bind_eq_ok mapErr
    cases Result.ok_injective mapErr
    cases Result.ok_injective call
    exact ⟨G₁, typePost⟩
  | Ok l =>
    cases Result.ok_injective mapErr
    obtain ⟨mode, hm, call⟩ := bind_eq_ok call
    have checked : ∃ G₂, QuotePost rows G Δ en (mode.elim id Prod.snd) G₂ := by
      cases thm with
      | false => cases Result.ok_injective hm; exact ⟨G₁, typePost⟩
      | true =>
        simp only [↓reduceIte] at hm
        obtain ⟨⟨b, e₂⟩, hz, hm⟩ := bind_eq_ok hm
        obtain ⟨u, reads⟩ := levels l rfl
        obtain ⟨ep, _, _⟩ := Inv.of_level_eq typePost.inv reads (LvlEval.zero_of_wf typePost.inv.levels) hz
        have next := typePost.trans (QuotePost.of_engine typePost.outer ep)
        cases b with
        | true => cases Result.ok_injective hm; exact ⟨_, next⟩
        | false =>
          obtain ⟨_, _, hm⟩ := bind_eq_ok hm
          cases Result.ok_injective hm
          exact ⟨_, next⟩
    obtain ⟨G₂, p₂⟩ := checked
    cases mode with
    | inr pair => cases Result.ok_injective call; exact ⟨_, p₂⟩
    | inl e₂ =>
      cases value with
      | none => cases Result.ok_injective call; exact ⟨_, p₂⟩
      | some v =>
        obtain ⟨⟨r₂, e₃⟩, hv, call⟩ := bind_eq_ok call
        obtain ⟨_, pv⟩ := worker_value_verdict spec p₂.inv p₂.outer (p₂.meta ▸ overlay) hv
        have p₃ := p₂.trans pv
        obtain ⟨branch, hb, call⟩ := bind_eq_ok call
        have next : ∃ G', QuotePost rows G Δ en (branch.elim id Prod.snd) G' := by
          cases r₂ with
          | Ok b => cases b <;> cases Result.ok_injective hb <;> exact ⟨_, p₃⟩
          | Err err =>
            cases err with
            | Unsupported msg => cases Result.ok_injective hb; exact ⟨_, p₃⟩
            | Invalid msg =>
              obtain ⟨⟨ri, ei⟩, hi, hb⟩ := bind_eq_ok hb
              obtain ⟨_, pi, values⟩ := worker_infer_verdict spec p₃.inv p₃.outer (p₃.meta ▸ overlay) hi
              have p₄ := p₃.trans pi
              cases ri with
              | Err _ => cases Result.ok_injective hb; exact ⟨_, p₄⟩
              | Ok x =>
                obtain ⟨⟨re, ee⟩, he, hb⟩ := bind_eq_ok hb
                obtain ⟨_, pe, evals⟩ := worker_eval_verdict spec p₄.inv p₄.outer (p₄.meta ▸ overlay) he
                have p₅ := p₄.trans pe
                cases re with
                | Err _ => cases Result.ok_injective hb; exact ⟨_, p₅⟩
                | Ok y =>
                  obtain ⟨⟨ra, ea⟩, ha, hb⟩ := bind_eq_ok hb
                  obtain ⟨_, pa⟩ := worker_agree_verdict spec p₅.inv p₅.outer (p₅.meta ▸ overlay)
                    (valAt_post pe (values x rfl)) (evals y rfl) ha
                  have p₆ := p₅.trans pa
                  cases ra with
                  | Err _ => cases Result.ok_injective hb; exact ⟨_, p₆⟩
                  | Ok b => cases b <;> cases Result.ok_injective hb <;> exact ⟨_, p₆⟩
        obtain ⟨_, pb⟩ := next
        cases branch with
        | inr pair => cases Result.ok_injective call; exact ⟨_, pb⟩
        | inl engine =>
          obtain ⟨⟨ri, ei⟩, hi, call⟩ := bind_eq_ok call
          obtain ⟨_, pi, values⟩ := worker_infer_verdict spec pb.inv pb.outer (pb.meta ▸ overlay) hi
          have pi' := pb.trans pi
          cases ri with
          | Err _ => cases Result.ok_injective call; exact ⟨_, pi'⟩
          | Ok val =>
            obtain ⟨⟨rr, er⟩, hr, call⟩ := bind_eq_ok call
            obtain ⟨_, pr⟩ := worker_readback_verdict spec pi'.inv pi'.outer (pi'.meta ▸ overlay) (values val rfl) hr
            have pr' := pi'.trans pr
            cases rr with
            | Err _ => cases Result.ok_injective call; exact ⟨_, pr'⟩
            | Ok term =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨last, decl⟩, mkDecl, call⟩ := bind_eq_ok call
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              have same : last = er := by
                split at mkDecl
                · cases Result.ok_injective mkDecl; rfl
                · split at mkDecl
                  · obtain ⟨⟨tmp, safety⟩, hm, mkDecl⟩ := bind_eq_ok mkDecl
                    cases Result.ok_injective mkDecl
                    split at hm
                    · cases Result.ok_injective hm; rfl
                    · obtain ⟨_, _, hm⟩ := bind_eq_ok hm
                      cases Result.ok_injective hm; rfl
                  · cases Result.ok_injective mkDecl; rfl
              subst last
              cases Result.ok_injective call
              exact ⟨_, pr'⟩

end Layered.Check
