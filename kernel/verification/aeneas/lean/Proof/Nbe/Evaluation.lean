import Proof.Nbe.Bodies

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The memo-miss closure evaluates the compound under its captured key environment. -/
theorem eval_memo_closure_1_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_memo_closure_1_call_once W names (Proof.Core.body fs) := by
  intro self env e out h
  exact ih.eval_compound self env e out h

/-- The closure for terms with locals evaluates the captured compound directly. -/
theorem eval_memo_closure_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_memo_closure_call_once W names (Proof.Core.body fs) := by
  intro self env e out h
  exact ih.eval_compound self env e out h

/-- Origins are usable in a grown frame with the same context. -/
theorem FrameGrows.allows {Δ Δ' : Ctx} (h : FrameGrows Δ Δ') {o : LocalOrigin}
    (ho : o.Allows Δ) : o.Allows Δ' := by
  cases o with
  | independent => trivial
  | dependent c => exact h.context.trans ho

/-- A subterm's local dependency refines the containing term's dependency. -/
theorem termOrigin_subterm {W : World} {Δ : Ctx} {e c : Std.U32}
    (hc : HasFree W c → HasFree W e) :
    (termOrigin W Δ c).Refines (termOrigin W Δ e) := by
  apply termOrigin_refines (termOrigin_allows W Δ e)
  intro hf
  simp only [termOrigin, hc hf, ite_true]
  intro h
  cases h

/-- A term's origin depends on the local context, which frame growth preserves. -/
theorem FrameGrows.term_origin_eq {Δ Δ' : Ctx} (h : FrameGrows Δ Δ') (W : World) (e : Std.U32) :
    termOrigin W Δ' e = termOrigin W Δ e := by
  unfold termOrigin
  split <;> simp [h.context]

/-- The let-chain loop evaluates each binding and then its body, preserving
readings, usable origins, and evaluation evidence across local-table growth. -/
theorem eval_let_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_let_loop W names (Proof.Core.body fs) := by
  intro value self env body out h G Δ σ e ty hinv henv hb hu hn
  dsimp only [Proof.Core.eval_let_loop, Proof.Core.body] at h
  obtain ⟨⟨r, self1⟩, hv, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
    ih.eval self env value _ hv G Δ σ hinv henv hb hu
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
  | Ok val =>
    obtain ⟨a, ha, hsc, huse, hat⟩ := hq1 val rfl
    obtain ⟨envNode, henvNode⟩ := Option.isSome_iff_exists.mp (EnvRep.isSome henv)
    have hge := hg1.envs env envNode henvNode
    have hue1 : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [hge]
      exact hf1.allows hu
    have hua1 : G1.UsableVal Δ1 val :=
      huse Δ1 (hf1.allows (LocalOrigin.join_allows hu (termOrigin_allows W Δ value)))
    obtain ⟨⟨env2, self2⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨hs2, hok2, hr2, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
      extend_spec names self1 env val env2 self2 σ a hinv1.store.extended hext
        (henv.mono hs1) ha
    obtain ⟨G2, hinv2, hg2, -, hloc2, -, hue2, href2⟩ :=
      hinv1.extend hs2 hok2 hold hnew hext2 hret
        (EnvRep.isSome (henv.mono hs1)) (Reads.isSome ha) hue1 hua1
    obtain ⟨view, hview, h⟩ := bind_eq_ok h
    obtain ⟨node, hnode, h⟩ := bind_eq_ok h
    have hW := hinv2.world.terms view body node hview hnode
    have ho1 : (G.termOrigin W Δ env value).Refines (G.termOrigin W Δ env e) :=
      LocalOrigin.Refines.join (LocalOrigin.Refines.join_left _ _)
        ((termOrigin_subterm (fun hf => HasFree.sub hn (by simp [nodeChildren]) hf)).trans
          (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e)))
    have hoe : (G2.handles.env env2).Refines (G.termOrigin W Δ env e) := by
      apply href2.trans
      apply LocalOrigin.Refines.join
      · rw [hge]; exact LocalOrigin.Refines.join_left _ _
      · exact huse.trans ho1
    have ho2 : (G2.termOrigin W Δ1 env2 body).Refines (G.termOrigin W Δ env e) := by
      apply LocalOrigin.Refines.join hoe
      rw [hf1.term_origin_eq]
      exact (termOrigin_subterm (fun hf => HasFree.sub hn (by simp [nodeChildren]) hf)).trans
        (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e))
    have hb2 : (σ.push a).Below Δ1.depth := by
      rw [hf1.depth]
      exact hb.push (hsc Δ.depth hb)
    have hpost : EnginePost W names G2 Δ1
        { self1 with s := { self1.s with envs := envs, extended := ext } } out
        (fun Δ' G' => ValOut (σ.push a).Below (G2.termOrigin W Δ1 env2 body)
          (fun Δ'' b => EvalD W Δ'' (σ.push a) body b) Δ' G') := by
      split at h
      · exact ih.eval_let_loop _ _ _ _ out h G2 Δ1 (σ.push a) body _ hinv2 hr2 hb2 hue2 hW
      all_goals exact ih.eval _ _ _ out h G2 Δ1 (σ.push a) hinv2 hr2 hb2 hue2
    obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ := hpost
    refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hs2) hs1, hf1.trans hf3,
      hinv3, hs1.trans (hs2.trans hs3), fun v hv => ?_⟩
    obtain ⟨b, hb3, hsc3, huse3, hat3⟩ := hq3 v hv
    refine ⟨b, hb3, fun k hk => hsc3 k (hk.push (hsc k hk)), huse3.trans ho2, ?_⟩
    have hgrow : LocalTable.Grows G1.locals G3.locals :=
      (hg2.trans hg3 hs2).locals
    have hat1 := (hat.restrict ho1).grow hgrow
    intro Δ'' hc ho hp hs
    exact .letE hn
      (hat1 Δ'' hc ho (hp.trans hf3.extends_.params) (hs.trans hf3.scope))
      ((hat3.restrict ho2) Δ'' hc ho hp hs)

/-- The let entry point delegates to its loop with the same environment and bindings. -/
theorem eval_let_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_let W names (Proof.Core.body fs) := by
  intro self env value body out h
  exact ih.eval_let_loop value self env body out h

end Kernel.Proof.Nbe
