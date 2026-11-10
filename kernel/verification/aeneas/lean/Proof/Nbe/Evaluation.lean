import Proof.Nbe.AllocationBE
import Proof.Nbe.Support
import Proof.Nbe.FrameGrowth
import Proof.Inductive.WorldClosure

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The memo-miss closure evaluates the compound under its captured key environment. -/
theorem eval_memo_closure_1_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalSemantics W names (fun self env e => Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once (Proof.Core.body fs) (env, e) self) := by
  intro self env e out h
  exact ih.eval_compound self env e out h

/-- The closure for terms with locals evaluates the captured compound directly. -/
theorem eval_memo_closure_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalSemantics W names (fun self env e => Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFailure.call_once (Proof.Core.body fs) (env, e) self) := by
  intro self env e out h
  exact ih.eval_compound self env e out h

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
  intro value self env body out h G Δ σ e ty hinv henv hb hu hterms hn
  dsimp only [Proof.Core.eval_let_loop, Proof.Core.body] at h
  obtain ⟨⟨r, self1⟩, hv, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
    ih.eval self env value _ hv G Δ σ hinv henv hb hu
      (hterms.sub hn (by simp [nodeChildren]))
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
    obtain ⟨G2, hinv2, hg2, scopes2, locals2, hval2, hue2, href2⟩ :=
      hinv1.extend hs2 hok2 ((extend_clearable hinv1.clearable hext).extended) hold hnew hext2 hret
        (EnvRep.isSome (henv.mono hs1)) (Reads.isSome ha) hue1 hua1
    have hs2 := hs2.issued (EvaluatorIssuance.of_eq rfl rfl scopes2 locals2 rfl hval2 rfl)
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
      · exact ih.eval_let_loop _ _ _ _ out h G2 Δ1 (σ.push a) body _ hinv2 hr2 hb2 hue2 (by rw [hf1.termLocals]; exact hterms.sub hn (by simp [nodeChildren])) hW
      all_goals
        exact ih.eval _ _ _ out h G2 Δ1 (σ.push a) hinv2 hr2 hb2 hue2
          (by rw [hf1.termLocals]; exact hterms.sub hn (by simp [nodeChildren]))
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

/-- A term containing a local has an origin dependent on a local context. -/
theorem Ghost.termOrigin_ne_independent {W : World} {G : Ghost} {Δ : Ctx} {env e : U32} (hf : HasFree W e) :
    G.termOrigin W Δ env e ≠ .independent := by
  simp only [Ghost.termOrigin, Nbe.termOrigin, hf, ite_true]
  cases G.handles.env env <;> simp [LocalOrigin.join]

/-- Compound evaluation dispatches applications and lets, allocates binder
closures, and composes evaluation with projection. -/
theorem eval_compound_semantics (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    EvalSemantics W names (Proof.Core.eval_compound (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv henv hb hu hterms
  dsimp only [Proof.Core.eval_compound, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hn := hinv.world.terms view e node hview hnode
  cases node with
  | App f a => exact ih.eval_app self env e out h G Δ σ hinv henv hb hu hterms
  | Lam d b =>
    obtain ⟨⟨v, self1⟩, hp, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hi, vals, hvals, rfl⟩ := push_structure hp
    have hparts : SlotOrigins W (G.withVal v (G.termOrigin W Δ env e)).handles
        (Rd.ofEngine names { self with s := { self.s with vals := vals } }) v (.Lam d env b) := by
      refine ⟨henv.isSome, ?_, ?_⟩
      · simp only [Ghost.withVal, Function.update_self]
        exact LocalOrigin.Refines.join_left _ _
      · simp only [Ghost.withVal, Function.update_self]
        intro hf
        rcases hf with hf | hf
        · exact Ghost.termOrigin_ne_independent (HasFree.sub hn (by simp [nodeChildren]) hf)
        · exact Ghost.termOrigin_ne_independent (HasFree.sub hn (by simp [nodeChildren]) hf)
    obtain ⟨hinv1, hg, hs, hsv⟩ := hinv.push hp (G.termOrigin W Δ env e) hparts (by
      intro n l c sp hc; cases hc)
      ⟨hterms.sub hn (by simp [nodeChildren]), hterms.sub hn (by simp [nodeChildren])⟩
      (by intro e he; cases he) (by intro lid sp he; cases he)
      ⟨Inductive.inv_closed hinv _ _ hn _ (by simp [nodeChildren]),
        Inductive.inv_closed hinv _ _ hn _ (by simp [nodeChildren])⟩
    refine ⟨_, Δ, hg, .refl _, hinv1, hs.issued (EvaluatorIssuance.push hp (fun c equal =>
      (LocalOrigin.activeContext (LocalOrigin.join_allows hu (termOrigin_allows W Δ e)) equal).trans hinv.frame.context)), fun w hw => ?_⟩
    cases hw
    exact ⟨.lam d σ b, .lam hsv (henv.mono hs), fun _ hk => hk,
      by simp [Ghost.withVal]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ _ _ => .lam hn (Agree.refl _ _ _)⟩
  | Pi d b =>
    obtain ⟨⟨v, self1⟩, hp, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hi, vals, hvals, rfl⟩ := push_structure hp
    have hparts : SlotOrigins W (G.withVal v (G.termOrigin W Δ env e)).handles
        (Rd.ofEngine names { self with s := { self.s with vals := vals } }) v (.Pi d env b) := by
      refine ⟨henv.isSome, ?_, ?_⟩
      · simp only [Ghost.withVal, Function.update_self]
        exact LocalOrigin.Refines.join_left _ _
      · simp only [Ghost.withVal, Function.update_self]
        intro hf
        rcases hf with hf | hf
        · exact Ghost.termOrigin_ne_independent (HasFree.sub hn (by simp [nodeChildren]) hf)
        · exact Ghost.termOrigin_ne_independent (HasFree.sub hn (by simp [nodeChildren]) hf)
    obtain ⟨hinv1, hg, hs, hsv⟩ := hinv.push hp (G.termOrigin W Δ env e) hparts (by
      intro n l c sp hc; cases hc)
      ⟨hterms.sub hn (by simp [nodeChildren]), hterms.sub hn (by simp [nodeChildren])⟩
      (by intro e he; cases he) (by intro lid sp he; cases he)
      ⟨Inductive.inv_closed hinv _ _ hn _ (by simp [nodeChildren]),
        Inductive.inv_closed hinv _ _ hn _ (by simp [nodeChildren])⟩
    refine ⟨_, Δ, hg, .refl _, hinv1, hs.issued (EvaluatorIssuance.push hp (fun c equal =>
      (LocalOrigin.activeContext (LocalOrigin.join_allows hu (termOrigin_allows W Δ e)) equal).trans hinv.frame.context)), fun w hw => ?_⟩
    cases hw
    exact ⟨.pi d σ b, .pi hsv (henv.mono hs), fun _ hk => hk,
      by simp [Ghost.withVal]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ _ _ => .pi hn (Agree.refl _ _ _)⟩
  | Let ty value body => exact ih.eval_let self env value body out h G Δ σ e ty hinv henv hb hu hterms hn
  | Proj n i s =>
    obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
      ih.eval self env s _ he G Δ σ hinv henv hb hu
        (hterms.sub hn (by simp [nodeChildren]))
    cases r with
    | Err err =>
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨a, ha, hsc, huse, hat⟩ := hq1 val rfl
      have hua : G1.UsableVal Δ1 val :=
        huse Δ1 (hf1.allows (LocalOrigin.join_allows hu (termOrigin_allows W Δ s)))
      obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
        ih.project self1 val n i out h G1 Δ1 a hinv1 ha
          (by rw [hf1.depth]; exact hsc _ hb) hua (hinv1.projName hn)
      have ho : (G.termOrigin W Δ env s).Refines (G.termOrigin W Δ env e) :=
        LocalOrigin.Refines.join (LocalOrigin.Refines.join_left _ _)
          ((termOrigin_subterm (fun hf => HasFree.sub hn (by simp [nodeChildren]) hf)).trans
            (LocalOrigin.Refines.join_right hu (termOrigin_allows W Δ e)))
      have ho2 := huse.trans ho
      refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hinv2, hs1.trans hs2, fun v hv => ?_⟩
      obtain ⟨b, hb2, hsc2, hu2, hat2⟩ := hq2 v hv
      refine ⟨b, hb2, fun k hk => hsc2 k (hsc k hk), hu2.trans ho2, ?_⟩
      have hat1 := (hat.restrict ho).grow hg2.locals
      intro Δ'' hc ho hp hs
      exact .proj hn
        (hat1 Δ'' hc ho (hp.trans hf2.extends_.params) (hs.trans hf2.scope))
        ((hat2.restrict ho2) Δ'' hc ho hp hs)
  | _ => simp at h

/-- Existing environments retain their origins as the ghost state grows. -/
theorem GhostExtends.envOrigin {G G' : Ghost} {R : Rd} (h : GhostExtends G G' R)
    {env σ} (hr : EnvRep R env σ) : G'.handles.env env = G.handles.env env := by
  obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hr.isSome
  exact h.envs env node hn

/-- The lambda-argument loop consumes consecutive binders with evaluated
arguments, preserving scoped environments and replayable consumption evidence. -/
theorem eval_lam_args_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_lam_args_loop W names (Proof.Core.body fs) := by
  intro args self env i lenv body out h G Δ σ τ hinv hσ hτ hbσ hbτ huσ huτ hi hbody hargs
  have huo := lamArgsOrigin_allows (W := W) (args := args.val) (body := body) huσ huτ
  have hoτ : (G.handles.env lenv).Refines (lamArgsOrigin G W Δ env lenv args.val body) :=
    (LocalOrigin.Refines.join_left _ _).trans
      (LocalOrigin.Refines.join_right huσ
        (LocalOrigin.join_allows huτ (termsOrigin_allows _ _ _)))
  have hdone : EnginePost W names G Δ self (.Ok (lenv, body, i), self)
      (LamArgsOut W σ τ (lamArgsOrigin G W Δ env lenv args.val body) args.val body i.val) := by
    refine ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun r hr => ?_⟩
    cases hr
    exact ⟨τ, hτ, fun _ _ ht => ht, hoτ, fun _ _ _ _ _ => .done⟩
  dsimp only [Proof.Core.eval_lam_args_loop, Proof.Core.body] at h
  split at h
  · obtain ⟨view, hv, h⟩ := bind_eq_ok h
    obtain ⟨node, hn, h⟩ := bind_eq_ok h
    have hW := hinv.world.terms view body node hv hn
    cases node with
    | Lam d b =>
      obtain ⟨i1, hsub, h⟩ := bind_eq_ok h
      have hminus : i.val = i1.val + 1 := by
        have he := UScalar.sub_equiv i 1#usize
        rw [hsub] at he
        have := he.2.1
        have h1 : (1#usize : Usize).val = 1 := rfl
        omega
      obtain ⟨term, ht, h⟩ := bind_eq_ok h
      have ht' : args.val[i1.val]? = some term := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at ht
        split at ht
        · simp at ht
        · rename_i x hx
          cases Result.ok_injective ht
          exact hx
      have hmem := List.mem_of_getElem? ht'
      obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
      obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
        ih.eval self env term _ he G Δ σ hinv hσ hbσ huσ
          (hargs term (List.mem_of_getElem? ht'))
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨a, ha, hsc, huse, hat⟩ := hq1 val rfl
        have hoEval : (G.termOrigin W Δ env term).Refines
            (lamArgsOrigin G W Δ env lenv args.val body) :=
          LocalOrigin.Refines.join (LocalOrigin.Refines.join_left _ _)
            (termOrigin_refines huo (fun hf => lamArgsOrigin_ne_independent ⟨term, by simp [hmem], hf⟩))
        have huenv1 : G1.UsableEnv Δ1 env := by
          change (G1.handles.env env).Allows Δ1
          rw [hg1.envOrigin hσ]
          exact hf1.allows huσ
        have hulenv1 : G1.UsableEnv Δ1 lenv := by
          change (G1.handles.env lenv).Allows Δ1
          rw [hg1.envOrigin hτ]
          exact hf1.allows huτ
        have huval1 : G1.UsableVal Δ1 val := huse Δ1
          (hf1.allows (LocalOrigin.join_allows huσ (termOrigin_allows _ _ _)))
        obtain ⟨⟨lenv1, self2⟩, hext, h⟩ := bind_eq_ok h
        obtain ⟨hs2, hok2, hr2, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
          extend_spec names self1 lenv val lenv1 self2 τ a hinv1.store.extended hext
            (hτ.mono hs1) ha
        obtain ⟨G2, hinv2, hg2, scopes2, locals2, hval2, hulenv2, href2⟩ :=
          hinv1.extend hs2 hok2 ((extend_clearable hinv1.clearable hext).extended) hold hnew hext2 hret
            (EnvRep.isSome (hτ.mono hs1)) (Reads.isSome ha) hulenv1 huval1
        have hs2 := hs2.issued (EvaluatorIssuance.of_eq rfl rfl scopes2 locals2 rfl hval2 rfl)
        have hge := (hg1.trans hg2 hs1).envOrigin hσ
        have huenv2 : G2.UsableEnv Δ1 env := by
          change (G2.handles.env env).Allows Δ1
          rw [hge]
          exact hf1.allows huσ
        have hoL : (G2.handles.env lenv1).Refines
            (lamArgsOrigin G W Δ env lenv args.val body) := by
          apply href2.trans
          apply LocalOrigin.Refines.join
          · rw [hg1.envOrigin hτ]; exact hoτ
          · exact huse.trans hoEval
        have ho2 : (lamArgsOrigin G2 W Δ1 env lenv1 args.val b).Refines
            (lamArgsOrigin G W Δ env lenv args.val body) := by
          apply LocalOrigin.Refines.join
          · rw [hge]; exact LocalOrigin.Refines.join_left _ _
          · apply LocalOrigin.Refines.join hoL
            apply termsOrigin_refines (hf1.allows huo)
            intro term hm hfree
            rcases List.mem_cons.mp hm with rfl | hm
            · exact lamArgsOrigin_ne_independent ⟨body, by simp,
                HasFree.sub hW (by simp [nodeChildren]) hfree⟩
            · exact lamArgsOrigin_ne_independent ⟨term, by simp [hm], hfree⟩
        obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ :=
          ih.eval_lam_args_loop args _ env i1 lenv1 b out h G2 Δ1 σ (τ.push a) hinv2
            (hσ.mono (hs1.trans hs2)) hr2 (by rw [hf1.depth]; exact hbσ)
            (by rw [hf1.depth]; exact hbτ.push (hsc _ hbσ)) huenv2 hulenv2 (by omega)
            (by rw [hf1.termLocals]; exact hbody.sub hW (by simp [nodeChildren]))
            (by rw [hf1.termLocals]; exact hargs)
        refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hs2) hs1, hf1.trans hf3,
          hinv3, hs1.trans (hs2.trans hs3), fun result hresult => ?_⟩
        obtain ⟨τ', hτ', hsc', huse', hpath⟩ := hq3 result hresult
        refine ⟨τ', hτ', fun k hσ hτ => hsc' k hσ (hτ.push (hsc k hσ)), huse'.trans ho2, ?_⟩
        have hat1 := (hat.restrict hoEval).grow (hg2.trans hg3 hs2).locals
        intro Δ'' hc ho hp hs
        rw [hminus]
        exact .next hW ht'
          (hat1 Δ'' hc ho (hp.trans hf3.extends_.params) (hs.trans hf3.scope))
          ((hpath.restrict ho2) Δ'' hc ho hp hs)
    | _ => cases Result.ok_injective h; exact hdone
  · cases Result.ok_injective h
    exact hdone

/-- The lambda-argument entry point has the loop's consumption contract. -/
theorem eval_lam_args_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_lam_args W names (Proof.Core.body fs) := by
  intro self env args i lenv body out h
  exact ih.eval_lam_args_loop args self env i lenv body out h


/-- A consumed lambda prefix reconstructs an application prefix after body evaluation. -/
theorem LamArgsD.prefix {W Δ σ args τ body i τ' body' next}
    (h : LamArgsD W Δ σ args τ body i τ' body' next) {v}
    (he : EvalD W Δ τ' body' v) :
    ∃ f, EvalD W Δ τ body f ∧ AppPrefixD W Δ σ args i f next v := by
  induction h with
  | done => exact ⟨v, he, .done⟩
  | next hn hi ha _ ih =>
    obtain ⟨f, hf, hrest⟩ := ih he
    exact ⟨_, .lam hn (Agree.refl _ _ _), .next hi ha (.beta hf) hrest⟩

/-- A view returns exactly the stored slot value. -/
theorem view_val_slot {names} {self : nbe.Engine} {view : nbe.View} {v node}
    (hv : nbe.Engine.view self = ok view) (hn : nbe.View.val view v = ok node) :
    (Rd.ofEngine names self).slotVal v = some node := by
  cases Result.ok_injective hv
  unfold nbe.View.val at hn
  obtain ⟨i, hi, hn⟩ := bind_eq_ok hn
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨slot, hs, hn⟩ := bind_eq_ok hn
  cases Result.ok_injective hn
  have hs := vec_index hs
  rw [U32.cast_Usize_val_eq] at hs
  exact Option.map_eq_some_iff.mpr ⟨slot, hs, rfl⟩

/-- Existing values retain their origins as the ghost state grows. -/
theorem GhostExtends.valOrigin {G G' : Ghost} {R : Rd} (h : GhostExtends G G' R)
    {v a} (hr : ReadsVal R v a) : G'.handles.val v = G.handles.val v := by
  obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp hr.isSome
  exact h.vals v node hn

/-- Reading a lambda slot determines its closure code and captured environment. -/
theorem Reads.lam_inv {R v a d env body} (h : ReadsVal R v a)
    (hs : R.slotVal v = some (.Lam d env body)) :
    ∃ τ, a = .lam d τ body ∧ EnvRep R env τ := by
  cases h <;> simp_all

/-- A lambda slot's captured environment and body refine its origin. -/
theorem HandlesOK.lam_parts {W H R v d env body} (h : HandlesOK W H R)
    (hs : R.slotVal v = some (.Lam d env body)) :
    (H.env env).Refines (H.val v) ∧ (HasFree W body → H.val v ≠ .independent) := by
  obtain ⟨slot, hn, he⟩ := Option.map_eq_some_iff.mp hs
  have hp := h.slots v slot hn
  rw [he] at hp
  exact ⟨hp.2.1, fun hf => hp.2.2 (Or.inr hf)⟩

/-- An origin covering a contextual reading is contextual itself. -/
theorem LocalOrigin.Refines.ne_independent {a b : LocalOrigin} (h : a.Refines b)
    (hne : a ≠ .independent) : b ≠ .independent := by
  intro hb
  cases a with
  | independent => exact hne rfl
  | dependent c =>
    let Δ : Ctx := ⟨0, [], 0, fun _ => none, c + 1, []⟩
    have hx := h Δ (by rw [hb]; trivial)
    change c + 1 = c at hx
    omega

/-- The application loop evaluates arguments and consecutive lambda bodies,
preserving their ordinary application derivations at the input origin. -/
theorem eval_app_loop_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_app_loop W names (Proof.Core.body fs) := by
  intro self env e head args f i out h G Δ σ a hinv hσ ha hbσ hba huσ hua hi hargs
  let o := appOrigin G W Δ env f args.val
  have huo : o.Allows Δ := appOrigin_allows huσ hua
  have hoe : (G.handles.env env).Refines o := LocalOrigin.Refines.join_left _ _
  have hof : (G.handles.val f).Refines o :=
    (LocalOrigin.Refines.join_left _ _).trans
      (LocalOrigin.Refines.join_right huσ
        (LocalOrigin.join_allows hua (termsOrigin_allows _ _ _)))
  have finish : ∀ (self' : nbe.Engine) (f' : nbe.V) (next : Usize) G' Δ' a',
      GhostExtends G G' (Rd.ofEngine names self) → FrameGrows Δ Δ' →
      Inv W G' Δ' names self' →
      EngineExtends G G' (Rd.ofEngine names self) (Rd.ofEngine names self') →
      ReadsVal (Rd.ofEngine names self') f' a' →
      ScopedBy (fun k => σ.Below k ∧ a.Below k) a' →
      UsableBy o (G'.handles.val f') →
      AtOrigin G' o Δ' (fun Δ'' => AppPrefixD W Δ'' σ args.val i.val a next.val a') →
      next.val ≤ args.val.length →
      Proof.Core.eval_app_loop fs self' env e head args f' next = ok out →
      EnginePost W names G Δ self (appLoopResult out)
        (fun Δ' G' => ValOut (fun k => σ.Below k ∧ a.Below k) o
          (fun Δ'' r => AppTermsD W Δ'' σ args.val i.val a r) Δ' G') := by
    intro self' f' next G' Δ' a' hg hf hinv' hx hr hsc huse hprefix hn hcall
    have hue : G'.UsableEnv Δ' env := by
      change (G'.handles.env env).Allows Δ'
      rw [hg.envOrigin hσ]
      exact hf.allows huσ
    have hur : G'.UsableVal Δ' f' := huse Δ' (hf.allows huo)
    have ho' : (appOrigin G' W Δ' env f' args.val).Refines o := by
      apply LocalOrigin.Refines.join
      · rw [hg.envOrigin hσ]; exact hoe
      · apply LocalOrigin.Refines.join huse
        apply termsOrigin_refines (hf.allows huo)
        intro term hm hfree
        exact appOrigin_ne_independent ⟨term, hm, hfree⟩
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
      ih.eval_app_loop self' env e head args f' next out hcall G' Δ' σ a' hinv'
        (hσ.mono hx) hr (by rw [hf.depth]; exact hbσ)
        (by rw [hf.depth]; exact hsc _ ⟨hbσ, hba⟩) hue hur hn
        (by rw [hf.termLocals]; exact hargs)
    refine ⟨G2, Δ2, hg.trans hg2 hx, hf.trans hf2, hinv2, hx.trans hx2, fun r hrr => ?_⟩
    obtain ⟨b, hread, hsc2, huse2, hat2⟩ := hq2 r hrr
    refine ⟨b, hread, fun k hk => hsc2 k ⟨hk.1, hsc k hk⟩, huse2.trans ho', ?_⟩
    have hp := AppPrefixD.atOrigin_grow hg2.locals hprefix
    intro Δ'' hc ho hp' hs
    exact (hp Δ'' hc ho (hp'.trans hf2.extends_.params) (hs.trans hf2.scope)).finish
      ((hat2.restrict ho') Δ'' hc ho hp' hs)
  dsimp only [Proof.Core.eval_app_loop, Proof.Core.body] at h
  split at h
  · obtain ⟨i1, hsub, h⟩ := bind_eq_ok h
    have hminus : i.val = i1.val + 1 := by
      have he := UScalar.sub_equiv i 1#usize
      rw [hsub] at he
      have := he.2.1
      have h1 : (1#usize : Usize).val = 1 := rfl
      omega
    obtain ⟨term, ht, h⟩ := bind_eq_ok h
    have ht' : args.val[i1.val]? = some term := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at ht
      split at ht
      · simp at ht
      · rename_i x hx
        cases Result.ok_injective ht
        exact hx
    obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
      ih.eval self env term _ he G Δ σ hinv hσ hbσ huσ
          (hargs term (List.mem_of_getElem? ht'))
    have hot : (G.termOrigin W Δ env term).Refines o :=
      LocalOrigin.Refines.join hoe
        (termOrigin_refines huo (fun hf =>
          appOrigin_ne_independent ⟨term, List.mem_of_getElem? ht', hf⟩))
    cases r with
    | Err err =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨b, hb, hscb, hub, hatb⟩ := hq1 val rfl
      have hub1 : G1.UsableVal Δ1 val := hub Δ1 (hf1.allows (hot Δ huo))
      have huf1 : G1.UsableVal Δ1 f := by
        change (G1.handles.val f).Allows Δ1
        rw [hg1.valOrigin ha]
        exact hf1.allows hua
      obtain ⟨s, hstep, h⟩ := bind_eq_ok h
      obtain ⟨view, hv, hstep⟩ := bind_eq_ok hstep
      obtain ⟨node, hn, hstep⟩ := bind_eq_ok hstep
      have hslot := view_val_slot (names := names) hv hn
      have ha1 := ha.mono hs1.toStoreExtends
      have hatb1 := hatb.restrict hot
      have nonlam : ∀ (r : core.result.Result nbe.V nbe.Failure) self2,
          Proof.Core.apply fs self1 f val = ok (r, self2) →
          (match r with
          | .Ok val1 => ok (Sum.inr (self2, env, e, head, args, val1, i1))
          | .Err _ => ok (Sum.inl (r, self2))) = ok s →
          EnginePost W names G Δ self (appLoopResult out)
            (fun Δ' G' => ValOut (fun k => σ.Below k ∧ a.Below k) o
              (fun Δ'' r => AppTermsD W Δ'' σ args.val i.val a r) Δ' G') := by
        intro r self2 happ hs
        obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, hq2⟩ :=
          ih.apply self1 f val _ happ G1 Δ1 a b hinv1 ha1 hb
            (by rw [hf1.depth]; exact hba) (by rw [hf1.depth]; exact hscb _ hbσ) huf1 hub1
        have hop : (G1.pairOrigin f val).Refines o := by
          apply LocalOrigin.Refines.join
          · rw [hg1.valOrigin ha]; exact hof
          · exact hub.trans hot
        cases r with
        | Err err =>
          cases Result.ok_injective hs
          cases Result.ok_injective h
          exact ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2,
            hinv2, hs1.trans hs2, fun _ h => by cases h⟩
        | Ok val1 =>
          cases Result.ok_injective hs
          obtain ⟨c, hc, hscc, huc, hatc⟩ := hq2 val1 rfl
          apply finish self2 val1 i1 G2 Δ2 c (hg1.trans hg2 hs1) (hf1.trans hf2)
            hinv2 (hs1.trans hs2) hc (fun k hk => hscc k ⟨hk.2, hscb k hk.1⟩)
            (huc.trans hop) ?_ (by omega) h
          have htb := hatb1.grow hg2.locals
          intro Δ'' hcur ho hp hs
          rw [hminus]
          exact .next ht'
            (htb Δ'' hcur ho (hp.trans hf2.extends_.params) (hs.trans hf2.scope))
            ((hatc.restrict hop) Δ'' hcur ho hp hs) .done
      cases node with
      | Lam d lenv body =>
        obtain ⟨τ, rfl, hτ⟩ := ha1.lam_inv hslot
        have hbaτ : τ.Below Δ.depth := hba
        obtain ⟨hol, hfree⟩ := hinv1.handles.lam_parts hslot
        have hul : G1.UsableEnv Δ1 lenv := hol _ huf1
        obtain ⟨⟨lenv1, self2⟩, hext, hstep⟩ := bind_eq_ok hstep
        obtain ⟨hs2, hok2, hr2, -, -, envs, ext, rfl, hold, hnew, hext2, hret⟩ :=
          extend_spec names self1 lenv val lenv1 self2 τ b hinv1.store.extended hext hτ hb
        obtain ⟨G2, hinv2, hg2, scopes2, locals2, hval2, hul2, href2⟩ :=
          hinv1.extend hs2 hok2 ((extend_clearable hinv1.clearable hext).extended) hold hnew hext2 hret hτ.isSome hb.isSome hul hub1
        have hs2 := hs2.issued (EvaluatorIssuance.of_eq rfl rfl scopes2 locals2 rfl hval2 rfl)
        have hoe2 : (G2.handles.env env).Refines o := by
          rw [(hg1.trans hg2 hs1).envOrigin hσ]; exact hoe
        have hol2 : (G2.handles.env lenv1).Refines o := href2.trans
          (LocalOrigin.Refines.join (hol.trans (by rw [hg1.valOrigin ha]; exact hof)) (hub.trans hot))
        have huenv2 : G2.UsableEnv Δ1 env := hoe2 _ (hf1.allows huo)
        have holam : (lamArgsOrigin G2 W Δ1 env lenv1 args.val body).Refines o := by
          apply LocalOrigin.Refines.join hoe2
          apply LocalOrigin.Refines.join hol2
          apply termsOrigin_refines (hf1.allows huo)
          intro term hm hf
          rcases List.mem_cons.mp hm with rfl | hm
          · have hne := hfree hf
            rw [hg1.valOrigin ha] at hne
            exact hof.ne_independent hne
          · exact appOrigin_ne_independent ⟨term, hm, hf⟩
        obtain ⟨⟨rlam, self3⟩, hlam, hstep⟩ := bind_eq_ok hstep
        obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, hq3⟩ :=
          ih.eval_lam_args _ env args i1 lenv1 body _ hlam G2 Δ1 σ (τ.push b) hinv2
            (hσ.mono (hs1.trans hs2)) hr2 (by rw [hf1.depth]; exact hbσ)
            (by rw [hf1.depth]; exact hbaτ.push (hscb _ hbσ)) huenv2 hul2 (by omega)
            ((hinv1.termScopes.closures f _ hslot huf1).2)
            (by rw [hf1.termLocals]; exact hargs)
        cases rlam with
        | Err err =>
          obtain ⟨s1, hs1', hstep⟩ := bind_eq_ok hstep
          cases Result.ok_injective hs1'
          cases Result.ok_injective hstep
          cases Result.ok_injective h
          exact ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hs2) hs1, hf1.trans hf3,
            hinv3, hs1.trans (hs2.trans hs3), fun _ h => by cases h⟩
        | Ok result =>
          obtain ⟨lenv2, body1, next⟩ := result
          obtain ⟨τ', hτ', hscτ', huτ', hpath⟩ := hq3 _ rfl
          obtain ⟨s1, hinner, hstep⟩ := bind_eq_ok hstep
          have hobody : (G3.termOrigin W Δ3 lenv2 body1).Refines o := by
            apply LocalOrigin.Refines.join (huτ'.trans holam)
            apply termOrigin_refines ((hf1.trans hf3).allows huo)
            intro hf
            have hp := hpath.here hinv3.current (hf3.allows (holam _ (hf1.allows huo)))
            have hfbody := hp.free_body hf
            have hne := hfree hfbody
            rw [hg1.valOrigin ha] at hne
            exact hof.ne_independent hne
          obtain ⟨⟨reval, self4⟩, heval, hinner⟩ := bind_eq_ok hinner
          obtain ⟨G4, Δ4, hg4, hf4, hinv4, hs4, hq4⟩ :=
            ih.eval self3 lenv2 body1 _ heval G3 Δ3 τ' hinv3 hτ'
              (by rw [hf3.depth, hf1.depth]; exact hscτ' _ hbσ (hbaτ.push (hscb _ hbσ)))
              (huτ' _ (hf3.allows (holam _ (hf1.allows huo))))
              (by
                rw [hf3.termLocals]
                exact (hpath.here hinv3.current (hf3.allows (holam _ (hf1.allows huo)))).scoped
                  ((hinv1.termScopes.closures f _ hslot huf1).2))
          cases reval with
          | Err err =>
            cases Result.ok_injective hinner
            cases Result.ok_injective hstep
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg1.trans (hg2.trans (hg3.trans hg4 hs3) hs2) hs1,
              hf1.trans (hf3.trans hf4), hinv4,
              hs1.trans (hs2.trans (hs3.trans hs4)), fun _ h => by cases h⟩
          | Ok val2 =>
            cases Result.ok_injective hinner
            cases Result.ok_injective hstep
            obtain ⟨c, hc, hscc, huc, hatc⟩ := hq4 val2 rfl
            have hp := hpath.here hinv3.current (hf3.allows (holam _ (hf1.allows huo)))
            apply finish self4 val2 next G4 Δ4 c
              (hg1.trans (hg2.trans (hg3.trans hg4 hs3) hs2) hs1)
              (hf1.trans (hf3.trans hf4)) hinv4 (hs1.trans (hs2.trans (hs3.trans hs4))) hc
              (fun k hk => hscc k (hscτ' k hk.1 (hk.2.push (hscb k hk.1))))
              (huc.trans hobody) ?_ (by have hh : next.val ≤ i1.val := hp.remaining_le; omega) h
            have htb := hatb1.grow (hg2.trans (hg3.trans hg4 hs3) hs2).locals
            have htp := LamArgsD.atOrigin_grow hg4.locals (hpath.restrict holam)
            intro Δ'' hcur ho hparams hscope
            obtain ⟨v, hv, hpref⟩ :=
              (htp Δ'' hcur ho (hparams.trans hf4.extends_.params) (hscope.trans hf4.scope)).prefix
                ((hatc.restrict hobody) Δ'' hcur ho hparams hscope)
            rw [hminus]
            exact .next ht'
              (htb Δ'' hcur ho (hparams.trans (hf3.trans hf4).extends_.params)
                (hscope.trans (hf3.trans hf4).scope)) (.beta hv) hpref
      | _ =>
        obtain ⟨⟨r, self2⟩, happ, hstep⟩ := bind_eq_ok hstep
        exact nonlam r self2 happ hstep
  · cases Result.ok_injective h
    have hi0 : i.val = 0 := by
      rename_i hi0
      simp only [gt_iff_lt, UScalar.lt_equiv] at hi0
      have h0 : (0#usize : Usize).val = 0 := rfl
      omega
    refine ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun r hr => ?_⟩
    cases hr
    exact ⟨a, ha, fun _ hk => hk.2, hof, fun _ _ _ _ _ => hi0 ▸ AppTermsD.done⟩

end Kernel.Proof.Nbe
