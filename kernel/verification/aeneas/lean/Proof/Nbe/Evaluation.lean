import Proof.Nbe.AllocationBE
import Proof.Nbe.Support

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

/-- A term containing a local has an origin dependent on a local context. -/
theorem Ghost.termOrigin_ne_independent {W : World} {G : Ghost} {Δ : Ctx} {env e : U32} (hf : HasFree W e) :
    G.termOrigin W Δ env e ≠ .independent := by
  simp only [Ghost.termOrigin, Nbe.termOrigin, hf, ite_true]
  cases G.handles.env env <;> simp [LocalOrigin.join]

/-- Compound evaluation dispatches applications and lets, allocates binder
closures, and composes evaluation with projection. -/
theorem eval_compound_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs) :
    Contract.eval_compound W names (Proof.Core.body fs) := by
  intro self env e out h G Δ σ hinv henv hb hu
  dsimp only [Proof.Core.eval_compound, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hn := hinv.world.terms view e node hview hnode
  cases node with
  | App f a => exact ih.eval_app self env e out h G Δ σ hinv henv hb hu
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
    refine ⟨_, Δ, hg, .refl _, hinv1, hs, fun w hw => ?_⟩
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
    refine ⟨_, Δ, hg, .refl _, hinv1, hs, fun w hw => ?_⟩
    cases hw
    exact ⟨.pi d σ b, .pi hsv (henv.mono hs), fun _ hk => hk,
      by simp [Ghost.withVal]; exact LocalOrigin.Refines.refl _,
      fun _ _ _ _ _ => .pi hn (Agree.refl _ _ _)⟩
  | Let ty value body => exact ih.eval_let self env value body out h G Δ σ e ty hinv henv hb hu hn
  | Proj n i s =>
    obtain ⟨⟨r, self1⟩, he, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, hq1⟩ :=
      ih.eval self env s _ he G Δ σ hinv henv hb hu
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
          (by rw [hf1.depth]; exact hsc _ hb) hua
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
  intro args self env i lenv body out h G Δ σ τ hinv hσ hτ hbσ hbτ huσ huτ hi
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
        obtain ⟨G2, hinv2, hg2, -, -, -, hulenv2, href2⟩ :=
          hinv1.extend hs2 hok2 hold hnew hext2 hret
            (EnvRep.isSome (hτ.mono hs1)) (Reads.isSome ha) hulenv1 huval1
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

end Kernel.Proof.Nbe
