import Proof.Spec.ExecutionApply
import Proof.Spec.ExecutionArguments
import Proof.Nbe.ApplicationBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

universe v
variable {V : Type v} {source : Reading V} {allowed : Name → Prop}

/-- A scoped application prefix retains support of the actual intermediate function. -/
theorem ScopedAppPrefixD.result_support {W frame capture args index fn remaining result}
    (path : ScopedAppPrefixD W source allowed frame capture args index fn remaining result) :
    Supported source allowed (.value fn) → Supported source allowed (.value result) := by
  induction path with
  | done => exact id
  | next found evaluated applied _ ih =>
    intro _
    exact ih (applied.formSupport.child (by simp [subjectChildren, formSubjects]))

/-- Prefix replay retains the ordinary path and scoped witnesses at every supported root. -/
def DependencyAppPrefixEvidence (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (ghost : Ghost) (origin : LocalOrigin) (frame : Ctx) (capture : CEnv) (args : List U32)
    (index : Nat) (fn : CVal) (remaining : Nat) (result : CVal) : Prop :=
  AtOrigin ghost origin frame (fun replay => AppPrefixD W replay capture args index fn remaining result) ∧
  AtOrigin ghost origin frame (fun replay => ∀ root,
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture) →
    Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value fn) →
    (∀ term ∈ args, Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
      (.term term)) →
    ScopedAppPrefixD W source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
      replay capture args index fn remaining result)

/-- Prefix provenance replays after ghost-local growth at the same checking scope. -/
theorem DependencyAppPrefixEvidence.grow {history W ghost later origin frame capture args index fn remaining result}
    (evidence : DependencyAppPrefixEvidence history W source ghost origin frame capture args index fn remaining result)
    (growth : LocalTable.Grows ghost.locals later.locals) :
    DependencyAppPrefixEvidence history W source later origin frame capture args index fn remaining result := by
  refine ⟨AppPrefixD.atOrigin_grow growth evidence.1, ?_⟩
  intro replay current permitted parameters scope root support captures function terms
  have extension : FrameExtends (replay.restrictTo ghost.locals) replay := by
    refine ⟨rfl, fun i entry found => ?_⟩
    rw [current]
    exact growth _ _ _ found
  have restricted := support.frame_restrict (smaller := replay.restrictTo ghost.locals) rfl extension.locals
  have path := evidence.2 (replay.restrictTo ghost.locals) rfl (by cases origin <;> exact permitted)
    parameters scope root restricted captures function terms
  exact path.locals_mono extension support

/-- Lambda-path replay retains all actual argument values after ghost-local growth. -/
theorem dependency_lam_args_atOrigin_grow {history W ghost later origin frame capture args closure body
    index closure' body' remaining}
    (evidence : AtOrigin ghost origin frame (fun replay =>
      LamArgsD W replay capture args closure body index closure' body' remaining ∧ ∀ root,
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture closure) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.term body) →
        (∀ term ∈ args, Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
          (.term term)) →
        ScopedLamArgsD W source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
          replay capture args closure body index closure' body' remaining))
    (growth : LocalTable.Grows ghost.locals later.locals) :
    AtOrigin later origin frame (fun replay =>
      LamArgsD W replay capture args closure body index closure' body' remaining ∧ ∀ root,
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture closure) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.term body) →
        (∀ term ∈ args, Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
          (.term term)) →
        ScopedLamArgsD W source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
          replay capture args closure body index closure' body' remaining) := by
  intro replay current permitted parameters scope
  have extension : FrameExtends (replay.restrictTo ghost.locals) replay := by
    refine ⟨rfl, fun i entry found => ?_⟩
    rw [current]
    exact growth _ _ _ found
  obtain ⟨path, scopedPath⟩ := evidence (replay.restrictTo ghost.locals) rfl
    (by cases origin <;> exact permitted) parameters scope
  refine ⟨path.locals_mono extension, ?_⟩
  intro root support captures closures terms arguments
  have restricted := support.frame_restrict (smaller := replay.restrictTo ghost.locals) rfl extension.locals
  exact (scopedPath root restricted captures closures terms arguments).locals_mono extension support

/-- The actual result of optimized application carries ordinary and scoped argument paths. -/
def DependencyAppTermsOut (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (capture : CEnv) (fn : CVal) (origin : LocalOrigin) (args : List U32) (index : Nat)
    (frame : Ctx) (ghost : Ghost) (store : Rd) (handle : nbe.V) : Prop :=
  ValOut (fun k => capture.Below k ∧ fn.Below k) origin
    (fun replay result => AppTermsD W replay capture args index fn result ∧ ∀ root,
      Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
      Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture) →
      Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.value fn) →
      (∀ term ∈ args, Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
        (.term term)) →
      ScopedAppTermsD W source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
        replay capture args index fn result) frame ghost store handle

/-- The application-loop induction contract records exact results, all consumed
arguments, companion memo provenance and output-frame support flow. -/
def DependencyAppLoopSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (applyArgs : nbe.Engine → nbe.EnvId → U32 → U32 → Slice U32 → nbe.V → Usize →
      Result (Sum (core.result.Result nbe.V nbe.Failure × nbe.Engine) (nbe.V × nbe.Engine))) : Prop :=
  ∀ self env term head args fn index out, applyArgs self env term head args fn index = ok out →
    ∀ ghost frame capture fnValue, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      EnvRep (Rd.ofEngine names self) env capture → ReadsVal (Rd.ofEngine names self) fn fnValue →
      capture.Below frame.depth → fnValue.Below frame.depth →
      ghost.UsableEnv frame env → ghost.UsableVal frame fn → index.val ≤ args.val.length →
      (∀ argument ∈ args.val, TermScoped W frame.termLocals.length argument) →
      DependencyEnginePost history W source names ghost frame self (appLoopResult out)
        (DependencyAppTermsOut history W source capture fnValue (appOrigin ghost W frame env fn args.val)
          args.val index.val)

/-- The actual optimized application loop composes scoped argument evaluation,
consecutive lambda consumption and single application on its original results. -/
theorem eval_app_loop_dependency_body {history W names fs}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs))
    (applyFn : DependencyApplySemantics history W source names (Proof.Core.apply fs))
    (consume : DependencyLamArgsSemantics history W source names
      (fun args self env index lenv body => Proof.Core.eval_lam_args fs self env args index lenv body))
    (loop : DependencyAppLoopSemantics history W source names (Proof.Core.eval_app_loop fs)) :
    DependencyAppLoopSemantics history W source names (Proof.Core.eval_app_loop (Proof.Core.body fs)) := by
  intro self env e head args f i out h G Δ σ a hinv cache hσ ha hbσ hba huσ hua hi hargs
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
      EvalSupportCache history W source G' (Rd.ofEngine names self') →
      DependencyFrameFlow history source Δ Δ' →
      DependencyAppPrefixEvidence history W source G' o Δ' σ args.val i.val a next.val a' →
      next.val ≤ args.val.length →
      Proof.Core.eval_app_loop fs self' env e head args f' next = ok out →
      DependencyEnginePost history W source names G Δ self (appLoopResult out)
        (DependencyAppTermsOut history W source σ a o args.val i.val) := by
    intro self' f' next G' Δ' a' hg hf hinv' hx hr hsc huse prefixCache prefixFlow hprefix hn hcall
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
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, cache2, flow2, hq2⟩ :=
      loop self' env e head args f' next out hcall G' Δ' σ a' hinv' prefixCache
        (hσ.mono hx) hr (by rw [hf.depth]; exact hbσ)
        (by rw [hf.depth]; exact hsc _ ⟨hbσ, hba⟩) hue hur hn
        (by rw [hf.termLocals]; exact hargs)
    refine ⟨G2, Δ2, hg.trans hg2 hx, hf.trans hf2, hinv2, hx.trans hx2, cache2, prefixFlow.trans flow2, fun r hrr => ?_⟩
    obtain ⟨b, hread, hsc2, huse2, hat2⟩ := hq2 r hrr
    refine ⟨b, hread, fun k hk => hsc2 k ⟨hk.1, hsc k hk⟩, huse2.trans ho', ?_⟩
    have prefixes := hprefix.grow hg2.locals
    intro replay current permitted parameters scope
    have prior := prefixes.1 replay current permitted (parameters.trans hf2.extends_.params)
      (scope.trans hf2.scope)
    obtain ⟨tail, scopedTail⟩ := (hat2.restrict ho') replay current permitted parameters scope
    refine ⟨prior.finish tail, ?_⟩
    intro root frameSupport captures function terms
    have checkedPrefix := prefixes.2 replay current permitted (parameters.trans hf2.extends_.params)
      (scope.trans hf2.scope) root frameSupport captures function terms
    exact checkedPrefix.finish (scopedTail root frameSupport captures (checkedPrefix.result_support function) terms)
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
    obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, hq1⟩ :=
      evaluate self env term _ he G Δ σ hinv cache hσ hbσ huσ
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
      exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨b, hb, hscb, hub, hatb, dependencyB⟩ := hq1 val rfl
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
          DependencyEnginePost history W source names G Δ self (appLoopResult out)
            (DependencyAppTermsOut history W source σ a o args.val i.val) := by
        intro r self2 happ hs
        obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, cache2, flow2, hq2⟩ :=
          applyFn self1 f val _ happ G1 Δ1 a b hinv1 cache1 ha1 hb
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
            hinv2, hs1.trans hs2, cache2, flow1.trans flow2, fun _ h => by cases h⟩
        | Ok val1 =>
          cases Result.ok_injective hs
          obtain ⟨c, hc, hscc, huc, hatc⟩ := hq2 val1 rfl
          apply finish self2 val1 i1 G2 Δ2 c (hg1.trans hg2 hs1) (hf1.trans hf2)
            hinv2 (hs1.trans hs2) hc (fun k hk => hscc k ⟨hk.2, hscb k hk.1⟩)
            (huc.trans hop) cache2 (flow1.trans flow2) ?_ (by omega) h
          have htb := hatb1.grow hg2.locals
          have depB := (dependencyB.restrict hot).grow hg2.locals
          constructor
          · intro replay current permitted parameters scope
            rw [hminus]
            exact .next ht' (htb replay current permitted)
              ((hatc.restrict hop) replay current permitted parameters scope).1 .done
          · intro replay current permitted parameters scope root frameSupport captures function terms
            have checkedB := depB root replay current permitted frameSupport captures
              (terms term (List.mem_of_getElem? ht'))
            have checkedC := ((hatc.restrict hop) replay current permitted parameters scope).2
              root frameSupport function (supported_eval_parts checkedB.formSupport).2.2
            rw [hminus]
            exact .next ht' checkedB checkedC .done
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
        obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, cache3, flow3, hq3⟩ :=
          consume args _ env i1 lenv1 body _ hlam G2 Δ1 σ (τ.push b) hinv2
            (cache1.mono hs2.toStoreExtends hg2 rfl)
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
            hinv3, hs1.trans (hs2.trans hs3), cache3, flow1.trans flow3, fun _ h => by cases h⟩
        | Ok result =>
          obtain ⟨lenv2, body1, next⟩ := result
          obtain ⟨τ', hτ', hscτ', huτ', hpath⟩ := hq3 _ rfl
          obtain ⟨s1, hinner, hstep⟩ := bind_eq_ok hstep
          have hobody : (G3.termOrigin W Δ3 lenv2 body1).Refines o := by
            apply LocalOrigin.Refines.join (huτ'.trans holam)
            apply termOrigin_refines ((hf1.trans hf3).allows huo)
            intro hf
            have hp := hpath.here hinv3.current (hf3.allows (holam _ (hf1.allows huo)))
            have hfbody := hp.1.free_body hf
            have hne := hfree hfbody
            rw [hg1.valOrigin ha] at hne
            exact hof.ne_independent hne
          obtain ⟨⟨reval, self4⟩, heval, hinner⟩ := bind_eq_ok hinner
          obtain ⟨G4, Δ4, hg4, hf4, hinv4, hs4, cache4, flow4, hq4⟩ :=
            evaluate self3 lenv2 body1 _ heval G3 Δ3 τ' hinv3 cache3 hτ'
              (by rw [hf3.depth, hf1.depth]; exact hscτ' _ hbσ (hbaτ.push (hscb _ hbσ)))
              (huτ' _ (hf3.allows (holam _ (hf1.allows huo))))
              (by
                rw [hf3.termLocals]
                exact (hpath.here hinv3.current (hf3.allows (holam _ (hf1.allows huo)))).1.scoped
                  ((hinv1.termScopes.closures f _ hslot huf1).2))
          cases reval with
          | Err err =>
            cases Result.ok_injective hinner
            cases Result.ok_injective hstep
            cases Result.ok_injective h
            exact ⟨G4, Δ4, hg1.trans (hg2.trans (hg3.trans hg4 hs3) hs2) hs1,
              hf1.trans (hf3.trans hf4), hinv4,
              hs1.trans (hs2.trans (hs3.trans hs4)), cache4, flow1.trans (flow3.trans flow4), fun _ h => by cases h⟩
          | Ok val2 =>
            cases Result.ok_injective hinner
            cases Result.ok_injective hstep
            obtain ⟨c, hc, hscc, huc, hatc, dependencyC⟩ := hq4 val2 rfl
            have hp := hpath.here hinv3.current (hf3.allows (holam _ (hf1.allows huo)))
            apply finish self4 val2 next G4 Δ4 c
              (hg1.trans (hg2.trans (hg3.trans hg4 hs3) hs2) hs1)
              (hf1.trans (hf3.trans hf4)) hinv4 (hs1.trans (hs2.trans (hs3.trans hs4))) hc
              (fun k hk => hscc k (hscτ' k hk.1 (hk.2.push (hscb k hk.1))))
              (huc.trans hobody) cache4 (flow1.trans (flow3.trans flow4)) ?_
              (by have hh : next.val ≤ i1.val := hp.1.remaining_le; omega) h
            have htb := hatb1.grow (hg2.trans (hg3.trans hg4 hs3) hs2).locals
            have htp := dependency_lam_args_atOrigin_grow (hpath.restrict holam) hg4.locals
            have depB := (dependencyB.restrict hot).grow (hg2.trans (hg3.trans hg4 hs3) hs2).locals
            constructor
            · intro replay current permitted parameters scope
              obtain ⟨v, hv, hpref⟩ :=
                (htp replay current permitted (parameters.trans hf4.extends_.params)
                  (scope.trans hf4.scope)).1.prefix
                  ((hatc.restrict hobody) replay current permitted)
              rw [hminus]
              exact .next ht' (htb replay current permitted) (.beta hv) hpref
            · intro replay current permitted parameters scope root frameSupport captures function terms
              have checkedB := depB root replay current permitted frameSupport captures
                (terms term (List.mem_of_getElem? ht'))
              have bSupport := (supported_eval_parts checkedB.formSupport).2.2
              obtain ⟨_, closures, bodySupport⟩ := function.lam_parts
              have path := (htp replay current permitted (parameters.trans hf4.extends_.params)
                (scope.trans hf4.scope)).2 root frameSupport captures
                  (closures.capture_push bSupport) bodySupport terms
              have outputs := path.output_support matching termsWF (closures.capture_push bSupport) bodySupport
              have bodyChecked := (dependencyC.restrict hobody) root replay current permitted
                frameSupport outputs.1 outputs.2
              obtain ⟨v, checkedV, pref⟩ := path.prefix matching termsWF
                (closures.capture_push bSupport) bodySupport bodyChecked
              rw [hminus]
              exact .next ht' checkedB (scoped_beta function bSupport checkedV) pref
      | _ =>
        obtain ⟨⟨r, self2⟩, happ, hstep⟩ := bind_eq_ok hstep
        exact nonlam r self2 happ hstep
  · cases Result.ok_injective h
    have hi0 : i.val = 0 := by
      rename_i hi0
      simp only [gt_iff_lt, UScalar.lt_equiv] at hi0
      have h0 : (0#usize : Usize).val = 0 := rfl
      omega
    refine ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, cache, .refl _ _ _, fun r hr => ?_⟩
    cases hr
    exact ⟨a, ha, fun _ hk => hk.2, hof, fun _ _ _ _ _ => ⟨hi0 ▸ AppTermsD.done, fun _ _ _ _ _ => hi0 ▸ ScopedAppTermsD.done⟩⟩

/-- Argument paths use only their inspected source prefix. -/
theorem ScopedAppTermsD.args_congr {W frame capture args index fn result}
    (path : ScopedAppTermsD W source allowed frame capture args index fn result)
    {other : List U32} (same : ∀ j < index, other[j]? = args[j]?) :
    ScopedAppTermsD W source allowed frame capture other index fn result := by
  induction path with
  | done => exact .done
  | next found evaluated applied _ ih =>
    exact .next ((same _ (by omega)).trans found) evaluated applied
      (ih fun j bound => same j (by omega))

/-- Every peeled application component retains full source support. -/
theorem peeled_support {W root args head}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (path : Peeled W root args head) (support : Supported source allowed (.term root)) :
    Supported source allowed (.term head) ∧
      ∀ arg ∈ args, Supported source allowed (.term arg) := by
  induction path with
  | done => exact ⟨support, by simp⟩
  | next path stored ih =>
    refine ⟨supported_node_child matching termsWF stored (by simp [nodeChildren]) ih.1, ?_⟩
    intro arg member
    rcases List.mem_append.mp member with previous | last
    · exact ih.2 arg previous
    · obtain rfl := List.mem_singleton.mp last
      exact supported_node_child matching termsWF stored (by simp [nodeChildren]) ih.1

/-- Scoped head evaluation and the actual argument path reconstruct the original source evaluation. -/
theorem peeled_scoped_eval {W root args head frame capture fn result}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (path : Peeled W root args head)
    (captures : Supported source allowed (.capture capture))
    (support : Supported source allowed (.term root))
    (headCheck : ScopedDerives W source allowed frame (.eval capture head fn))
    (arguments : ScopedAppTermsD W source allowed frame capture args args.length fn result) :
    ScopedDerives W source allowed frame (.eval capture root result) := by
  induction path generalizing fn with
  | done => cases arguments; exact headCheck
  | @next args head fnTerm arg path stored ih =>
    simp only [List.length_append, List.length_singleton] at arguments
    cases arguments with
    | next found evaluated applied tail =>
      have indexed : (args ++ [arg])[args.length]? = some arg := by simp
      rw [indexed] at found
      cases found
      exact ih (scoped_eval_application stored captures (peeled_support matching termsWF path support).1
        headCheck evaluated applied) (tail.args_congr fun j bound => by
          simp [List.getElem?_append_left bound])

/-- Application entry retains its exact head and argument execution witnesses. -/
theorem eval_app_dependency_body {history W names fs}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs))
    (loop : DependencyAppLoopSemantics history W source names (Proof.Core.eval_app_loop fs)) :
    DependencyEvalSemantics history W source names (Proof.Core.eval_app (Proof.Core.body fs)) := by
  intro self env e out h G Δ σ hinv cache hσ hbσ huσ hterms
  dsimp only [Proof.Core.eval_app, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨head, args⟩, buf, spill⟩, hp, h⟩ := bind_eq_ok h
  have hpeel : Peeled W e args.val head :=
    peel_apps_spec (fun e n hn => hinv.world.terms view e n hv hn) rfl hp
  let o := G.termOrigin W Δ env e
  have huo : o.Allows Δ := LocalOrigin.join_allows huσ (termOrigin_allows _ _ _)
  have hohead : (G.termOrigin W Δ env head).Refines o :=
    LocalOrigin.Refines.join (LocalOrigin.Refines.join_left _ _)
      (termOrigin_refines huo (fun hf => Ghost.termOrigin_ne_independent (hpeel.free.1 hf)))
  obtain ⟨⟨r, self1⟩, heval, h⟩ := bind_eq_ok h
  obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, hq1⟩ :=
    evaluate self env head _ heval G Δ σ hinv cache hσ hbσ huσ (hpeel.scoped hterms).1
  cases r with
  | Err err =>
    cases Result.ok_injective h
    exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, fun _ h => by cases h⟩
  | Ok val =>
    obtain ⟨a, ha, hsca, hua, hata, depA⟩ := hq1 val rfl
    obtain ⟨s, hloop, h⟩ := bind_eq_ok h
    have hout : out = appLoopResult s := by
      cases s <;> exact (Result.ok_injective h).symm
    rw [hout]
    have huenv1 : G1.UsableEnv Δ1 env := by
      change (G1.handles.env env).Allows Δ1
      rw [hg1.envOrigin hσ]
      exact hf1.allows huσ
    have huval1 : G1.UsableVal Δ1 val := hua _ (hf1.allows (hohead _ huo))
    have hol : (appOrigin G1 W Δ1 env val args.val).Refines o := by
      apply LocalOrigin.Refines.join
      · rw [hg1.envOrigin hσ]; exact LocalOrigin.Refines.join_left _ _
      · apply LocalOrigin.Refines.join (hua.trans hohead)
        apply termsOrigin_refines (hf1.allows huo)
        intro term hm hfree
        exact Ghost.termOrigin_ne_independent (hpeel.free.2 term hm hfree)
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hs2, cache2, flow2, hq2⟩ :=
      loop self1 env e head args val (Slice.len args) s hloop G1 Δ1 σ a hinv1 cache1
        (hσ.mono hs1) ha (by rw [hf1.depth]; exact hbσ)
        (by rw [hf1.depth]; exact hsca _ hbσ) huenv1 huval1 (by simp [Slice.len])
        (by rw [hf1.termLocals]; exact (hpeel.scoped hterms).2)
    refine ⟨G2, Δ2, hg1.trans hg2 hs1, hf1.trans hf2, hinv2, hs1.trans hs2, cache2, flow1.trans flow2, fun v hv => ?_⟩
    obtain ⟨b, hb, hscb, hub, hatb⟩ := hq2 v hv
    refine ⟨b, hb, fun k hk => hscb k ⟨hk, hsca k hk⟩, hub.trans hol, ?_, ?_⟩
    · have hhead := (hata.restrict hohead).grow hg2.locals
      apply AtOrigin.evidence (Δ := Δ2) (f := .eval σ e b) ?_ trivial
      intro replay current permitted parameters scope
      exact hpeel.eval (hhead replay current permitted)
        ((hatb.restrict hol) replay current permitted parameters scope).1
    · have headDependency := (depA.restrict hohead).grow hg2.locals
      apply DependencyEvalEvidence.of_atOrigin (frame := Δ2)
      intro replay current permitted parameters scope root frameSupport captures terms
      obtain ⟨headSupport, argSupport⟩ := peeled_support matching termsWF hpeel terms
      have headChecked := headDependency root replay current permitted frameSupport captures headSupport
      have argsChecked := ((hatb.restrict hol) replay current permitted parameters scope).2
        root frameSupport captures (supported_eval_parts headChecked.formSupport).2.2 argSupport
      exact peeled_scoped_eval matching termsWF hpeel captures terms headChecked argsChecked

end Kernel.Proof.ModelConstruction
