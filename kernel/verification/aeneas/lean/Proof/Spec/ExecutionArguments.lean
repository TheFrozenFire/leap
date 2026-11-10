import Proof.Spec.ExecutionContracts
import Proof.Spec.ExecutionFrames
import Proof.Spec.ExecutionTerms
import Proof.Spec.ExecutionCodes
import Proof.Nbe.Evaluation

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

universe v
variable {V : Type v} {source : Reading V} {allowed : Name → Prop}

/-- Argument application retains the actual scoped evaluation and application at each step. -/
inductive ScopedAppTermsD (W : World) (source : Reading V) (allowed : Name → Prop)
    (frame : Ctx) (capture : CEnv) (args : List U32) : Nat → CVal → CVal → Prop where
  | done {fn} : ScopedAppTermsD W source allowed frame capture args 0 fn fn
  | next {index term arg fn applied result} : args[index]? = some term →
      ScopedDerives W source allowed frame (.eval capture term arg) →
      ScopedDerives W source allowed frame (.apply fn arg applied) →
      ScopedAppTermsD W source allowed frame capture args index applied result →
      ScopedAppTermsD W source allowed frame capture args (index + 1) fn result

/-- An optimized application prefix retains its exact intermediate values and remaining index. -/
inductive ScopedAppPrefixD (W : World) (source : Reading V) (allowed : Name → Prop)
    (frame : Ctx) (capture : CEnv) (args : List U32) : Nat → CVal → Nat → CVal → Prop where
  | done {index fn} : ScopedAppPrefixD W source allowed frame capture args index fn index fn
  | next {index term arg fn applied remaining result} : args[index]? = some term →
      ScopedDerives W source allowed frame (.eval capture term arg) →
      ScopedDerives W source allowed frame (.apply fn arg applied) →
      ScopedAppPrefixD W source allowed frame capture args index applied remaining result →
      ScopedAppPrefixD W source allowed frame capture args (index + 1) fn remaining result

/-- Lambda consumption records each actual argument evaluation and pushed capture. -/
inductive ScopedLamArgsD (W : World) (source : Reading V) (allowed : Name → Prop)
    (frame : Ctx) (capture : CEnv) (args : List U32) :
    CEnv → U32 → Nat → CEnv → U32 → Nat → Prop where
  | done {closure body index} :
      ScopedLamArgsD W source allowed frame capture args closure body index closure body index
  | next {closure body index domain nextBody term arg closure' body' remaining} :
      W.node body = some (.Lam domain nextBody) → args[index]? = some term →
      ScopedDerives W source allowed frame (.eval capture term arg) →
      ScopedLamArgsD W source allowed frame capture args (closure.push arg) nextBody index closure' body' remaining →
      ScopedLamArgsD W source allowed frame capture args closure body (index + 1) closure' body' remaining

/-- Forgetting argument support leaves the same ordinary application path. -/
theorem ScopedAppTermsD.forget {W frame capture args index fn result}
    (path : ScopedAppTermsD W source allowed frame capture args index fn result) :
    AppTermsD W frame capture args index fn result := by
  induction path with
  | done => exact .done
  | next found evaluated applied _ ih => exact .next found evaluated.forget applied.forget ih

/-- Forgetting prefix support retains every intermediate ordinary application. -/
theorem ScopedAppPrefixD.forget {W frame capture args index fn remaining result}
    (path : ScopedAppPrefixD W source allowed frame capture args index fn remaining result) :
    AppPrefixD W frame capture args index fn remaining result := by
  induction path with
  | done => exact .done
  | next found evaluated applied _ ih => exact .next found evaluated.forget applied.forget ih

/-- Forgetting consumption support leaves the original lambda-argument path. -/
theorem ScopedLamArgsD.forget {W frame capture args closure body index closure' body' remaining}
    (path : ScopedLamArgsD W source allowed frame capture args closure body index closure' body' remaining) :
    LamArgsD W frame capture args closure body index closure' body' remaining := by
  induction path with
  | done => exact .done
  | next stored found evaluated _ ih => exact .next stored found evaluated.forget ih

/-- Scoped remaining applications replay when the current local table grows. -/
theorem ScopedAppTermsD.locals_mono {W frame later capture args index fn result}
    (path : ScopedAppTermsD W source allowed frame capture args index fn result)
    (growth : FrameExtends frame later) (support : Supported source allowed (.frame later)) :
    ScopedAppTermsD W source allowed later capture args index fn result := by
  induction path with
  | done => exact .done
  | next found evaluated applied _ ih =>
    exact .next found (evaluated.locals_mono growth support) (applied.locals_mono growth support) ih

/-- Scoped application prefixes replay in a supported larger frame. -/
theorem ScopedAppPrefixD.locals_mono {W frame later capture args index fn remaining result}
    (path : ScopedAppPrefixD W source allowed frame capture args index fn remaining result)
    (growth : FrameExtends frame later) (support : Supported source allowed (.frame later)) :
    ScopedAppPrefixD W source allowed later capture args index fn remaining result := by
  induction path with
  | done => exact .done
  | next found evaluated applied _ ih =>
    exact .next found (evaluated.locals_mono growth support) (applied.locals_mono growth support) ih

/-- Lambda-argument paths retain support in a larger supported local frame. -/
theorem ScopedLamArgsD.locals_mono {W frame later capture args closure body index closure' body' remaining}
    (path : ScopedLamArgsD W source allowed frame capture args closure body index closure' body' remaining)
    (growth : FrameExtends frame later) (support : Supported source allowed (.frame later)) :
    ScopedLamArgsD W source allowed later capture args closure body index closure' body' remaining := by
  induction path with
  | done => exact .done
  | next stored found evaluated _ ih => exact .next stored found (evaluated.locals_mono growth support) ih

/-- A scoped prefix composes with the actual remaining applications. -/
theorem ScopedAppPrefixD.finish {W frame capture args index fn remaining applied result}
    (path : ScopedAppPrefixD W source allowed frame capture args index fn remaining applied)
    (tail : ScopedAppTermsD W source allowed frame capture args remaining applied result) :
    ScopedAppTermsD W source allowed frame capture args index fn result := by
  induction path with
  | done => exact tail
  | next found evaluated applied _ ih => exact .next found evaluated applied (ih tail)

/-- Consumed lambdas reconstruct scoped beta applications with the original capture,
all domain syntax and the same argument values. -/
theorem ScopedLamArgsD.prefix {W frame capture args closure body index closure' body' remaining}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (path : ScopedLamArgsD W source allowed frame capture args closure body index closure' body' remaining) :
    ∀ {result}, Supported source allowed (.capture closure) → Supported source allowed (.term body) →
      ScopedDerives W source allowed frame (.eval closure' body' result) →
      ∃ fn, ScopedDerives W source allowed frame (.eval closure body fn) ∧
        ScopedAppPrefixD W source allowed frame capture args index fn remaining result := by
  induction path with
  | done => intro result _ _ evaluated; exact ⟨result, evaluated, .done⟩
  | @next closure body index domain nextBody term arg closure' body' remaining stored found evaluated _ ih =>
    intro result captures sourceSupport tail
    have argSupport := (supported_eval_parts evaluated.formSupport).2.2
    have bodySupport := supported_node_child matching termsWF stored (child := nextBody)
      (by simp [nodeChildren]) sourceSupport
    obtain ⟨fn, bodyEval, applications⟩ := ih (captures.capture_push argSupport) bodySupport tail
    obtain ⟨expression, reading⟩ := world_term_reading matching termsWF stored
    have lambda := scoped_lam_of_restriction matching stored reading tail.frameSupport captures sourceSupport
      ⟨rfl, fun _ _ cell => cell⟩ (Agree.refl _ _ _)
    have lambdaSupport := (supported_eval_parts lambda.formSupport).2.2
    exact ⟨_, lambda, .next found evaluated (scoped_beta lambdaSupport argSupport bodyEval) applications⟩

/-- Consumed arguments retain ordinary evidence and a scoped replay transformer
for every root, using the same returned capture and body. -/
def DependencyLamArgsOut (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (capture initial : CEnv) (origin : LocalOrigin) (args : List U32) (body : U32) (index : Nat)
    (frame : Ctx) (ghost : Ghost) (store : Rd) (out : nbe.EnvId × U32 × Usize) : Prop :=
  ∃ final, EnvRep store out.1 final ∧
    (∀ k, capture.Below k → initial.Below k → final.Below k) ∧
    UsableBy origin (ghost.handles.env out.1) ∧
    AtOrigin ghost origin frame (fun replay =>
      LamArgsD W replay capture args initial body index final out.2.1 out.2.2.val ∧
      ∀ root,
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.frame replay) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture capture) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.capture initial) →
        Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n) (.term body) →
        (∀ term ∈ args, Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
          (.term term)) →
        ScopedLamArgsD W source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
          replay capture args initial body index final out.2.1 out.2.2.val)

/-- The argument-consumption loop's recursive companion contract includes
memo provenance and support flow on Rust errors and exact consumption on success. -/
def DependencyLamArgsSemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (consume : Slice U32 → nbe.Engine → nbe.EnvId → Usize → nbe.EnvId → U32 →
      Result (core.result.Result (nbe.EnvId × U32 × Usize) nbe.Failure × nbe.Engine)) : Prop :=
  ∀ args self env index lenv body out, consume args self env index lenv body = ok out →
    ∀ ghost frame capture closure, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      EnvRep (Rd.ofEngine names self) env capture → EnvRep (Rd.ofEngine names self) lenv closure →
      capture.Below frame.depth → closure.Below frame.depth →
      ghost.UsableEnv frame env → ghost.UsableEnv frame lenv → index.val ≤ args.val.length →
      TermScoped W frame.termLocals.length body →
      (∀ term ∈ args.val, TermScoped W frame.termLocals.length term) →
      DependencyEnginePost history W source names ghost frame self out
        (DependencyLamArgsOut history W source capture closure
          (lamArgsOrigin ghost W frame env lenv args.val body) args.val body index.val)

/-- The optimized lambda loop composes recursive provenance on its actual argument
values and captures, retaining support through every consumed binder and error return. -/
theorem eval_lam_args_loop_dependency_body {history W names fs}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs))
    (loop : DependencyLamArgsSemantics history W source names (Proof.Core.eval_lam_args_loop fs)) :
    DependencyLamArgsSemantics history W source names (Proof.Core.eval_lam_args_loop (Proof.Core.body fs)) := by
  intro args self env i lenv body out h G Δ σ τ hinv cache hσ hτ hbσ hbτ huσ huτ hi hbody hargs
  have huo := lamArgsOrigin_allows (W := W) (args := args.val) (body := body) huσ huτ
  have hoτ : (G.handles.env lenv).Refines (lamArgsOrigin G W Δ env lenv args.val body) :=
    (LocalOrigin.Refines.join_left _ _).trans
      (LocalOrigin.Refines.join_right huσ
        (LocalOrigin.join_allows huτ (termsOrigin_allows _ _ _)))
  have hdone : DependencyEnginePost history W source names G Δ self (.Ok (lenv, body, i), self)
      (DependencyLamArgsOut history W source σ τ (lamArgsOrigin G W Δ env lenv args.val body) args.val body i.val) := by
    refine ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, cache, .refl _ _ _, fun r hr => ?_⟩
    cases hr
    exact ⟨τ, hτ, fun _ _ ht => ht, hoτ, fun _ _ _ _ _ => ⟨.done, fun _ _ _ _ _ _ => .done⟩⟩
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
      obtain ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, hq1⟩ :=
        evaluate self env term _ he G Δ σ hinv cache hσ hbσ huσ
          (hargs term (List.mem_of_getElem? ht'))
      cases r with
      | Err err =>
        cases Result.ok_injective h
        exact ⟨G1, Δ1, hg1, hf1, hinv1, hs1, cache1, flow1, fun _ h => by cases h⟩
      | Ok val =>
        obtain ⟨a, ha, hsc, huse, hat, hatDep⟩ := hq1 val rfl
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
        obtain ⟨G3, Δ3, hg3, hf3, hinv3, hs3, cache3, flow3, hq3⟩ :=
          loop args _ env i1 lenv1 b out h G2 Δ1 σ (τ.push a) hinv2
            (cache1.mono hs2.toStoreExtends hg2 rfl)
            (hσ.mono (hs1.trans hs2)) hr2 (by rw [hf1.depth]; exact hbσ)
            (by rw [hf1.depth]; exact hbτ.push (hsc _ hbσ)) huenv2 hulenv2 (by omega)
            (by rw [hf1.termLocals]; exact hbody.sub hW (by simp [nodeChildren]))
            (by rw [hf1.termLocals]; exact hargs)
        refine ⟨G3, Δ3, hg1.trans (hg2.trans hg3 hs2) hs1, hf1.trans hf3,
          hinv3, hs1.trans (hs2.trans hs3), cache3, flow1.trans flow3, fun result hresult => ?_⟩
        obtain ⟨τ', hτ', hsc', huse', hpath⟩ := hq3 result hresult
        refine ⟨τ', hτ', fun k hσ hτ => hsc' k hσ (hτ.push (hsc k hσ)), huse'.trans ho2, ?_⟩
        have hat1 := (hat.restrict hoEval).grow (hg2.trans hg3 hs2).locals
        have dependency := (hatDep.restrict hoEval).grow (hg2.trans hg3 hs2).locals
        intro replay current permitted parameters scope
        rw [hminus]
        obtain ⟨path, scopedPath⟩ := (hpath.restrict ho2) replay current permitted parameters scope
        refine ⟨.next hW ht' (hat1 replay current permitted) path, ?_⟩
        intro root frameSupport captureSupport closureSupport bodySupport argumentSupport
        have checked := dependency root replay current permitted frameSupport captureSupport
          (argumentSupport term hmem)
        have argumentValueSupport := (supported_eval_parts checked.formSupport).2.2
        have childSupport := supported_node_child matching termsWF hW (child := b)
          (by simp [nodeChildren]) bodySupport
        exact .next hW ht' checked (scopedPath root frameSupport captureSupport
          (closureSupport.capture_push argumentValueSupport) childSupport argumentSupport)
    | _ => cases Result.ok_injective h; exact hdone
  · cases Result.ok_injective h
    exact hdone

/-- Every consumed binder preserves support of its resulting capture and body. -/
theorem ScopedLamArgsD.output_support {W frame capture args closure body index closure' body' remaining}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (path : ScopedLamArgsD W source allowed frame capture args closure body index closure' body' remaining) :
    Supported source allowed (.capture closure) → Supported source allowed (.term body) →
      Supported source allowed (.capture closure') ∧ Supported source allowed (.term body') := by
  induction path with
  | done => intro captures terms; exact ⟨captures, terms⟩
  | next stored found evaluated _ ih =>
    intro captures terms
    exact ih (captures.capture_push (supported_eval_parts evaluated.formSupport).2.2)
      (supported_node_child matching termsWF stored (by simp [nodeChildren]) terms)

/-- The lambda-argument entry point delegates to the same companion loop contract. -/
theorem eval_lam_args_dependency_body {history W names fs}
    (loop : DependencyLamArgsSemantics history W source names (Proof.Core.eval_lam_args_loop fs)) :
    DependencyLamArgsSemantics history W source names
      (fun args self env index lenv body =>
        Proof.Core.eval_lam_args (Proof.Core.body fs) self env args index lenv body) := by
  intro args self env index lenv body out called
  exact loop args self env index lenv body out called

end Kernel.Proof.ModelConstruction
