import Proof.Spec.ExecutionArguments
import Proof.Spec.ExecutionApply
import Proof.Nbe.EnterFootprintBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint
namespace Kernel.Proof.ModelConstruction
open Nbe
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
universe v
variable {V : Type v} {source : Reading V} {allowed : Name → Prop}

/-- A value-elimination judgment retains its source, complete elimination
list and result, including every projection owner. -/
theorem supported_apply_elims {fn eliminations result}
    (functionSupport : Supported source allowed (.value fn))
    (argumentSupport : ∀ elimination ∈ eliminations, Supported source allowed (.elim elimination))
    (resultSupport : Supported source allowed (.value result)) :
    Supported source allowed (.form (.applyElims fn eliminations result)) := by
  apply supported_form
  intro child member
  simp only [formSubjects, List.mem_append, List.mem_singleton, List.mem_map] at member
  rcases member with (rfl | ⟨elimination, member, rfl⟩) | rfl
  · exact functionSupport
  · exact argumentSupport elimination member
  · exact resultSupport

/-- A supported value argument supplies its application elimination. -/
theorem Supported.app_elimination {argument}
    (support : Supported source allowed (.value argument)) :
    Supported source allowed (.elim (.app argument)) := by
  intro n use
  cases use with
  | child member used =>
    simp only [subjectChildren, List.mem_singleton] at member
    subst_vars
    exact support n used

/-- A list of supported arguments supplies the complete application spine. -/
theorem supported_app_elims {arguments : List CVal}
    (support : ∀ argument ∈ arguments, Supported source allowed (.value argument)) :
    ∀ elimination ∈ appElims arguments, Supported source allowed (.elim elimination) := by
  intro elimination member
  change _ ∈ arguments.map CElim.app at member
  obtain ⟨argument, inArguments, rfl⟩ := List.mem_map.mp member
  exact (support argument inArguments).app_elimination

/-- Consecutive lambda entry keeps the actual captured cells and suspended
body supported by its initial syntax and value arguments. -/
theorem EnterArgs.dependency_support {W arguments capture body index capture' body' remaining}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (path : EnterArgs W arguments capture body index capture' body' remaining)
    (captures : Supported source allowed (.capture capture))
    (terms : Supported source allowed (.term body))
    (argumentsSupport : ∀ argument ∈ arguments, Supported source allowed (.value argument)) :
    Supported source allowed (.capture capture') ∧ Supported source allowed (.term body') := by
  induction path with
  | done => exact ⟨captures, terms⟩
  | next stored found path ih =>
    exact ih (captures.capture_push (argumentsSupport _ (List.mem_of_getElem? found)))
      (supported_node_child matching termsWF stored (by simp [nodeChildren]) terms)

/-- A value-application prefix records scoped checks at every actual
intermediate function, retaining the forward argument indices. -/
inductive ScopedValuesPrefix (W : World) (source : Reading V) (allowed : Name → Prop)
    (frame : Ctx) (arguments : List CVal) : Nat → CVal → Nat → CVal → Prop where
  | done {index fn} : ScopedValuesPrefix W source allowed frame arguments index fn index fn
  | next {index argument fn applied remaining result} : arguments[index]? = some argument →
      ScopedDerives W source allowed frame (.apply fn argument applied) →
      ScopedValuesPrefix W source allowed frame arguments (index + 1) applied remaining result →
      ScopedValuesPrefix W source allowed frame arguments index fn remaining result

/-- Forgetting prefix provenance keeps the same ordinary values and indices. -/
theorem ScopedValuesPrefix.forget {W frame arguments index fn remaining result}
    (path : ScopedValuesPrefix W source allowed frame arguments index fn remaining result) :
    ValuesPrefix W frame arguments index fn remaining result := by
  induction path with
  | done => exact .done
  | next found checked tail ih => exact .next found checked.forget ih

/-- Prefix replay preserves every check under supported local-table growth. -/
theorem ScopedValuesPrefix.locals_mono {W frame later arguments index fn remaining result}
    (path : ScopedValuesPrefix W source allowed frame arguments index fn remaining result)
    (growth : FrameExtends frame later) (support : Supported source allowed (.frame later)) :
    ScopedValuesPrefix W source allowed later arguments index fn remaining result := by
  induction path with
  | done => exact .done
  | next found checked tail ih => exact .next found (checked.locals_mono growth support) ih

/-- Each prefix's result is supported by its actual last application. -/
theorem ScopedValuesPrefix.result_support {W frame arguments index fn remaining result}
    (path : ScopedValuesPrefix W source allowed frame arguments index fn remaining result) :
    Supported source allowed (.value fn) → Supported source allowed (.value result) := by
  induction path with
  | done => exact id
  | next found checked tail ih =>
    intro _
    exact ih (checked.formSupport.child (by simp [subjectChildren, formSubjects]))

/-- Prefix completion reconstructs the original application elimination
list, with all discarded arguments retained in structural support. -/
theorem ScopedValuesPrefix.finish {W frame arguments index fn remaining applied result}
    (path : ScopedValuesPrefix W source allowed frame arguments index fn remaining applied)
    (functionSupport : Supported source allowed (.value fn))
    (argumentsSupport : ∀ argument ∈ arguments, Supported source allowed (.value argument))
    (tail : ScopedDerives W source allowed frame (.applyElims applied (appElims (arguments.drop remaining)) result)) :
    ScopedDerives W source allowed frame (.applyElims fn (appElims (arguments.drop index)) result) := by
  induction path with
  | done => exact tail
  | @next index argument fn applied remaining result' found checked path ih =>
    rw [drop_of_getElem? found]
    have appliedSupport : Supported source allowed (.value applied) :=
      checked.formSupport.child (by simp [subjectChildren, formSubjects])
    have rest := ih appliedSupport tail
    apply ScopedDerives.elimsApp checked rest tail.frameSupport
    have support : ∀ argument ∈ arguments.drop index, Supported source allowed (.value argument) :=
      fun argument member => argumentsSupport argument (List.mem_of_mem_drop member)
    have outputSupport : Supported source allowed (.value result) :=
      tail.formSupport.child (by simp [subjectChildren, formSubjects])
    simpa only [drop_of_getElem? found, appElims, List.map_cons] using
      supported_apply_elims functionSupport (supported_app_elims support) outputSupport

/-- Actual lambda-entry paths reconstruct scoped beta applications at the
same intermediate functions, captures and argument indices. -/
theorem EnterArgs.dependency_prefix {W arguments capture body index capture' body' remaining}
    (matching : ReadingMatches W source) (termsWF : Terms.TermsWF source.t source.env source.locals)
    (path : EnterArgs W arguments capture body index capture' body' remaining)
    (captures : Supported source allowed (.capture capture))
    (terms : Supported source allowed (.term body))
    (argumentsSupport : ∀ argument ∈ arguments, Supported source allowed (.value argument))
    {frame result}
    (checked : ScopedDerives W source allowed frame (.eval capture' body' result)) :
    ∃ fn, ScopedDerives W source allowed frame (.eval capture body fn) ∧
      ScopedValuesPrefix W source allowed frame arguments index fn remaining result := by
  induction path with
  | done => exact ⟨result, checked, .done⟩
  | @next capture body index domain nextBody argument capture' body' remaining stored found path ih =>
    have argumentSupport := argumentsSupport _ (List.mem_of_getElem? found)
    have bodySupport := supported_node_child (child := nextBody) matching termsWF stored (by simp [nodeChildren]) terms
    obtain ⟨fn, evaluated, applications⟩ := ih (captures.capture_push argumentSupport) bodySupport checked
    obtain ⟨expression, reading⟩ := world_term_reading matching termsWF stored
    have domainSupport := supported_node_child (child := domain) matching termsWF stored (by simp [nodeChildren]) terms
    have lambdaSupport := supported_lam domainSupport captures bodySupport
    refine ⟨_, scoped_lam_of_restriction matching stored reading checked.frameSupport captures terms
      ⟨rfl, fun _ _ cell => cell⟩ (Agree.refl _ _ _), .next found ?_ applications⟩
    exact scoped_beta lambdaSupport argumentSupport evaluated

/-- Environment extension preserves both companion-proof tables. -/
theorem extend_support_tables {self self' : nbe.Engine} {parent value env}
    (h : nbe.Engine.extend self parent value = ok (env, self')) :
    (self'.s.eval, self'.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.extend at h
  obtain ⟨key, hk, h⟩ := bind_eq_ok h
  obtain ⟨⟨p, t⟩, hp, h⟩ := bind_eq_ok h
  cases p with
  | Found old => cases Result.ok_injective h; rfl
  | Vacant slot =>
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨p1, hp1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    obtain ⟨envs, henvs, h⟩ := bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- Lambda-entry loops retain evaluation and local-identity entries. -/
theorem enter_lams_loop_support_tables (args : Slice nbe.V) (env1 : nbe.EnvId) (v : nbe.V) :
    ∀ self body i env2 out,
    nbe.Engine.enter_lams_loop args self env1 body i env2 v = ok out →
    (out.1.s.eval, out.1.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  partial_induct nbe.Engine.enter_lams_loop
  intro loop ih self body i env2 out h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨view, hv, hs⟩ := bind_eq_ok hs
    obtain ⟨node, hn, hs⟩ := bind_eq_ok hs
    cases node with
    | Lam d b =>
      obtain ⟨arg, ha, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨env3, self1⟩, hext, hs⟩ := bind_eq_ok hs
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      exact (ih self1 b i1 env3 out h).trans (extend_support_tables hext)
    | _ => cases Result.ok_injective hs; cases Result.ok_injective h; rfl
  · cases Result.ok_injective hs; cases Result.ok_injective h; rfl

/-- Lambda entry retains the evaluation and local-identity tables. -/
theorem enter_lams_support_tables {args : Slice nbe.V} {self : nbe.Engine} {env body i out}
    (h : nbe.Engine.enter_lams self env body args i = ok out) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.enter_lams at h
  obtain ⟨arg, ha, h⟩ := bind_eq_ok h
  obtain ⟨⟨env1, self1⟩, hext, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨⟨self2, body2, i2, env2⟩, hloop, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact (enter_lams_loop_support_tables args env arg self1 body i1 env1 _ hloop).trans (extend_support_tables hext)


end Kernel.Proof.ModelConstruction
