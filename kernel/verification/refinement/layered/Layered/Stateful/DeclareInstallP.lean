import LeapRefinement.Transfer.Twin.EnvInstallM4
import LeapRefinement.Transfer.Twin.InputDependencies
import LeapRefinement.Transfer.Twin.ParseInstallM4
import Layered.Check.ModuleDeclareFacts
import Layered.Nbe.AllocationBE
import Layered.Stateful.DeclareP
import Layered.Stateful.IdenticalP
import LeapRefinement.Transfer.Twin.DeclarationM4
import Layered.Stateful.DeclareChecksP
import Layered.Stateful.DeclareScopeP
import Layered.Stateful.DeclareValidationP
import Layered.Stateful.Inductive
import Layered.Stateful.EvalPollSimRun
import Layered.Stateful.WorkerPhysWiringP
import Layered.Stateful.EvalPollSimEntry
import Layered.Stateful.EvalPollSimTermFrame

/-! Lower single constant declarations to the installation body, and replay quotient declarations, on a legal reply
cursor. -/

namespace Layered.Stateful

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Layered.Sim Layered.Session Layered.Check

private abbrev DeclareResult := core.result.Result Unit (error_ast.Error error.Diagnostic)

private def IsSingleConstant : declaration.Declaration → Prop
  | .Axiom .. | .Definition .. | .Theorem .. | .Opaque .. => True
  | _ => False

private def LoweredConstant (s s' : parse.Input) (raw : declaration.Declaration)
    (q : Cursor pureSignature) (result : DeclareResult) : Prop :=
  (∃ err, result = .Err err ∧ s' = s) ∨
    ∃ (d : Model.Decl) (row : env.Decl) (val : Option U32) (isThm fp : Bool)
      (pre q₁ : Cursor pureSignature),
      DenotesDeclaration s raw d ∧ DenotesInstallInput s row val isThm d ∧
      (fp = true → isThm = true) ∧ (∀ np trees, d ≠ .inductive np trees) ∧
      (∀ sig qk, d ≠ .quotient sig qk) ∧ q = pre ++ q₁ ∧
      bodyAt (Twin.Body.Kernel.parse.Input.install s row val isThm fp) q₁ = .ok (result, s')

private theorem LoweredConstant.refused {s s' : parse.Input} {raw : declaration.Declaration}
    {q : Cursor pureSignature} {result : DeclareResult}
    {err : error_ast.Error error.Diagnostic} {rest tail : Cursor pureSignature}
    (run : (Body.lift (σ := pureSignature) (.ok ((.Err err : DeclareResult), s))).eval
      (Body.lift (.ok ((.Err err : DeclareResult), s))).entry rest = .ok ((result, s'), tail)) :
    LoweredConstant s s' raw q result := by
  obtain ⟨eq, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  exact .inl ⟨err, rfl, rfl⟩

private theorem declare_constant_lowerP {s s' : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    (hrep : Rep s k g ctr) (single : IsSingleConstant raw)
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q = .ok (result, s')) :
    LoweredConstant s s' raw q result := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, mid, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  have phys := hrep.2.2.1.core
  have wf := phys.terms.store.terms.store
  obtain ⟨pre, hPre⟩ := body_prefix _ _ duplicate
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := allReplies_suffix (hPre ▸ hq)
  cases raw with
  | Axiom sig flag =>
    obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
    have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
      wf.wide_masks.base wf.free_bounds.base legalMid lower
    cases lowered with
    | Err _ => exact LoweredConstant.refused afterLower
    | Ok row =>
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes phys sourceLower
      obtain ⟨front, hFront⟩ := body_prefix _ _ lower
      dsimp only at afterLower
      rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
      exact .inr ⟨.axiom signature flag, row, none, false, false, pre ++ front, q₁, ⟨rawSig, rfl⟩,
        ⟨rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
        by simp, by simp, by simp, by rw [hPre, hFront, List.append_assoc], bodyAt_of afterLower⟩
  | Definition sig value hints safety =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok unit =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨unsafeFlag, raised, run⟩ := body_bind_lift_ok run
      obtain ⟨partialFlag, partialRun, run⟩ := body_bind_lift_ok run
      have u : unsafeFlag = (safetyOfRaw safety == .unsafe) := by
        cases safety <;> exact (Result.ok_injective raised).symm
      have p : partialFlag = (safetyOfRaw safety == .partial) := by
        cases safety <;> exact (Result.ok_injective partialRun).symm
      subst unsafeFlag partialFlag
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
        wf.wide_masks.base wf.free_bounds.base legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
        exact .inr ⟨.definition signature body (hintsOfRaw hints) (safetyOfRaw safety),
          row, some value, false, false, pre ++ checkedPrefix ++ lowerPrefix, q₁,
          ⟨rawSig, bodyRead, rfl, rfl⟩,
          ⟨value, hints, rowSig, nodup, bodyRead, rfl, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Theorem sig value =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok unit =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
        wf.wide_masks.base wf.free_bounds.base legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.typed_theorem.eq_body] at afterLower
        exact .inr ⟨.theorem signature body, row, some value, true, true,
          pre ++ checkedPrefix ++ lowerPrefix, q₁, ⟨rawSig, bodyRead⟩,
          ⟨value, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Opaque sig value flag =>
    obtain ⟨checked, midValue, valid, run⟩ := body_bind_ok run
    have sourceValue := declaration.Input.valid_expr_src wf legalMid valid
    cases checked with
    | Err _ => exact LoweredConstant.refused run
    | Ok unit =>
      have ⟨body, bodyRead⟩ := valid_expr_denotes phys sourceValue
      obtain ⟨checkedPrefix, hChecked⟩ := body_prefix _ _ valid
      have legalValue := allReplies_suffix (hChecked ▸ legalMid)
      obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
      have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
        wf.wide_masks.base wf.free_bounds.base legalValue lower
      cases lowered with
      | Err _ => exact LoweredConstant.refused afterLower
      | Ok row =>
        obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
          into_decl_denotes phys sourceLower
        obtain ⟨lowerPrefix, hLower⟩ := body_prefix _ _ lower
        dsimp only at afterLower
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at afterLower
        exact .inr ⟨.opaque signature body flag, row, some value, false, false,
          pre ++ checkedPrefix ++ lowerPrefix, q₁, ⟨rawSig, bodyRead, rfl⟩,
          ⟨value, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩,
          by simp, by simp, by simp, by rw [hPre, hChecked, hLower]; simp only [List.append_assoc],
          bodyAt_of afterLower⟩
  | Inductive _ | Quotient _ _ | MutualDefinitions _ _ => exact single.elim

set_option maxHeartbeats 1000000 in
/-- A deferred install queues the job with the limits returned by the host. -/
theorem deferred_install_queueP {after s' : parse.Input}
    {row : alloc.sync.Arc env.Decl} {value : Option U32} {isThm : Bool}
    {ctx : alloc.sync.Arc synthetic.Context} {result : DeclareResult} {q : Cursor pureSignature}
    (run : bodyAt ((Body.read (σ := pureSignature) .limitsDeclaring ()).bind fun limits =>
      Body.lift (do
        let jobs ← alloc.vec.Vec.push after.jobs
          ({ decl := row, value, «theorem» := isThm, limits, context := ctx } : parse.Job)
        let count ← lift (Usize.wrapping_add after.count 1#usize)
        Result.ok ((.Ok () : DeclareResult), { after with jobs, count }))) q = Result.ok (result, s')) :
    result = .Ok () ∧
    ∃ limits,
      s'.jobs.val = after.jobs.val ++
        [⟨row, value, isThm, limits, ctx⟩] ∧ s' = { after with count := s'.count, jobs := s'.jobs } := by
  obtain ⟨_, run⟩ := of_bodyAt run
  obtain ⟨limits, _, _, run⟩ := body_bind_ok run
  have source := (body_lift_ok run).1
  obtain ⟨_, append, source⟩ := bind_eq_ok source
  obtain ⟨_, _, source⟩ := bind_eq_ok source
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective source).symm
  exact ⟨rfl, limits, Layered.Nbe.vec_push_eq append, rfl⟩

private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

private def InstallPassP (s s' : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (row : env.Decl) (value : Option U32) (isThm fp : Bool) (result : Verdict) : Prop :=
  (∀ err, result = .Err err → IndFailCore s k g ctr s') ∧
  (result = .Ok () →
    ((row.unsafe_ = true ∨ row.partial = true) →
      ImmediateInstallPass (s := s) (s' := s') (k := k) (g := g) (ctr := ctr) row value isThm) ∧
    ((row.unsafe_ = false ∧ row.partial = false) →
      DeferredInstallPass (s := s) (s' := s') (k := k) (g := g) (ctr := ctr) row value isThm fp))

private theorem InstallPassP.refused {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {row : env.Decl} {value : Option U32} {isThm fp : Bool} {result : Verdict}
    {err : error_ast.Error error.Diagnostic} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr)
    (run : (Body.lift (σ := pureSignature) (Result.ok ((.Err err : Verdict), s))).eval
      (Body.lift (Result.ok ((.Err err : Verdict), s))).entry q = Result.ok ((result, s'), rest)) :
    InstallPassP s s' k g ctr row value isThm fp result := by
  obtain ⟨eq, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
  exact ⟨fun _ _ => IndFailCore.of_rep hrep, fun impossible => by cases impossible⟩

private theorem sameInstallArenas {s s' : parse.Input}
    (terms : s'.t = s.t) (environment : s'.env = s.env) : ArenasExtend s s' := by
  unfold ArenasExtend
  rw [terms, environment]
  exact ArenasExtend.refl s

private structure InstallPrefix (s a : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop where
  rep : Rep a k g ctr
  terms : a.t = s.t
  environment : a.env = s.env
  views : a.views = s.views

private theorem InstallPrefix.extend {s a b : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : InstallPrefix s a k g ctr) (step : InstallPrefix a b k g ctr) :
    InstallPrefix s b k g ctr :=
  ⟨step.rep, step.terms.trans h.terms, step.environment.trans h.environment, step.views.trans h.views⟩

private theorem InstallPrefix.of_repStep {s a b : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : InstallPrefix s a k g ctr) (step : RepStep a b) :
    InstallPrefix s b k g ctr :=
  h.extend ⟨h.rep.of_repStep step, step.fields.t, step.fields.env, step.fields.views⟩

private theorem InstallPrefix.growth {s a : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : InstallPrefix s a k g ctr) : ArenasExtend s a :=
  sameInstallArenas h.terms h.environment

private theorem InstallPrefix.root {s a : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {self root : U32} (h : InstallPrefix s a k g ctr) (rootValid : RootOK a self root) : RootOK s self root := by
  refine ⟨fun n reach => ?_, fun nm literal => h.environment ▸ rootValid.2 nm (h.terms.symm ▸ literal)⟩
  rcases rootValid.1 n (h.terms.symm ▸ reach) with declared | selfName
  · exact .inl ((declared_congr (inp := s) (inp' := a) h.views h.environment).mp declared)
  · exact .inr selfName

private theorem nodeBelow_consP {cells : Nat → Option expr_ast.Node}
    {a b c : U32} {nd : expr_ast.Node}
    (ha : cells a.val = some nd) (hb : b ∈ nodeChildren nd) (hbc : NodeBelow cells b c) :
    NodeBelow cells a c := by
  induction hbc with
  | root => exact .child .root ha hb
  | child _ hc hd ih => exact .child ih hc hd

private theorem denotesTerm_hasStr_nodeBelow {s : parse.Input} {e : U32} {tm : Model.Term}
    (hden : DenotesTerm s e tm) (hstr : Model.TermHasStrTree tm) :
    ∃ u x, NodeBelow (termCell s.t.scope) e u ∧ termCell s.t.scope u.val = some (.Str x) := by
  induction hden with
  | strLit hc => exact ⟨_, _, .root, hc⟩
  | app hc hf ha ihf iha =>
    rcases hstr with h1 | h2
    · obtain ⟨u, x, hnb, hu⟩ := ihf h1
      exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := iha h2
      exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
  | lam hc hf ha ihf iha | pi hc hf ha ihf iha =>
    rcases hstr with h1 | h2
    · obtain ⟨u, x, hnb, hu⟩ := ihf h1
      exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := iha h2
      exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
  | letE hc ht hv hb iht ihv ihb =>
    rcases hstr with h1 | h2 | h3
    · obtain ⟨u, x, hnb, hu⟩ := iht h1
      exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := ihv h2
      exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := ihb h3
      exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
  | proj hc _ hs ihs =>
    obtain ⟨u, x, hnb, hu⟩ := ihs hstr
    exact ⟨u, x, nodeBelow_consP hc (by simp [nodeChildren]) hnb, hu⟩
  | bound _ | free _ | sort _ _ | const _ _ _ | natLit _ => cases hstr

private def MentionsInstalled (s : parse.Input) (e : U32) (k : Model.K) : Prop :=
  ∀ tm, DenotesTerm s e tm →
    (∀ nm ∈ tm.mentions, ∃ row ∈ Model.allRows k.entries, row.name = nm) ∧
    (Model.TermHasStrTree tm → StringPackageAdmitted s)

private theorem install_dependenciesP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e self : U32} {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (hden : ∃ tm, DenotesTerm s e tm)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_dependencies s e).eval
      (Twin.Body.Kernel.parse.Input.check_dependencies s e).entry q = Result.ok ((r, s'), rest)) :
    ArenasExtend s s' ∧
    (r = .Ok () → MentionsInstalled s e k ∧ RootOK s self e ∧ InstallPrefix s s' k g ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  have store := phys.terms.store.terms.store
  have call : s.check_dependencies e = Result.ok (r, s') := by
    refine parse.Input.check_dependencies_src store.packed store.extra store.level_args
      phys.terms.levels.mem phys.keys.tables.1 ?_ ?_ ?_ ?_ legal run
    · intro fm flat
      change s.env.name_map.flat = some fm at flat
      rw [names] at flat
      cases flat
    · intro fm flat
      change s.env.decls.flat = some fm at flat
      rw [decls] at flat
      cases flat
    · intro len lenEq nonzero
      exact False.elim (nonzero (Result.ok_injective (lenEq.symm.trans views.localMap.1)))
    · intro current active
      rw [views.current] at active
      cases active
  obtain ⟨tm, den⟩ := hden
  obtain ⟨terms, environment, good, refused⟩ := check_dependencies_rep_frame hrep den call
  refine ⟨sameInstallArenas terms environment, ?_, refused⟩
  intro accepted
  have success := accepted ▸ call
  have caches := hrep.2.2.2.2.2.1
  have dep := dep_ok phys.terms.store.terms.store phys.terms.store.cellsDecode caches.entry.1.2.2 success
  have hsp := (check_dependencies_stringPackageOK caches.constant.1 phys.keys.tables
    phys.terms.store.terms.store phys.terms.store.cellsDecode caches.entry.1.2.2
    caches.stringPackageSafe success).2
  have literals := (plain_dependencies_literals caches.constant.1 phys.keys.tables
    phys.terms.store.terms.store phys.terms.store.cellsDecode caches.entry.1.2.2 caches.literals success).2.2
  refine ⟨?_, ⟨fun n reach => .inl (dep.2.2.2.2.2.1 n reach), literals⟩,
    ⟨(good accepted).2, terms, environment, dep.2.2.1⟩⟩
  intro other otherDen
  refine ⟨fun nm mem => (good accepted).1 nm ((DenotesTerm.functional den otherDen).symm ▸ mem),
    fun hstr => by
      obtain ⟨eStr, xStr, hnb, hcell⟩ := denotesTerm_hasStr_nodeBelow otherDen hstr
      exact StringPackageAdmitted.congr environment.symm dep.2.2.1.symm (hsp eStr xStr hnb hcell)⟩

private theorem install_uninterpretedP {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {e : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects : Bool}
    {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s e params scope rejects).eval
      (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s e params scope rejects).entry q =
        Result.ok ((r, s'), rest)) :
    InstallPrefix s s' k g ctr ∧
      (r = .Ok () → ∀ self, (∀ p ∈ scope.val, p.1 = self) → RootOK s self e) := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  have call := parse.Input.check_uninterpreted_expr_idle_src phys.terms.store.terms.store
    phys.terms.levels.mem phys.keys.tables.1 views.current views.localMap.1 names decls legal run
  have step := check_uninterpreted_expr_repStep phys.keys.tables call
  refine ⟨⟨hrep.of_repStep step, step.fields.t, step.fields.env, step.fields.views⟩, ?_⟩
  intro accepted self onlySelf
  obtain ⟨_, _, constants, literals⟩ := uninterp_ok phys.keys.tables phys.terms.store.terms.store
    hrep.2.2.2.2.2.1.literals.cached (accepted ▸ call)
  refine ⟨fun n reach => ?_, literals⟩
  rcases constants n reach with declared | ⟨p, mem, named⟩
  · exact .inl declared
  · exact .inr (named.symm.trans (onlySelf p mem))

private abbrev UniverseScopeReplay (o : Option InputId) :=
  ∀ {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
      {root nm : U32} {params : Slice U32} {r : Verdict} {q rest : Cursor pureSignature},
    Rep s k g ctr → AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).eval
      (Twin.Body.Kernel.parse.Input.check_universe_scope s root params nm).entry q = Result.ok ((r, s'), rest) →
    s.check_universe_scope root params nm = Result.ok (r, s')

set_option hygiene false in
local macro "installNameRefusal" : tactic => `(tactic| (
  iterate 2
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have finish := (body_lift_ok run).1
  unwind finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  exact ⟨fun _ _ => IndFailCore.of_rep hrep, fun impossible => by cases impossible⟩
))

private theorem install_arc_src {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : alloc.sync.Arc env.Decl} {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl_arc s d).eval
      (Twin.Body.Kernel.parse.Input.insert_decl_arc s d).entry q = Result.ok ((r, out), rest)) :
    s.insert_decl_arc d = Result.ok (r, out) := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  exact insert_decl_arc_idle_src phys.envRows phys.keys.tables.1
    decls names views.current views.localMap.1 legal run

private theorem install_row_src {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {r : Verdict} {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl s d).eval
      (Twin.Body.Kernel.parse.Input.insert_decl s d).entry q = Result.ok ((r, out), rest)) :
    s.insert_decl d = Result.ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl.eq_body] at run
  rw [parse.Input.insert_decl.eq_def]
  obtain ⟨arc, lifted, run⟩ := body_bind_lift_ok run
  rw [lifted, bind_ok]
  exact install_arc_src hrep legal run

private def InstallKind (row : env.Decl) : Prop :=
  row.kind = .Axiom ∨ (∃ value hints, row.kind = .Definition value hints) ∨ row.kind = .Opaque

private def InstallIdentity (row : env.Decl) (val : Option U32) (isThm fp : Bool)
    (id : Option (alloc.sync.Arc env.Identity)) : Prop :=
  match row.kind, val with
  | .Opaque, some v =>
    if fp then ∃ fpv, id = some (alloc.sync.Arc.new (.Theorem fpv))
    else id = some (alloc.sync.Arc.new (.Body v isThm))
  | _, _ => id = none

private def immediateIdentity (kind : env.Kind) (val : Option U32) (isThm : Bool)
    (previous : Option (alloc.sync.Arc env.Identity)) : Option (alloc.sync.Arc env.Identity) :=
  match kind, val with
  | .Opaque, some v => some (alloc.sync.Arc.new (.Body v isThm))
  | _, _ => previous

private theorem InstallIdentity.immediate {row : env.Decl} {val : Option U32}
    {isThm fp : Bool} {id : Option (alloc.sync.Arc env.Identity)} (h : InstallIdentity row val isThm fp id)
    (identity : row.identity = none) (noFingerprint : fp = false) :
    id = immediateIdentity row.kind val isThm row.identity := by
  subst fp
  rcases row with ⟨nm, params, type, kind, unsafeFlag, partialFlag, oldId⟩
  dsimp only at identity
  subst oldId
  cases kind <;> cases val <;> exact h

private abbrev SignatureReplay (o : Option InputId) :=
  ∀ {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
      {row : env.Decl} {ctx : synthetic.Context} {out : Verdict × term.Terms} {q rest : Cursor pureSignature},
    Rep s k g ctr → InstallKind row → AllReplies (LegalReply pureSessionProgram.closures o) q →
    (Twin.Body.Kernel.parse.validate_signature s.t s.env ctx row).eval
      (Twin.Body.Kernel.parse.validate_signature s.t s.env ctx row).entry q = Result.ok (out, rest) →
    parse.validate_signature s.t s.env ctx row = Result.ok out

set_option maxHeartbeats 6000000 in
set_option pp.maxSteps 700 in
private theorem install_run_pass {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {row : env.Decl} {value : Option U32} {isThm fp : Bool} {result : Verdict}
    {o : Option InputId} {q : Cursor pureSignature}
    (hrep : Rep s k g ctr) (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (scopeReplay : UniverseScopeReplay o) (signatureReplay : SignatureReplay o)
    (kind : InstallKind row) (identity : row.identity = none)
    (opaqueValue : row.kind = .Opaque → ∃ v, value = some v)
    (immediateNoFingerprint : (row.unsafe_ = true ∨ row.partial = true) → fp = true → False)
    (refusedInsert : ∀ {a b : parse.Input} {row : env.Decl} {err : error_ast.Error error.Diagnostic},
      parse.Input.insert_decl a row = .ok (.Err err, b) → b = a)
    (fingerprintReplay : ∀ {a : parse.Input} {e : U32}
      {r : core.result.Result U128 (error_ast.Error error.Diagnostic)} {b : parse.Input} {q rest : Cursor pureSignature},
      Rep a k g ctr → AllReplies (LegalReply pureSessionProgram.closures o) q →
      (Twin.Body.Kernel.declaration.identical.fingerprint_of a e).eval
        (Twin.Body.Kernel.declaration.identical.fingerprint_of a e).entry q = Result.ok ((r, b), rest) →
      declaration.identical.fingerprint_of a e = .ok (r, b))
    (keepFingerprint : ∀ {a b : parse.Input} {e : U32}
      {r : core.result.Result U128 (error_ast.Error error.Diagnostic)},
      declaration.identical.fingerprint_of a e = .ok (r, b) → Rep a k g ctr → Rep b k g ctr)
    (typeDen : ∃ tm, DenotesTerm s row.ty tm)
    (valueDen : ∀ v, value = some v → ∃ tm, DenotesTerm s v tm)
    (hrun : bodyAt (Twin.Body.Kernel.parse.Input.install s row value isThm fp) q = .ok (result, s')) :
    InstallPassP s s' k g ctr row value isThm fp result := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.Input.install.eq_body] at run
  obtain ⟨screened, _, screen, run⟩ := body_bind_ok run
  cases screened with
  | Err err => exact InstallPassP.refused hrep run
  | Ok _ =>
    have phys := hrep.2.2.1.core
    obtain ⟨_, preScreen⟩ := body_prefix _ _ screen
    replace hq := allReplies_suffix (preScreen ▸ hq)
    obtain ⟨nested, _, root, run⟩ := body_bind_ok run
    obtain ⟨_, preRoot⟩ := body_prefix _ _ root
    replace hq := allReplies_suffix (preRoot ▸ hq)
    by_cases nestedName : nested = true
    · replace run := (body_dite_pos nestedName).symm.trans run
      installNameRefusal
    replace run := (body_dite_neg nestedName).symm.trans run
    obtain ⟨taken, _, takenRun, run⟩ := body_bind_ok run
    obtain ⟨_, preTaken⟩ := body_prefix _ _ takenRun
    replace hq := allReplies_suffix (preTaken ▸ hq)
    by_cases takenName : taken = true
    · replace run := (body_dite_pos takenName).symm.trans run
      installNameRefusal
    replace run := (body_dite_neg takenName).symm.trans run
    obtain ⟨closed, _, typeCheck, run⟩ := body_bind_ok run
    have typeSource := parse.Input.check_closed_src phys.keys.tables.1 phys.terms.store.terms.store.packed hq typeCheck
    cases closed with
    | Err err => exact InstallPassP.refused hrep run
    | Ok accepted =>
      cases accepted
      obtain ⟨_, preType⟩ := body_prefix _ _ typeCheck
      replace hq := allReplies_suffix (preType ▸ hq)
      obtain ⟨valueCheck, _, checkValue, continuation⟩ := body_bind_ok run
      have valueReady : (∃ err, valueCheck = .inr ((.Err err : Verdict), s)) ∨
          (valueCheck = .inl value ∧
            ∀ v, value = some v → s.check_closed row.name v = Result.ok (.Ok ())) := by
        cases value with
        | none =>
          exact .inr ⟨(Result.ok_injective (body_lift_ok checkValue).1).symm, fun _ h => by cases h⟩
        | some v =>
          obtain ⟨verdict, _, checked, checkValue⟩ := body_bind_ok checkValue
          have source := parse.Input.check_closed_src phys.keys.tables.1
            phys.terms.store.terms.store.packed hq checked
          cases verdict with
          | Err err => exact .inl ⟨err, (Result.ok_injective (body_lift_ok checkValue).1).symm⟩
          | Ok accepted =>
            cases accepted
            exact .inr ⟨(Result.ok_injective (body_lift_ok checkValue).1).symm,
              fun w h => Option.some.inj h ▸ source⟩
      rcases valueReady with ⟨err, failed⟩ | ⟨ready, valueSource⟩
      · rw [failed] at continuation
        exact InstallPassP.refused hrep continuation
      · rw [ready] at continuation
        obtain ⟨_, preValue⟩ := body_prefix _ _ checkValue
        replace hq := allReplies_suffix (preValue ▸ hq)
        obtain ⟨flagged, flagsRun, continuation⟩ := body_bind_lift_ok continuation
        obtain ⟨phase, _, checked, afterChecks⟩ := body_bind_ok continuation
        have groupKind (kind : env.Kind × Bool)
            (classified :
              (match row.kind with
                | .Axiom => Result.ok (.Axiom, false)
                | .Definition .. => Result.ok (row.kind, true)
                | .Opaque => Result.ok (.Opaque, false)
                | _ => Result.ok (row.kind, false)) = Result.ok kind) :
            kind.1 = row.kind := by
          generalize atKind : row.kind = actual at classified ⊢
          cases actual <;> cases Result.ok_injective classified <;> rfl
        have beforeSuffix :
            (∃ err a, phase = .inr (.Err err, a) ∧ IndFailCore s k g ctr a) ∨
            ∃ a, phase = .inl (a, row.kind, value) ∧ InstallPrefix s a k g ctr ∧
              RootOK s row.name row.ty ∧ (∀ v, value = some v → RootOK s row.name v) ∧
              (flagged = false → MentionsInstalled s row.ty k ∧
                ∀ v, value = some v → MentionsInstalled s v k) := by
          by_cases immediate : flagged = true
          · replace checked := (body_dite_pos immediate).symm.trans checked
            obtain ⟨_, emptyTypeScope, checked⟩ := body_bind_lift_ok checked
            obtain ⟨⟨tyVerdict, afterType⟩, _, checkType, checked⟩ := body_bind_ok checked
            obtain ⟨afterTy, checkedTyRoot⟩ := install_uninterpretedP hrep hq checkType
            obtain ⟨_, preType⟩ := body_prefix _ _ checkType
            replace hq := allReplies_suffix (preType ▸ hq)
            cases tyVerdict with
            | Err _ =>
              dsimp only at checked
              obtain ⟨mapped, _, mapping, checked⟩ := body_bind_ok checked
              obtain ⟨err, _, _, mapping⟩ := body_bind_ok mapping
              obtain rfl := Result.ok_injective (body_lift_ok mapping).1
              exact .inl ⟨err, afterType, (Result.ok_injective (body_lift_ok checked).1).symm,
                IndFailCore.of_rep_extend afterTy.growth afterTy.rep⟩
            | Ok accepted =>
              cases accepted
              have tyRoot := checkedTyRoot rfl row.name (by
                intro p hp
                rw [← Result.ok_injective emptyTypeScope] at hp
                simp [Std.Array.to_slice, Std.Array.empty] at hp)
              dsimp only at checked
              obtain ⟨_, first, checked⟩ := body_bind_lift_ok checked
              cases Result.ok_injective first
              cases value with
              | none =>
                exact .inr ⟨afterType, (Result.ok_injective (body_lift_ok checked).1).symm,
                  afterTy, tyRoot, (fun _ bad => nomatch bad), fun falseFlag => by simp [immediate] at falseFlag⟩
              | some v =>
                obtain ⟨kind, classified, checked⟩ := body_bind_lift_ok checked
                obtain ⟨scope, scopeRun, checked⟩ := body_bind_lift_ok checked
                obtain ⟨⟨verdict, afterValue⟩, _, checkValue, checked⟩ := body_bind_ok checked
                obtain ⟨afterVal, checkedValRoot⟩ := install_uninterpretedP afterTy.rep hq checkValue
                have ready := afterTy.extend afterVal
                obtain ⟨_, preValue⟩ := body_prefix _ _ checkValue
                replace hq := allReplies_suffix (preValue ▸ hq)
                cases verdict with
                | Err _ =>
                  dsimp only at checked
                  obtain ⟨mapped, _, mapping, checked⟩ := body_bind_ok checked
                  obtain ⟨err, _, _, mapping⟩ := body_bind_ok mapping
                  obtain rfl := Result.ok_injective (body_lift_ok mapping).1
                  exact .inl ⟨err, afterValue, (Result.ok_injective (body_lift_ok checked).1).symm,
                    IndFailCore.of_rep_extend ready.growth ready.rep⟩
                | Ok accepted =>
                  cases accepted
                  dsimp only at checked
                  obtain ⟨_, mapped, checked⟩ := body_bind_lift_ok checked
                  cases Result.ok_injective mapped
                  have onlySelf : ∀ p ∈ scope.val, p.1 = row.name := by
                    intro p mem
                    split at scopeRun
                    · rw [← Result.ok_injective scopeRun] at mem
                      simp [Std.Array.to_slice] at mem
                      rw [mem]
                    · rw [← Result.ok_injective scopeRun] at mem
                      simp [Std.Array.to_slice, Std.Array.empty] at mem
                  have valueRoot := checkedValRoot rfl row.name onlySelf
                  refine .inr ⟨afterValue, ?_, ready, tyRoot,
                    (fun w h => Option.some.inj h ▸ afterTy.root valueRoot),
                    fun falseFlag => by simp [immediate] at falseFlag⟩
                  simpa only [groupKind kind classified] using
                    (Result.ok_injective (body_lift_ok checked).1).symm
          · replace checked := (body_dite_neg immediate).symm.trans checked
            obtain ⟨⟨tyVerdict, afterDeps⟩, _, typeDeps, checked⟩ := body_bind_ok checked
            obtain ⟨_, goodDeps, badDeps⟩ := install_dependenciesP (self := row.name) hrep typeDen hq typeDeps
            cases tyVerdict with
            | Err refused =>
              exact .inl ⟨refused, afterDeps, (Result.ok_injective (body_lift_ok checked).1).symm,
                badDeps refused rfl⟩
            | Ok accepted =>
              cases accepted
              obtain ⟨deps, tyRoot, afterTy⟩ := goodDeps rfl
              obtain ⟨_, front⟩ := body_prefix _ _ typeDeps
              replace hq := allReplies_suffix (front ▸ hq)
              obtain ⟨⟨scopeVerdict, afterScope⟩, _, typeScope, checked⟩ := body_bind_ok checked
              have source := scopeReplay afterTy.rep hq typeScope
              have afterTyScope := afterTy.of_repStep
                (check_universe_scope_repStep afterTy.rep.2.2.1.core.keys.tables source)
              cases scopeVerdict with
              | Err refused =>
                exact .inl ⟨refused, afterScope, (Result.ok_injective (body_lift_ok checked).1).symm,
                  IndFailCore.of_rep_extend afterTyScope.growth afterTyScope.rep⟩
              | Ok accepted =>
                cases accepted
                obtain ⟨_, preScope⟩ := body_prefix _ _ typeScope
                replace hq := allReplies_suffix (preScope ▸ hq)
                dsimp only at checked
                cases value with
                | none =>
                  exact .inr ⟨afterScope, (Result.ok_injective (body_lift_ok checked).1).symm,
                    afterTyScope, tyRoot, (fun _ bad => nomatch bad),
                    fun _ => ⟨deps, fun _ impossible => by cases impossible⟩⟩
                | some v =>
                  obtain ⟨vTerm, vDen⟩ := valueDen v rfl
                  obtain ⟨⟨verdict, afterValue⟩, _, checkValue, checked⟩ := body_bind_ok checked
                  have ⟨_, goodValue, badValue⟩ :=
                    install_dependenciesP (self := row.name) afterTyScope.rep
                      ⟨vTerm, vDen.mono afterTyScope.growth⟩ hq checkValue
                  cases verdict with
                  | Err refused =>
                    obtain ⟨unfailed, grows, fields⟩ := badValue refused rfl
                    exact .inl ⟨refused, afterValue,
                      (Result.ok_injective (body_lift_ok checked).1).symm,
                      ⟨unfailed, afterTyScope.growth.trans grows, fields⟩⟩
                  | Ok accepted =>
                    cases accepted
                    obtain ⟨vDeps, vRoot, afterVal⟩ := goodValue rfl
                    have valueRoot (i : U32) (same : some v = some i) : RootOK s row.name i :=
                      Option.some.inj same ▸ afterTyScope.root vRoot
                    have ready := afterTyScope.extend afterVal
                    have dependencies : MentionsInstalled s row.ty k ∧
                        ∀ i, some v = some i → MentionsInstalled s i k := by
                      refine ⟨deps, ?_⟩
                      intro i same tm den
                      cases Option.some.inj same
                      have hv := vDeps tm (den.mono afterTyScope.growth)
                      exact ⟨hv.1, fun hstr => StringPackageAdmitted.congr afterTyScope.environment.symm
                        afterTyScope.views.symm (hv.2 hstr)⟩
                    obtain ⟨_, preValue⟩ := body_prefix _ _ checkValue
                    replace hq := allReplies_suffix (preValue ▸ hq)
                    obtain ⟨kind, classified, checked⟩ := body_bind_lift_ok checked
                    by_cases definitionScope : kind.2 = true
                    · replace checked := (body_dite_pos definitionScope).symm.trans checked
                      obtain ⟨⟨verdict, afterValueScope⟩, _, valueScope, checked⟩ := body_bind_ok checked
                      have source := scopeReplay afterVal.rep hq valueScope
                      have afterValScope := ready.of_repStep
                        (check_universe_scope_repStep afterVal.rep.2.2.1.core.keys.tables source)
                      cases verdict with
                      | Err refused =>
                        exact .inl ⟨refused, afterValueScope, (Result.ok_injective (body_lift_ok checked).1).symm,
                          IndFailCore.of_rep_extend afterValScope.growth afterValScope.rep⟩
                      | Ok accepted =>
                        cases accepted
                        refine .inr ⟨afterValueScope, ?_, afterValScope, tyRoot, valueRoot, fun _ => dependencies⟩
                        simpa only [groupKind kind classified] using
                          (Result.ok_injective (body_lift_ok checked).1).symm
                    · replace checked := (body_dite_neg definitionScope).symm.trans checked
                      refine .inr ⟨afterValue, ?_, ready, tyRoot, valueRoot, fun _ => dependencies⟩
                      simpa only [groupKind kind classified] using
                        (Result.ok_injective (body_lift_ok checked).1).symm
        rcases beforeSuffix with ⟨err, a, stop, core⟩ | ⟨a, ready, preChecks, tyRoot, valueRoot, deps⟩
        · rw [stop] at afterChecks
          obtain ⟨returned, _⟩ := body_lift_ok afterChecks
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
          exact ⟨fun _ _ => core, fun impossible => by cases impossible⟩
        · obtain ⟨_, front⟩ := body_prefix _ _ checked
          replace hq := allReplies_suffix (front ▸ hq)
          rw [ready] at afterChecks
          dsimp only at afterChecks
          have isFlagged : flagged = (row.unsafe_ || row.partial) := by
            cases unsafeFlag : row.unsafe_ <;>
              simp only [unsafeFlag, ↓reduceIte, Bool.false_eq_true] at flagsRun <;>
              simpa only [Bool.true_or, Bool.false_or] using (Result.ok_injective flagsRun).symm
          obtain ⟨opaqueFlag, classified, afterChecks⟩ := body_bind_lift_ok afterChecks
          have opaqueKind : opaqueFlag = true ↔ row.kind = .Opaque := by
            generalize eq : row.kind = kind at classified ⊢
            cases kind <;> cases Result.ok_injective classified <;> simp
          obtain ⟨phase, _, buildIdentity, afterIdentity⟩ := body_bind_ok afterChecks
          have identityPrepared :
              (∃ err a, phase = .inr (.Err err, a) ∧ IndFailCore s k g ctr a) ∨
              ∃ b id, phase = .inl (b, id) ∧ InstallPrefix s b k g ctr ∧
                InstallIdentity row value isThm fp id := by
            by_cases opaqueRow : opaqueFlag = true
            · replace buildIdentity := (body_dite_pos opaqueRow).symm.trans buildIdentity
              have isOpaque := opaqueKind.mp opaqueRow
              have missing : core.option.Option.is_none row.identity = true := by
                rw [identity]
                rfl
              replace buildIdentity := (body_dite_pos missing).symm.trans buildIdentity
              obtain ⟨v, atValue⟩ := opaqueValue isOpaque
              rw [atValue] at buildIdentity
              obtain ⟨inputValue, readValue, buildIdentity⟩ := body_bind_lift_ok buildIdentity
              have exactValue : inputValue = v := (Result.ok_injective readValue).symm
              subst inputValue
              obtain ⟨out, _, build, finish⟩ := body_bind_ok buildIdentity
              by_cases fingerprinted : fp = true
              · replace build := (body_dite_pos fingerprinted).symm.trans build
                obtain ⟨⟨digest, b⟩, _, computed, build⟩ := body_bind_ok build
                have call := fingerprintReplay preChecks.rep hq computed
                have fields := (Layered.Check.fingerprint_of_valid call).1
                have ready := preChecks.extend (b := b) ⟨keepFingerprint call preChecks.rep,
                  by rw [fields], by rw [fields], by rw [fields]⟩
                cases digest with
                | Err err =>
                  cases Result.ok_injective (body_lift_ok build).1
                  exact .inl ⟨err, b, (Result.ok_injective (body_lift_ok finish).1).symm,
                    IndFailCore.of_rep_extend ready.growth ready.rep⟩
                | Ok fpv =>
                  cases Result.ok_injective (body_lift_ok build).1
                  have committed := (body_lift_ok finish).1
                  dsimp only [lift, Aeneas.Std.uncurry, Function.uncurry] at committed
                  simp only [bind_ok] at committed
                  refine .inr ⟨b, some (alloc.sync.Arc.new (.Theorem fpv)),
                    (Result.ok_injective committed).symm, ready, ?_⟩
                  simp only [InstallIdentity, isOpaque, atValue, fingerprinted, ↓reduceIte]
                  exact ⟨fpv, rfl⟩
              · replace build := (body_dite_neg fingerprinted).symm.trans build
                cases Result.ok_injective (body_lift_ok build).1
                have committed := (body_lift_ok finish).1
                dsimp only [lift, Aeneas.Std.uncurry, Function.uncurry] at committed
                simp only [bind_ok] at committed
                exact .inr ⟨a, some (alloc.sync.Arc.new (.Body v isThm)),
                  (Result.ok_injective committed).symm, preChecks,
                  by simp [InstallIdentity, isOpaque, atValue, fingerprinted]⟩
            · replace buildIdentity := (body_dite_neg opaqueRow).symm.trans buildIdentity
              have props : InstallIdentity row value isThm fp none := by
                have notOpaque : row.kind ≠ .Opaque := fun h => opaqueRow (opaqueKind.mpr h)
                unfold InstallIdentity
                generalize actual : row.kind = kind at notOpaque ⊢
                cases kind <;> simp_all
              exact .inr ⟨a, none, by
                have eq := (Result.ok_injective (body_lift_ok buildIdentity).1).symm
                simpa only [identity] using eq, preChecks, props⟩
          rcases identityPrepared with ⟨err, b, stop, core⟩ | ⟨b, id, ready, preValidation, idOK⟩
          · rw [stop] at afterIdentity
            obtain ⟨returned, _⟩ := body_lift_ok afterIdentity
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
            exact ⟨fun _ _ => core, fun impossible => by cases impossible⟩
          · obtain ⟨_, front⟩ := body_prefix _ _ buildIdentity
            replace hq := allReplies_suffix (front ▸ hq)
            rw [ready] at afterIdentity
            dsimp only at afterIdentity
            obtain ⟨captured, ctxRun, afterIdentity⟩ := body_bind_lift_ok afterIdentity
            have ctxEq : captured = b.context := by
              simpa [parse.views.Input.context, alloc.sync.Arc.clone, lift, bind_ok] using
                (Result.ok_injective ctxRun).symm
            subst captured
            obtain ⟨ctx, ctxRead, afterIdentity⟩ := body_bind_lift_ok afterIdentity
            have exactContext : ctx = b.context := (Result.ok_injective ctxRead).symm
            subst ctx
            obtain ⟨⟨verdict, checkedT⟩, _, validation, finish⟩ := body_bind_ok afterIdentity
            have source := signatureReplay preValidation.rep (row := { row with identity := id }) kind hq validation
            obtain ⟨grows, _, represented, _⟩ := validate_signature_rep_frame preValidation.rep source
            have grown := preValidation.growth.trans grows
            cases verdict with
            | Err err =>
              obtain ⟨returned, _⟩ := body_lift_ok finish
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
              exact ⟨fun _ _ => IndFailCore.of_rep_extend grown represented, fun impossible => by cases impossible⟩
            | Ok accepted =>
              cases accepted
              dsimp only at finish
              obtain ⟨_, front⟩ := body_prefix _ _ validation
              replace hq := allReplies_suffix (front ▸ hq)
              let prepared : parse.Input := { b with t := checkedT }
              let installed : env.Decl := { row with identity := id }
              by_cases immediate : flagged = true
              · replace finish := (body_dite_pos immediate).symm.trans finish
                obtain ⟨⟨answer, after⟩, _, insert, finish⟩ := body_bind_ok finish
                have inserted := install_row_src represented hq insert
                cases answer with
                | Err err =>
                  have unchanged := refusedInsert inserted
                  subst after
                  obtain ⟨returned, _⟩ := body_lift_ok finish
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  exact ⟨fun _ _ => IndFailCore.of_rep_extend grown represented, (fun bad => nomatch bad)⟩
                | Ok accepted =>
                  cases accepted
                  have returned := (body_lift_ok finish).1
                  obtain ⟨_, _, returned⟩ := bind_eq_ok returned
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  have flaggedRow : row.unsafe_ = true ∨ row.partial = true := by
                    simpa using (isFlagged.symm.trans immediate)
                  have noFingerprint : fp = false :=
                    Bool.eq_false_iff.mpr (fun uses => immediateNoFingerprint flaggedRow uses)
                  have expectedId := idOK.immediate identity noFingerprint
                  rw [expectedId] at source inserted
                  refine ⟨(fun _ bad => nomatch bad), fun _ => ⟨?_, ?_⟩⟩
                  · intro _
                    refine ⟨typeSource, valueSource, tyRoot, valueRoot, b, b.context, checkedT, after,
                        preValidation.growth, preValidation.rep, preValidation.terms, preValidation.environment,
                        preValidation.views, source, ?_, rfl⟩
                    change prepared.insert_decl
                      { row with identity := immediateIdentity row.kind value isThm row.identity } =
                        Result.ok (.Ok (), after)
                    exact inserted
                  · intro both
                    simp [both.1, both.2, immediate] at isFlagged
              · replace finish := (body_dite_neg immediate).symm.trans finish
                obtain ⟨arc, allocated, finish⟩ := body_bind_lift_ok finish
                have arcEq : arc = alloc.sync.Arc.new installed := (Result.ok_injective allocated).symm
                subst arc
                obtain ⟨clone, copied, finish⟩ := body_bind_lift_ok finish
                have cloneEq : clone = alloc.sync.Arc.new installed := (Result.ok_injective copied).symm
                subst clone
                obtain ⟨⟨answer, after⟩, _, insert, finish⟩ := body_bind_ok finish
                have inserted : prepared.insert_decl_arc (alloc.sync.Arc.new installed) =
                    Result.ok (answer, after) := install_arc_src represented hq insert
                cases answer with
                | Err err =>
                  have equivalent : prepared.insert_decl installed = .ok (.Err err, after) := by
                    simpa only [parse.Input.insert_decl, lift, bind_ok] using inserted
                  have unchanged := refusedInsert equivalent
                  subst after
                  obtain ⟨returned, _⟩ := body_lift_ok finish
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  exact ⟨fun _ _ => IndFailCore.of_rep_extend grown represented, (fun bad => nomatch bad)⟩
                | Ok accepted =>
                  cases accepted
                  obtain ⟨limits, _, _, finish⟩ := body_bind_ok finish
                  have returned := (body_lift_ok finish).1
                  obtain ⟨_, appended, returned⟩ := bind_eq_ok returned
                  obtain ⟨_, _, returned⟩ := bind_eq_ok returned
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
                  have flagFalse : flagged = false := Bool.eq_false_iff.mpr immediate
                  obtain ⟨typeDeps, valueDeps⟩ := deps flagFalse
                  refine ⟨(fun _ bad => nomatch bad), fun _ => ⟨?_, ?_⟩⟩
                  · intro existsFlag
                    have disj : (row.unsafe_ || row.partial) = true := by simpa using existsFlag
                    exact (immediate (isFlagged.trans disj)).elim
                  · intro _
                    exact ⟨typeSource, valueSource, typeDeps, valueDeps, tyRoot, valueRoot, b, checkedT, after,
                      limits, id, preValidation.growth, preValidation.rep, preValidation.terms, preValidation.environment,
                      preValidation.views, source, inserted, idOK, Layered.Nbe.vec_push_eq appended, rfl⟩

private theorem install_scope_src {o : Option InputId} : UniverseScopeReplay o := by
  intro s s' k g ctr root nm params result q rest hrep legal run
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, decls⟩ := phys.unpacked
  exact parse.Input.check_universe_scope_idle_of_params_src phys.terms.store.terms.store
    phys.terms.levels.mem phys.keys.tables.1 views.current views.localMap.1 names decls
    (parse.Input.params_within_fast_idle_src hrep.2.2.2.2.2.1.constant.1
      phys.terms.store.terms.store phys.terms.levels.mem) legal run

private theorem install_input_facts {s : parse.Input} {row : env.Decl} {val : Option U32}
    {d : Model.Decl} {isThm fp : Bool}
    (denotes : DenotesInstallInput s row val isThm d) (hfp : fp = true → isThm = true) :
    InstallKind row ∧ row.identity = none ∧ (row.kind = .Opaque → ∃ v, val = some v) ∧
    ((row.unsafe_ = true ∨ row.partial = true) → fp = true → False) ∧
    (∃ type, DenotesTerm s row.ty type) ∧
    (∀ v, val = some v → ∃ body, DenotesTerm s v body) ∧
    (Model.Immediate d ↔ row.unsafe_ = true ∨ row.partial = true) := by
  cases d with
  | «axiom» sig u =>
    obtain ⟨signature, _, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    exact ⟨.inl kind, identity, by simp [kind], (fun _ flag => nomatch hfp flag),
      ⟨sig.type, signature.2.2⟩, (fun _ bad => nomatch bad),
      by cases u <;> simp [Model.Immediate, unsafeFlag, partialFlag]⟩
  | definition sig body _ safety =>
    obtain ⟨handle, hints, signature, _, term, _, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    refine ⟨.inr (.inl ⟨handle, hints, kind⟩), identity, by simp [kind], (fun _ flag => nomatch hfp flag),
      ⟨sig.type, signature.2.2⟩, ?_, ?_⟩
    · intro v eq
      cases Option.some.inj eq
      exact ⟨body, term⟩
    · cases safety <;> simp [Model.Immediate, unsafeFlag, partialFlag]
  | «theorem» sig body =>
    obtain ⟨handle, signature, _, term, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    refine ⟨.inr (.inr kind), identity, fun _ => ⟨handle, rfl⟩,
      by simp [unsafeFlag, partialFlag], ⟨sig.type, signature.2.2⟩, ?_,
      by simp [Model.Immediate, unsafeFlag, partialFlag]⟩
    intro v eq
    cases Option.some.inj eq
    exact ⟨body, term⟩
  | «opaque» sig body u =>
    obtain ⟨handle, signature, _, term, kind, unsafeFlag, partialFlag, identity, rfl, rfl⟩ := denotes
    refine ⟨.inr (.inr kind), identity, fun _ => ⟨handle, rfl⟩, (fun _ flag => nomatch hfp flag),
      ⟨sig.type, signature.2.2⟩, ?_, by cases u <;> simp [Model.Immediate, unsafeFlag, partialFlag]⟩
    intro v eq
    cases Option.some.inj eq
    exact ⟨body, term⟩
  | _ => exact denotes.elim

private theorem declare_constant_armP {s s' : parse.Input} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {raw : declaration.Declaration}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (single : IsSingleConstant raw)
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q = .ok (result, s')) :
    DeclareInnerPost s k g ctr raw result s' := by
  rcases declare_constant_lowerP hrep single hid hq hrun with
    ⟨err, rfl, rfl⟩ | ⟨d, row, val, isThm, fp, pre, q₁, rawDen, den, hfp, nonInd, nonQuot, cursor, run⟩
  · exact ⟨ArenasExtend.refl _, (fun bad => nomatch bad), fun _ _ => IndFailCore.of_rep hrep⟩
  obtain ⟨kind, noId, opaqueValue, noFp, typeDen, valueDen, flags⟩ := install_input_facts den hfp
  obtain ⟨refused, accepted⟩ := install_run_pass hrep (allReplies_suffix (cursor ▸ hq))
    install_scope_src parse.validate_signature_constant_src kind noId opaqueValue noFp
    insert_decl_refused fingerprint_of_src fingerprint_of_rep typeDen valueDen run
  cases result with
  | Err err =>
    have core := refused err rfl
    exact ⟨core.2.1, (fun bad => nomatch bad), fun _ _ => core⟩
  | Ok acceptedUnit =>
    cases acceptedUnit
    have ⟨immediatePass, deferredPass⟩ := accepted rfl
    by_cases immediate : Model.Immediate d
    · obtain ⟨growth, spelled, rows, g', spelling, rowFacts, checks, marks, represented⟩ :=
        install_immediate_sim_of_pass hrep hinv den immediate (immediatePass (flags.mp immediate))
      refine ⟨growth, fun _ => ⟨d, _, g', rawDen, ?_, ?_, marks, represented⟩, (fun _ bad => nomatch bad)⟩
      · intro signature rule eq
        exact (nonQuot signature rule eq).elim
      · exact .declareNow hrep.2.1 immediate spelling rowFacts checks (fun np ts h _ => (nonInd np ts h).elim)
    · have safe : row.unsafe_ = false ∧ row.partial = false := by
        constructor
        · exact Bool.eq_false_iff.mpr (fun bad => immediate (flags.mpr (.inl bad)))
        · exact Bool.eq_false_iff.mpr (fun bad => immediate (flags.mpr (.inr bad)))
      obtain ⟨growth, spelled, rows, g', spelling, rowFacts, marks, represented⟩ :=
        install_deferred_sim_of_pass hrep hinv den hfp immediate (deferredPass safe)
      refine ⟨growth, fun _ => ⟨d, _, g', rawDen, ?_, ?_, marks, represented⟩, (fun _ bad => nomatch bad)⟩
      · intro signature rule eq
        exact (nonQuot signature rule eq).elim
      · exact .declareDeferred hrep.2.1 immediate spelling rowFacts

-- m1a §6.2–6.3: replay lowering, validation, and installation.
theorem declare_axiom_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {unsafeFlag : Bool}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Axiom signature unsafeFlag) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Axiom signature unsafeFlag)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Axiom signature unsafeFlag) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun

-- m1a §6.2–6.3: replay lowering, validation, and installation.
theorem declare_definition_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {value : U32} {hints : env.Hints} {safety : declaration.Safety}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Definition signature value hints safety) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Definition signature value hints safety)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Definition signature value hints safety) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun

-- m1a §6.2–6.3: replay lowering, validation, and installation.
theorem declare_theorem_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {value : U32}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Theorem signature value) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Theorem signature value)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Theorem signature value) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun

-- m1a §6.2–6.3: replay lowering, validation, and installation.
theorem declare_opaque_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {signature : declaration.Signature} {value : U32} {unsafeFlag : Bool}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hid : declaration.identical.Input.identical_redeclaration s (.Opaque signature value unsafeFlag) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Opaque signature value unsafeFlag)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Opaque signature value unsafeFlag) result s' :=
  declare_constant_armP hrep hinv trivial hid hq hrun


/-! ### The quotient arm on the generated run (m3-inductive §1.1–1.2 step 7, §1.7) -/

section QuotientRun

open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext Leap.Refinement.Terms

private abbrev QuotVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

/-- The cursor left by a returning run on a legal cursor is legal. -/
theorem QuotientReplay.quotientSourceRest
    {α : Type} {owner : Option InputId} {q rest : Cursor pureSignature}
    {body : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : body.eval body.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureClosures owner) rest := by
  obtain ⟨consumedPrefix, cut⟩ := body_prefix _ _ run
  exact allReplies_suffix (cut ▸ legal)

open QuotientReplay

private theorem quotientBindPost {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β}
    {P : Prop} (head : x = .ok a ∧ P) (tail : P → f a = .ok b) :
    Aeneas.Std.bind x f = .ok b := by
  rw [head.1, bind_ok]
  exact tail head.2

/-- Replay the application loop of `Terms::apps` under `TermsFlatWF`. -/
theorem QuotientReplay.quotientAppsLoopFlatSrc {t : term.Terms} {f : U32}
    {iter : core.slice.iter.Iter U32} {out : U32 × term.Terms}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.apps_loop iter t f).eval
      (Twin.Body.Kernel.term.Terms.apps_loop iter t f).entry q = .ok (out, rest)) :
    term.Terms.apps_loop iter t f = .ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.apps_loop.eq_body] at run
  let spec : (i : Unit) → (core.slice.iter.Iter U32 × term.Terms × U32) →
      Cursor pureSignature → U32 × term.Terms → Cursor pureSignature → Prop :=
    fun index p q out rest => TermsFlatWF p.2.1 → AllReplies (LegalReply pureClosures owner) q →
      term.Terms.apps_loop p.1 p.2.1 p.2.2 = .ok out ∧
        TermsFlatWF out.2 ∧ out.2.u = p.2.1.u ∧ TermsPrefix p.2.1 out.2
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, t, f) q out rest run pre legal
  intro index ⟨iter, t, f⟩ calls ih q out rest run pre legal
  dsimp only at run pre ⊢
  rw [term.Terms.apps_loop.eq_def]
  obtain ⟨⟨next, tail⟩, nextRun, run⟩ := bind_lift_ok run
  rw [nextRun, bind_ok]
  cases next with
  | none =>
    have source := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective source
    exact ⟨rfl, pre, rfl, .refl _⟩
  | some arg =>
    obtain ⟨⟨f', t'⟩, mid, applyRun, run⟩ := bind_body_ok run
    have appPrefix := body_prefix _ _ applyRun
    rw [Twin.Body.Kernel.term.Terms.app.eq_body] at applyRun
    obtain ⟨source, post, levels, initial⟩ := term_node_flat_src pre legal applyRun
    change t.app f arg = .ok (f', t') at source
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨consumedPrefix, preApply⟩ := appPrefix
    obtain ⟨finish, wf, same, final⟩ :=
      ih () (tail, t', f') _ _ _ (MBody.evalWith_call_ok run) post (allReplies_suffix (preApply ▸ legal))
    exact ⟨finish, wf, same.trans levels, initial.trans final⟩

/-- Replay `Terms::apps` under `TermsFlatWF`, keeping `TermsFlatWF`, the universes and `TermsPrefix`. -/
theorem QuotientReplay.quotientAppsFlatSrc {t : term.Terms} {f : U32} {args : Slice U32}
    {out : U32 × term.Terms} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = .ok (out, rest)) :
    t.apps f args = .ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.apps.eq_body] at run
  rw [term.Terms.apps.eq_def]
  obtain ⟨value, iter, run⟩ := body_bind_lift_ok run
  rw [iter, bind_ok]
  exact quotientAppsLoopFlatSrc pre legal run

/-- Replay `Terms::app` under `TermsFlatWF`, keeping `TermsFlatWF`, the universes and `TermsPrefix`. -/
theorem QuotientReplay.quotientAppFlatSrc {t : term.Terms} {f arg : U32}
    {out : U32 × term.Terms} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f arg).eval
      (Twin.Body.Kernel.term.Terms.app t f arg).entry q = .ok (out, rest)) :
    t.app f arg = .ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact term_node_flat_src pre legal run

set_option hygiene false in
local macro "quotient_term " transfer:term : tactic => `(tactic| (
  obtain ⟨⟨result, state⟩, cursor, step, run⟩ := body_bind_ok run
  obtain ⟨eq, terms, levels, grown⟩ := $transfer (TermsFlatWF.of_evalTransferWF wf) legal step
  erw [eq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := quotientSourceRest legal step
  have wf := EvalTransferWF.withTerms wf terms levels
))

set_option hygiene false in
local macro "quotient_checker " transfer:term : tactic => `(tactic| (
  obtain ⟨⟨result, state⟩, cursor, step, run⟩ := body_bind_ok run
  obtain ⟨eq, wfNext, frame, keep⟩ := $transfer tok wf legal step
  erw [eq, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := quotientSourceRest legal step
  have wf := wfNext
  have ready := keep ready
))

set_option hygiene false in
local macro "quotient_lift" : tactic => `(tactic| (
  obtain ⟨value, eq, run⟩ := body_bind_lift_ok run
  rw [eq, bind_ok]
))

private theorem quotientBindPostEx {α β γ : Type} {x : Result α} {f : α → Result β} {a : α}
    {P : Prop} {g : γ → β} {Q : γ → Prop} (head : x = .ok a ∧ P) (tail : P → ∃ c, f a = .ok (g c) ∧ Q c) :
    ∃ c, Aeneas.Std.bind x f = .ok (g c) ∧ Q c := by
  rw [head.1, bind_ok]
  exact tail head.2

set_option hygiene false in
local macro "quotient_finish_build" : tactic => `(tactic| (
  obtain ⟨⟨ty, stage₁⟩, cursor, binding, finish⟩ := body_bind_ok build
  obtain ⟨source, stageWF, frame, stageReady⟩ := checker_bind_flat_sim_gen tok wf legal binding
  erw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨endEq, consumed⟩ := body_lift_ok finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective endEq)
  exact ⟨rfl, stageWF, stageReady ready⟩
))

set_option maxHeartbeats 3200000 in
-- The replay walks every term operation of the four signature shapes.
/-- An accepting run of `check_quotient_type` replays with the source token: the canonical signature is built by
non-polling term operations, and the closing sort inference is the single polling call (§1.7). -/
private theorem quotientCheckTypeAcceptedSrc
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {ck out : check.Checker} {d : env.Decl} {kind : Str} {quot mk eq u v : U32}
    (tok : limits.CancelToken) (wf : EvalTransferWF ck.en) (ready : RecordedModeOK ck.en)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).eval
      (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).entry q =
        .ok ((.Ok (), out), rest)) :
    ∃ out₀, quotient.check_quotient_type (withTokenChecker tok ck) d kind quot mk eq u v =
      .ok (.Ok (), out₀) ∧ CheckerEqModToken out out₀ := by
  rw [Twin.Body.Kernel.quotient.check_quotient_type.eq_body] at run
  unfold quotient.check_quotient_type
  quotient_term term_node_flat_src
  quotient_term term_node_flat_src
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  obtain ⟨argPair, argPairAt, run⟩ := body_bind_lift_ok run
  rw [argPairAt, bind_ok]
  quotient_checker checker_bind_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  obtain ⟨levelsU, levelsUAt, run⟩ := body_bind_lift_ok run
  rw [levelsUAt, bind_ok]
  quotient_term term_constant_flat_src
  obtain ⟨qArgs, qArgsMade, run⟩ := body_bind_lift_ok run
  rw [qArgsMade, bind_ok]
  quotient_term quotientAppsFlatSrc
  obtain ⟨isType, tested, run⟩ := body_bind_lift_ok run
  rw [tested, bind_ok]
  obtain ⟨⟨stage, expected⟩, cursor, build, run⟩ := body_bind_ok run
  have checkLegal := quotientSourceRest legal build
  refine quotientBindPostEx (a := (withTokenChecker tok stage, expected))
    (P := EvalTransferWF stage.en ∧ RecordedModeOK stage.en) (g := fun out₀ => ((.Ok () : QuotVerdict), out₀))
    (Q := fun out₀ => CheckerEqModToken out out₀) ?_ ?_
  · by_cases typeKind : isType = true
    · rw [ite_eq_left typeKind]
      replace build := (body_dite_pos typeKind).symm.trans build
      obtain ⟨slice, made, build⟩ := body_bind_lift_ok build
      have sameSlice := Result.ok_injective (made.symm.trans qArgsMade)
      subst slice
      simp only [bind_ok]
      quotient_finish_build
    · rw [ite_eq_right typeKind]
      replace build := (body_dite_neg typeKind).symm.trans build
      obtain ⟨isCtor, ctorAt, build⟩ := body_bind_lift_ok build
      rw [ctorAt, bind_ok]
      by_cases ctorKind : isCtor = true
      · rw [ite_eq_left ctorKind]
        replace build := (body_dite_pos ctorKind).symm.trans build
        obtain ⟨value, made, build⟩ := body_bind_lift_ok build
        rw [made, bind_ok]
        quotient_finish_build
      · rw [ite_eq_right ctorKind]
        replace build := (body_dite_neg ctorKind).symm.trans build
        obtain ⟨isLift, liftAt, run⟩ := body_bind_lift_ok build
        rw [liftAt, bind_ok]
        by_cases liftKind : isLift = true
        · rw [ite_eq_left liftKind]
          replace run := (body_dite_pos liftKind).symm.trans run
          quotient_term term_node_flat_src
          quotient_checker checker_local_flat_sim_gen
          quotient_lift
          quotient_checker checker_bind_flat_sim_gen
          quotient_checker checker_local_flat_sim_gen
          obtain ⟨rabArgs, rabArgsAt, run⟩ := body_bind_lift_ok run
          have rabArgsEq := Result.ok_injective (rabArgsAt.symm.trans argPairAt)
          subst rabArgs
          simp only [bind_ok]
          quotient_term quotientAppsFlatSrc
          quotient_checker checker_local_flat_sim_gen
          quotient_term quotientAppFlatSrc
          quotient_term quotientAppFlatSrc
          quotient_lift
          quotient_term term_constant_flat_src
          quotient_lift
          quotient_term quotientAppsFlatSrc
          quotient_lift
          quotient_checker checker_bind_flat_sim_gen
          quotient_checker checker_local_flat_sim_gen
          quotient_checker checker_local_flat_sim_gen
          quotient_lift
          have build := run
          quotient_finish_build
        · rw [ite_eq_right liftKind]
          replace run := (body_dite_neg liftKind).symm.trans run
          quotient_lift
          quotient_lift
          quotient_checker checker_local_flat_sim_gen
          quotient_lift
          quotient_checker checker_bind_flat_sim_gen
          quotient_checker checker_local_flat_sim_gen
          obtain ⟨ctorLevels, ctorLevelsAt, run⟩ := body_bind_lift_ok run
          have ctorLevelsEq := Result.ok_injective (ctorLevelsAt.symm.trans levelsUAt)
          subst ctorLevels
          simp only [bind_ok]
          quotient_term term_constant_flat_src
          quotient_lift
          quotient_term quotientAppsFlatSrc
          quotient_term quotientAppFlatSrc
          quotient_lift
          quotient_checker checker_bind_flat_sim_gen
          quotient_checker checker_local_flat_sim_gen
          quotient_checker checker_local_flat_sim_gen
          quotient_term quotientAppFlatSrc
          quotient_lift
          have build := run
          quotient_finish_build
  · intro ⟨stageWF, stageReady⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    have legal := checkLegal
    obtain ⟨same, cursor, check, run⟩ := body_bind_ok run
    have store := stageWF.storeWF
    erw [Leap.Host.Transfer.term.Terms.same_structure_src store.packed store.extra store.level_args store.nats
      store.strs legal check, bind_ok]
    have legal := quotientSourceRest legal check
    by_cases matching : same = true
    · rw [ite_eq_left matching]
      replace run := (body_dite_pos matching).symm.trans run
      obtain ⟨⟨verdict, checked⟩, cursor, infer, finish⟩ := body_bind_ok run
      obtain ⟨result, consumed⟩ := body_lift_ok finish
      cases verdict with
      | Err refusal =>
        cases (Prod.mk.inj (Result.ok_injective result)).1
      | Ok lv =>
        obtain ⟨verdictEq, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
        obtain ⟨⟨source, sourceAt, related⟩, replayFrame⟩ := checker_infer_sort_accepted_replay stageWF stageReady
          (checkerEqModToken_withToken_right stage tok) legal infer
        refine ⟨source, ?_, related⟩
        erw [sourceAt, bind_ok]
        rfl
    · replace run := (body_dite_neg matching).symm.trans run
      obtain ⟨finish, consumed⟩ := body_lift_ok run
      obtain ⟨value, step, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok finish
      cases (Prod.mk.inj (Result.ok_injective finish)).1

/-- A returning run of `check_eq` replays with the source token: it uses only non-polling term operations. -/
theorem QuotientReplay.quotientCheckEqSrc
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {ck out : check.Checker} {eq eu : U32} {family ctor : env.Decl}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tok : limits.CancelToken) (wf : EvalTransferWF ck.en) (ready : RecordedModeOK ck.en)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_eq ck eq eu family ctor).eval
      (Twin.Body.Kernel.quotient.check_eq ck eq eu family ctor).entry q = .ok ((status, out), rest)) :
    quotient.check_eq (withTokenChecker tok ck) eq eu family ctor =
      .ok (status, withTokenChecker tok out) := by
  rw [Twin.Body.Kernel.quotient.check_eq.eq_body] at run
  unfold quotient.check_eq
  quotient_term term_node_flat_src
  quotient_term term_node_flat_src
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_checker checker_local_flat_sim_gen
  quotient_lift
  quotient_checker checker_bind_flat_sim_gen
  obtain ⟨same, cursor, check, run⟩ := body_bind_ok run
  have store := wf.storeWF
  erw [Leap.Host.Transfer.term.Terms.same_structure_src store.packed store.extra store.level_args store.nats
    store.strs legal check, bind_ok]
  have legal := quotientSourceRest legal check
  by_cases matching : same = true
  · rw [ite_eq_left matching]
    replace run := (body_dite_pos matching).symm.trans run
    obtain ⟨levels, levelsAt, run⟩ := body_bind_lift_ok run
    rw [levelsAt, bind_ok]
    quotient_term term_constant_flat_src
    quotient_lift
    quotient_term quotientAppsFlatSrc
    quotient_lift
    quotient_checker checker_bind_flat_sim_gen
    obtain ⟨levels', levelsAt', run⟩ := body_bind_lift_ok run
    have sameLevels := Result.ok_injective (levelsAt'.symm.trans levelsAt)
    subst levels'
    simp only [bind_ok]
    obtain ⟨⟨actual, t⟩, cursor, inst, run⟩ := body_bind_ok run
    obtain ⟨source, terms, levelsWF, grown⟩ :=
      terms_instantiate_levels_flat_src (TermsFlatWF.of_evalTransferWF wf) wf.termLevelMapFlat legal inst
    erw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have legal := quotientSourceRest legal inst
    obtain ⟨sameCtor, cursor, checkCtor, run⟩ := body_bind_ok run
    have store := terms.storeWF
    erw [Leap.Host.Transfer.term.Terms.same_structure_src store.packed store.extra store.level_args store.nats
      store.strs legal checkCtor, bind_ok]
    obtain ⟨finish, consumed⟩ := body_lift_ok run
    by_cases ctorMatches : sameCtor = true
    · simp only [ctorMatches, ↓reduceIte] at finish ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      rfl
    · rw [ite_eq_right ctorMatches] at finish ⊢
      obtain ⟨value, errAt, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok finish
      cases Result.ok_injective finish
      rw [errAt, bind_ok]
      rfl
  · replace run := (body_dite_neg matching).symm.trans run
    rw [ite_eq_right matching]
    obtain ⟨returned, errAt, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok (body_lift_ok run).1
    cases Result.ok_injective finish
    rw [errAt, bind_ok]

set_option hygiene false in
local macro "quot_vars" : tactic => `(tactic|
  (intro root mem
   simp only [to_slice_make_val, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
   repeat' (first | (obtain rfl | mem := mem) | subst mem)
   all_goals qmem))

private theorem TermReplayOK.constant_src {t : term.Terms} {nm : U32} {us : Slice U32}
    {out : U32 × term.Terms} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.constant t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant t nm us).entry q = .ok (out, rest)) :
    t.constant nm us = .ok out ∧ TermReplayOK out.2 := by
  rw [Twin.Body.Kernel.term.Terms.constant.eq_body] at run
  rw [term.Terms.constant.eq_def]
  obtain ⟨value, args, run⟩ := body_bind_lift_ok run
  rw [args, bind_ok]
  exact pre.node_src legal run

set_option hygiene false in
local macro "frame_term " transfer:term ", " replayed:term ", " grow:term : tactic => `(tactic| (
  obtain ⟨⟨result, state⟩, cursor, step, run⟩ := body_bind_ok run
  obtain ⟨source, terms, levels, grown⟩ := $transfer (TermsFlatWF.of_evalTransferWF wf) legal step
  obtain ⟨eq, replayNext⟩ := $replayed replay legal step
  have legal := quotientSourceRest legal step
  have wf := EvalTransferWF.withTerms wf terms levels
  have replay := replayNext
  have build := $grow
))

set_option hygiene false in
local macro "frame_local" : tactic => `(tactic| (
  obtain ⟨⟨result, state⟩, cursor, step, run⟩ := body_bind_ok run
  obtain ⟨source, wfNext, frame, keep⟩ := checker_local_flat_sim_gen ck.en.budget.cancel wf legal step
  obtain ⟨eq, replayNext, keptEnv⟩ := TermReplayOK.local_src replay legal step
  have legal := quotientSourceRest legal step
  have wf := wfNext
  have ready := keep ready
  have replay := replayNext
  have build := build.local_ (by qmem) eq
))

set_option hygiene false in
local macro "frame_bind " slices:term : tactic => `(tactic| (
  obtain ⟨⟨result, state⟩, cursor, step, run⟩ := body_bind_ok run
  obtain ⟨source, wfNext, frame, keep⟩ := checker_bind_flat_sim_gen ck.en.budget.cancel wf legal step
  obtain ⟨eq, bound⟩ := TermReplayOK.bind_of_abstract_src TermReplayOK.abstract_free_src replay legal step
  have legal := quotientSourceRest legal step
  have wf := wfNext
  have ready := keep ready
  have replay := bound.1
  have build := build.bind (by qmem) (by rw [← Result.ok_injective $slices]; quot_vars) eq
))

set_option hygiene false in
local macro "frame_lift" : tactic => `(tactic| (
  obtain ⟨value, lifted, run⟩ := body_bind_lift_ok run
))

set_option hygiene false in
local macro "frame_finish " slices:term : tactic => `(tactic| (
  frame_bind $slices
  obtain ⟨endEq, consumed⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective endEq)
  exact ⟨_, build, by qmem, wf, ready⟩
))

set_option maxHeartbeats 4000000 in
-- The frame walks every term operation of the four signature shapes.
/-- Every returning run of `check_quotient_type`, cancelled inference included, keeps the checker's physical
invariant, grows its terms and keeps their backing: the canonical signature is built by replayed term operations and
the closing sort inference preserves the frame on every verdict (`checker_infer_sort_phys_run`). -/
private theorem quotientCheckTypeFrame {rows : U32 → Option env.Decl}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {ck out : check.Checker} {d : env.Decl} {kind : Str} {quot mk eq u v : U32} {r : QuotVerdict}
    (wf : EvalTransferWF ck.en) (ready : RecordedModeOK ck.en)
    (phys : EnginePhysOK rows ck.en) (replay : TermReplayOK ck.en.t)
    (ty : d.ty.val < termLen ck.en.t.scope)
    (quotBound : quot.val < arenaLen ck.en.env.names) (mkBound : mk.val < arenaLen ck.en.env.names)
    (eqBound : kind = toStr "lift" → eq.val < arenaLen ck.en.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).eval
      (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v).entry q =
        .ok ((r, out), rest)) :
    EnginePhysOK rows out.en ∧ TermsPrefix ck.en.t out.en.t ∧ out.en.env = ck.en.env ∧
      TermsBackingKept ck.en.t out.en.t := by
  have startHints := replay.hints
  have build : QuotBuild rows ck ck ([d.ty]) :=
    ⟨phys, Layered.Check.TermsPrefix.refl _, rfl, by simp [TermsBackingKept], by simpa⟩
  rw [Twin.Body.Kernel.quotient.check_quotient_type.eq_body] at run
  frame_term term_node_flat_src, TermReplayOK.node_src, build.sort eq
  frame_term term_node_flat_src, TermReplayOK.node_src, build.sort eq
  frame_local
  frame_local
  frame_local
  obtain ⟨argPair, argPairAt, run⟩ := body_bind_lift_ok run
  frame_bind argPairAt
  frame_local
  frame_lift
  frame_term term_constant_flat_src, TermReplayOK.constant_src, build.constant quotBound eq
  obtain ⟨qArgs, qArgsMade, run⟩ := body_bind_lift_ok run
  frame_term quotientAppsFlatSrc, TermReplayOK.apps_src, build.apps (by qmem) eq
  obtain ⟨isType, tested, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨stage, expected⟩, cursor, build_run, run⟩ := body_bind_ok run
  have checkLegal := quotientSourceRest legal build_run
  have staged : ∃ roots, QuotBuild rows ck stage roots ∧
      d.ty ∈ roots ∧ EvalTransferWF stage.en ∧ RecordedModeOK stage.en := by
    by_cases typeKind : isType = true
    · replace build_run := (body_dite_pos typeKind).symm.trans build_run
      obtain ⟨slice, made, build_run⟩ := body_bind_lift_ok build_run
      have run := build_run
      frame_finish made
    · replace build_run := (body_dite_neg typeKind).symm.trans build_run
      obtain ⟨isCtor, ctorAt, build_run⟩ := body_bind_lift_ok build_run
      by_cases ctorKind : isCtor = true
      · replace build_run := (body_dite_pos ctorKind).symm.trans build_run
        obtain ⟨value, made, build_run⟩ := body_bind_lift_ok build_run
        have run := build_run
        frame_finish made
      · replace build_run := (body_dite_neg ctorKind).symm.trans build_run
        obtain ⟨isLift, liftAt, run⟩ := body_bind_lift_ok build_run
        by_cases liftKind : isLift = true
        · have kindLift : kind = toStr "lift" := by
            simpa only [liftKind, decide_eq_true_eq] using (str_eq_ok liftAt).symm
          replace run := (body_dite_pos liftKind).symm.trans run
          frame_term term_node_flat_src, TermReplayOK.node_src, build.sort eq
          frame_local
          obtain ⟨value, ftArgs, run⟩ := body_bind_lift_ok run
          frame_bind ftArgs
          frame_local
          obtain ⟨rabArgs, rabArgsAt, run⟩ := body_bind_lift_ok run
          have rabArgsEq := Result.ok_injective (rabArgsAt.symm.trans argPairAt)
          subst rabArgs
          frame_term quotientAppsFlatSrc, TermReplayOK.apps_src, build.apps (by qmem) eq
          frame_local
          frame_term quotientAppFlatSrc, TermReplayOK.app_src, build.app eq
          frame_term quotientAppFlatSrc, TermReplayOK.app_src, build.app eq
          frame_lift
          frame_term term_constant_flat_src, TermReplayOK.constant_src, build.constant (eqBound kindLift) eq
          obtain ⟨value, eqArgs, run⟩ := body_bind_lift_ok run
          frame_term quotientAppsFlatSrc, TermReplayOK.apps_src, build.apps (by qmem) eq
          obtain ⟨value, htArgs, run⟩ := body_bind_lift_ok run
          frame_bind htArgs
          frame_local
          frame_local
          obtain ⟨value, lastArgs, run⟩ := body_bind_lift_ok run
          frame_finish lastArgs
        · replace run := (body_dite_neg liftKind).symm.trans run
          frame_lift
          frame_lift
          frame_local
          obtain ⟨value, btArgs, run⟩ := body_bind_lift_ok run
          frame_bind btArgs
          frame_local
          frame_lift
          frame_term term_constant_flat_src, TermReplayOK.constant_src, build.constant mkBound eq
          obtain ⟨value, ctorArgs, run⟩ := body_bind_lift_ok run
          frame_term quotientAppsFlatSrc, TermReplayOK.apps_src, build.apps (by qmem) eq
          frame_term quotientAppFlatSrc, TermReplayOK.app_src, build.app eq
          obtain ⟨value, haArgs, run⟩ := body_bind_lift_ok run
          frame_bind haArgs
          frame_local
          frame_local
          frame_term quotientAppFlatSrc, TermReplayOK.app_src, build.app eq
          obtain ⟨value, lastArgs, run⟩ := body_bind_lift_ok run
          frame_finish lastArgs
  obtain ⟨roots, built, tyRoot, stageWF, stageReady⟩ := staged
  have stagePhys : EnginePhysOK rows stage.en := built.phys
  have legal := checkLegal
  obtain ⟨same, cursor, check, run⟩ := body_bind_ok run
  have legal := quotientSourceRest legal check
  by_cases matching : same = true
  · replace run := (body_dite_pos matching).symm.trans run
    obtain ⟨⟨verdict, checked⟩, cursor, infer, finish⟩ := body_bind_ok run
    have returned := (body_lift_ok finish).1
    have outEq : out = checked := by
      cases verdict <;> cases Result.ok_injective returned <;> rfl
    subst outEq
    obtain ⟨used, split, usedLegal, exactRun⟩ := eval_to_consumed _ legal infer
    obtain ⟨⟨termsPhys, termsPrefix, environment, context, names⟩, errors⟩ :=
      checker_infer_sort_phys_run (rows := rows) stageWF stagePhys.terms (built.inRange _ tyRoot) usedLegal exactRun
    have stageHints : HintBasesUnpacked stage.en.t.scope.hints := built.backing.hintBasesUnpacked startHints
    have backing := (checker_infer_sort_term_frame_run checkerBackingFrame stageWF
      (Rec.HasRecMode.ofRecordedModeOK stageReady).weaken stageHints usedLegal exactRun).backing
    exact ⟨⟨termsPhys, names stagePhys.names⟩, built.pref.trans termsPrefix, environment.trans built.env,
      built.backing.trans backing⟩
  · replace run := (body_dite_neg matching).symm.trans run
    obtain ⟨finish, consumed⟩ := body_lift_ok run
    obtain ⟨value, step, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok finish
    cases (Prod.mk.inj (Result.ok_injective finish)).2
    exact ⟨stagePhys, built.pref, built.env, built.backing⟩

/-- Keeping the verdicts of a context leaves a store's universes. -/
theorem QuotientReplay.keepVerdictsUniverses {s s' : nbe.Store} {known : nbe.Known}
    (call : nbe.Store.keep_verdicts_for s known = .ok s') : s'.u = s.u := by
  unfold nbe.Store.keep_verdicts_for at call
  obtain ⟨value, step, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨value, step, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  · cases Result.ok_injective call
    rfl

/-- A default store's universes are the default universes. -/
theorem QuotientReplay.defaultStoreUniverseSource {s : nbe.Store}
    (call : nbe.Store.Insts.CoreDefaultDefault.default = .ok s) :
    term.Universes.Insts.CoreDefaultDefault.default = .ok s.u := by
  unfold nbe.Store.Insts.CoreDefaultDefault.default at call
  obtain ⟨u, defaulted, call⟩ := bind_eq_ok call
  iterate 51 obtain ⟨value, step, call⟩ := bind_eq_ok call
  unfold nbe.Store.init at call
  simp only [nbe.Slot.new, lift, bind_ok] at call
  iterate 4 obtain ⟨value, step, call⟩ := bind_eq_ok call
  obtain ⟨⟨verdicts, store⟩, step, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact defaulted

/-- A fresh checker on the live context keeps the universes of its store. -/
theorem QuotientReplay.quotientCheckerNewUniverses
    {t : term.Terms} {ev : env.Environment} {params : alloc.vec.Vec U32}
    {st : nbe.Store} {ck : check.Checker}
    (call : check.Checker.new t ev synthetic.Context.LIVE st params = .ok ck) :
    ck.en.s.u = st.u := by
  unfold check.Checker.new check.Checker.with_safety at call
  obtain ⟨s₁, localAt, call⟩ := bind_eq_ok call
  obtain ⟨en, engine, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have kept : s₁.u = st.u := by
    unfold nbe.Store.new_local_context at localAt
    iterate 3 obtain ⟨value, step, localAt⟩ := bind_eq_ok localAt
    cases Result.ok_injective localAt
    rfl
  unfold nbe.Engine.new at engine
  unwind engine using [keepVerdictsUniverses]
  all_goals
    cases Result.ok_injective engine
    exact Eq.trans ‹_ = s₁.u› kept

/-- A fresh checker on a represented input replays with the source token and is recorded and well formed. -/
private theorem quotientCheckerNewRun
    {s : parse.Input} {rows : U32 → Option env.Decl} {params : alloc.vec.Vec U32}
    {st : nbe.Store} {ck : check.Checker} {owner : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepPhysFailed s rows)
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.new s.t s.env synthetic.Context.LIVE st params).eval
      (Twin.Body.Kernel.check.Checker.new s.t s.env synthetic.Context.LIVE st params).entry q = .ok (ck, rest)) :
    ∃ src, check.Checker.new s.t s.env synthetic.Context.LIVE st params = .ok src ∧
      CheckerEqModToken ck src ∧ RecordedModeOK ck.en ∧ EvalTransferWF ck.en ∧
      ck.en.t = s.t ∧ ck.en.env = s.env := by
  obtain ⟨used, split, usedLegal, newRun⟩ := eval_to_consumed _ legal run
  have unpackedMap := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨src, built, token, ready, terms, environment⟩ := checker_new_sim
    (fun live fm packed => by
      change s.env.name_map.flat = some fm at packed
      rw [unpackedMap] at packed
      cases packed) usedLegal newRun
  have sourceU := quotientCheckerNewUniverses built
  have sameU : ck.en.s.u = src.en.s.u := by rw [token.1]
  have store := defaultStoreUniverseSource defaulted
  refine ⟨src, built, token, ready, ?_, terms, environment⟩
  exact EvalTransferWF.of_repPhysFailed terms environment phys
    ((sameU.trans sourceU).symm ▸ (Layered.Nbe.Physical.universes_default_wf store).mem)
    ((sameU.trans sourceU).symm ▸ Layered.Nbe.universes_default_uFlat store)

/-- The failed physical representation of a represented input with grown terms. -/
private theorem QuotTerms.phys {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {t : term.Terms}
    (hrep : Rep s k g ctr) (state : QuotTerms s t) : RepPhysFailed { s with t } g.rows :=
  RepPhysFailed.of_terms_backing hrep.2.2.1.core state.terms state.names state.pref state.backing

private theorem QuotTerms.level {s : parse.Input} {t out : term.Terms} {p l : U32}
    (state : QuotTerms s t) (bound : p.val < arenaLen s.env.names)
    (run : term.Terms.level t (.Param p) = .ok (l, out)) : QuotTerms s out := by
  obtain ⟨phys, names, pref, levelBound⟩ := terms_level_phys_frame state.terms state.names (u := .Param p) bound run
  exact state.advance phys names pref (terms_level_backing run).2

/-- The signature stage of the primitive check on the generated program: a fresh checker on the input's terms runs
`check_quotient_type`, and its terms return to the input. -/
noncomputable def QuotientReplay.quotientPrimitiveTailBody
    (input : parse.Input) (d : env.Decl) (kind : Str) (quot mk u v : U32) (eq : Option U32) :
    Body pureSignature (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) :=
  ((Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
    Body.lift (.ok (input.t, replacement))).bind fun terms =>
      Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default.bind fun store =>
        (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 d.params)).bind fun params =>
          (Twin.Body.Kernel.check.Checker.new terms.1 input.env synthetic.Context.LIVE store params).bind fun ck =>
            (Body.lift (lift (core.option.Option.unwrap_or eq 0#u32))).bind fun eqKey =>
              (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eqKey u v).bind fun out =>
                Body.lift do
                  let (t, released) ← out.2.into_parts
                  .ok (out.1, { input with t }))

/-- The signature stage of `quotient.check_primitive`. -/
noncomputable def QuotientReplay.quotientPrimitiveTail
    (input : parse.Input) (d : env.Decl) (kind : Str) (quot mk u v : U32) (eq : Option U32) :
    Result (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) := do
  let (t, replacement) ← core.mem.take term.Terms.Insts.CoreDefaultDefault input.t
  let store ← nbe.Store.Insts.CoreDefaultDefault.default
  let params ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
  let ck ← check.Checker.new t input.env synthetic.Context.LIVE store params
  let eqKey ← lift (core.option.Option.unwrap_or eq 0#u32)
  let (r, checked) ← quotient.check_quotient_type ck d kind quot mk eqKey u v
  let (t, store) ← checked.into_parts
  .ok (r, { input with t })

/-- An accepting run of the primitive check's signature stage replays with the source token. -/
private theorem quotientPrimitiveTailAcceptedSrc
    {input output : parse.Input} {d : env.Decl} {kind : Str} {quot mk u v : U32} {eq : Option U32}
    {rows : U32 → Option env.Decl} {owner : Option InputId} {q rest : Cursor pureSignature}
    (phys : RepPhysFailed input rows) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientPrimitiveTailBody input d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody input d kind quot mk u v eq).entry q = .ok ((.Ok (), output), rest)) :
    quotientPrimitiveTail input d kind quot mk u v eq = .ok (.Ok (), output) := by
  unfold quotientPrimitiveTailBody at run
  unfold quotientPrimitiveTail
  obtain ⟨terms, cursor, takeTerms, run⟩ := body_bind_ok run
  obtain ⟨value, cursor, makeTerms, takeTerms⟩ := body_bind_ok takeTerms
  have termSource := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
  have legal := quotientSourceRest legal makeTerms
  have legal := quotientSourceRest legal takeTerms
  have termsEq := Result.ok_injective (body_lift_ok takeTerms).1
  subst terms
  simp only [core.mem.take, termSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨store, cursor, makeStore, run⟩ := body_bind_ok run
  have storeSource := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
  have legal := quotientSourceRest legal makeStore
  rw [storeSource, bind_ok]
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  rw [cloned, bind_ok]
  obtain ⟨ck, cursor, opened, run⟩ := body_bind_ok run
  have legal' := quotientSourceRest legal opened
  obtain ⟨ck₀, ck₀At, token, ready, wf, ckTerms, ckEnv⟩ := quotientCheckerNewRun phys storeSource legal opened
  obtain ⟨eqKey, optionAt, run⟩ := body_bind_lift_ok run
  rw [ck₀At, bind_ok, optionAt, bind_ok]
  obtain ⟨⟨status, checked⟩, cursor, check, run⟩ := body_bind_ok run
  obtain ⟨finish, consumed⟩ := body_lift_ok run
  unfold Kernel.check.Checker.into_parts nbe.Engine.into_parts at finish
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  rw [checkerEqModToken_eq_withToken token]
  obtain ⟨out₀, typeAt, related⟩ := quotientCheckTypeAcceptedSrc ck₀.en.budget.cancel wf ready legal' check
  rw [typeAt, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, Kernel.check.Checker.into_parts, nbe.Engine.into_parts, bind_ok]
  rw [congrArg nbe.Engine.t related.1]

/-- Every returning run of the primitive check's signature stage, cancellation included, grows only the terms of
its input and keeps their physical invariants. -/
private theorem quotientPrimitiveTailFrame
    {s output : parse.Input} {t : term.Terms} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk u v : U32} {eq : Option U32} {r : QuotVerdict}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (state : QuotTerms s t)
    (ty : d.ty.val < termLen s.t.scope)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientPrimitiveTailBody { s with t } d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody { s with t } d kind quot mk u v eq).entry q = .ok ((r, output), rest)) :
    output = { s with t := output.t } ∧ QuotTerms s output.t := by
  have phys := state.phys hrep
  unfold quotientPrimitiveTailBody at run
  obtain ⟨terms, cursor, takeTerms, run⟩ := body_bind_ok run
  obtain ⟨value, cursor, makeTerms, takeTerms⟩ := body_bind_ok takeTerms
  have legal := quotientSourceRest legal makeTerms
  have legal := quotientSourceRest legal takeTerms
  have termsEq := Result.ok_injective (body_lift_ok takeTerms).1
  subst terms
  obtain ⟨store, cursor, makeStore, run⟩ := body_bind_ok run
  have storeSource := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
  have legal := quotientSourceRest legal makeStore
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, cursor, opened, run⟩ := body_bind_ok run
  have legal' := quotientSourceRest legal opened
  obtain ⟨ck₀, ck₀At, token, ready, wf, ckTermsAt, ckEnvAt⟩ := quotientCheckerNewRun phys storeSource legal opened
  have ckTerms : ck.en.t = t := ckTermsAt
  have ckEnv : ck.en.env = s.env := ckEnvAt
  have paramsAt : ∀ p ∈ params.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact paramsBound
  obtain ⟨srcPhys, srcTerms, srcEnv⟩ := quotientCheckerNew phys.terms phys.termNames phys.envRows phys.envNames phys.keys
    storeSource paramsAt ck₀At
  have ckPhys : EnginePhysOK g.rows ck.en := srcPhys.of_eqModToken token.1
  obtain ⟨eqKey, optionAt, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨status, checked⟩, cursor, check, run⟩ := body_bind_ok run
  obtain ⟨finish, consumed⟩ := body_lift_ok run
  unfold Kernel.check.Checker.into_parts nbe.Engine.into_parts at finish
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  have replay : TermReplayOK ck.en.t := ckTerms ▸ TermReplayOK.fromPhys phys
  have tyIn : d.ty.val < termLen ck.en.t.scope := by
    rw [ckTerms]
    exact ty.trans_le (termLen_le_of_prefix hrep.2.2.1.core.terms.store.terms.store
      state.terms.store.terms.store state.pref)
  have eqIn : kind = toStr "lift" → eqKey.val < arenaLen ck.en.env.names := by
    intro isLift
    rw [ckEnv]
    cases eq with
    | none =>
      have zero : eqKey = 0#u32 := (Result.ok_injective optionAt).symm
      exact zero ▸ quotientNameBound phys.keys (.root phys.keys.tables.2.2.2.1)
    | some e =>
      have same : eqKey = e := (Result.ok_injective optionAt).symm
      exact same ▸ eqBound e rfl
  obtain ⟨checkedPhys, pref, keptEnv, backing⟩ := quotientCheckTypeFrame wf ready ckPhys replay tyIn
    (ckEnv ▸ quotBound) (ckEnv ▸ mkBound) eqIn legal' check
  refine ⟨rfl, state.advance checkedPhys.terms.terms ?_ (ckTerms ▸ pref) (ckTerms ▸ backing)⟩
  have named := checkedPhys.names.tNames
  rwa [keptEnv, ckEnv] at named

/-- The equality check of the primitive stage keeps the grown terms of a represented input physical. -/
private theorem quotientEqTerms {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {t : term.Terms}
    {key eu formerKey ctorKey : U32} {former ctor : env.Decl}
    {params : alloc.vec.Vec U32} {st : nbe.Store} {ck checked : check.Checker} {status : QuotVerdict}
    (hrep : Rep s k g ctr) (state : QuotTerms s t) (eqBound : key.val < arenaLen s.env.names)
    (levelBound : eu.val < arenaLen t.u.levels)
    (formerRead : env.Environment.get s.env formerKey = .ok (.Ok former))
    (ctorRead : env.Environment.get s.env ctorKey = .ok (.Ok ctor))
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (cloned : alloc.vec.CloneVec.clone core.clone.CloneU32 former.params = .ok params)
    (opened : check.Checker.new t s.env synthetic.Context.LIVE st params = .ok ck)
    (call : quotient.check_eq ck key eu former ctor = .ok (status, checked)) :
    QuotTerms s checked.en.t := by
  have phys := state.phys hrep
  have formerAt := (env_get_rows phys.envRows _ _).mp formerRead
  have ctorAt := (env_get_rows phys.envRows _ _).mp ctorRead
  have paramsAt : ∀ p ∈ params.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact (phys.envNames _ _ formerAt).2.1
  obtain ⟨pre, termsAtIn, envAtIn⟩ :=
    quotientCheckerNew phys.terms phys.termNames phys.envRows phys.envNames phys.keys defaulted paramsAt opened
  have termsAt : ck.en.t = t := termsAtIn
  have envAt : ck.en.env = s.env := envAtIn
  have ctorBound := (phys.envHandles _ _ ctorAt).1
  obtain ⟨rawFormer, denFormer⟩ := phys.terms.store.terms.decodes _ (phys.envHandles _ _ formerAt).1
  obtain ⟨rawCtor, denCtor⟩ := phys.terms.store.terms.decodes _ ctorBound
  obtain ⟨post, pref, keptEnv, backing, meaning⟩ :=
    quotientEqPhysical pre (envAt.symm ▸ eqBound) (termsAt.symm ▸ ctorBound)
      (termsAt.symm ▸ levelBound) (termsAt.symm ▸ denFormer) (termsAt.symm ▸ denCtor) call
  have named := post.names.tNames
  rw [keptEnv, envAt] at named
  exact state.advance post.terms.terms named (termsAt ▸ pref) (termsAt ▸ backing)

/-- A returning run of the primitive check either agrees with the source or reached its signature stage, whose
result the source then returns. -/
private def QuotPrimReach (owner : Option InputId) (s : parse.Input) (d : env.Decl) (kind : Str) (quot mk : U32)
    (eq : Option U32) (r : QuotVerdict) (out : parse.Input) (y : Result (QuotVerdict × parse.Input)) : Prop :=
  y = .ok (r, out) ∨
  ∃ (t : term.Terms) (u v : U32) (q' rest' : Cursor pureSignature),
    QuotTerms s t ∧ AllReplies (LegalReply pureClosures owner) q' ∧
    (quotientPrimitiveTailBody { s with t } d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody { s with t } d kind quot mk u v eq).entry q' = .ok ((r, out), rest') ∧
    ∀ r' out', quotientPrimitiveTail { s with t } d kind quot mk u v eq = .ok (r', out') → y = .ok (r', out')

private theorem QuotPrimReach.bind {α : Type} {owner : Option InputId} {s : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32} {r : QuotVerdict} {out : parse.Input}
    {x : Result α} {f : α → Result (QuotVerdict × parse.Input)} {a : α} {P : Prop}
    (head : x = .ok a ∧ P) (tail : P → QuotPrimReach owner s d kind quot mk eq r out (f a)) :
    QuotPrimReach owner s d kind quot mk eq r out (Aeneas.Std.bind x f) := by
  rw [head.1, bind_ok]
  exact tail head.2

local macro "quotient_gate_return " run:term : tactic => `(tactic| (
  have returned := (body_lift_ok $run).1
  refine ⟨returned, ?_⟩
  first
   | (obtain ⟨value, step, returned⟩ := Leap.Refinement.Fixpoint.bind_eq_ok returned
      cases Result.ok_injective returned <;> trivial)
   | (cases Result.ok_injective returned <;> trivial)
))

set_option hygiene false in
local macro "quotient_gate_guard " test:term : tactic => `(tactic| (
  by_cases refused : $test
  · rw [ite_eq_left refused]
    have refusedRun := (body_dite_pos refused).symm.trans eqRun
    quotient_gate_return refusedRun
  rw [ite_eq_right refused]
  replace eqRun := (body_dite_neg refused).symm.trans eqRun
))

set_option maxHeartbeats 5500000 in
-- The replay walks the arity, prerequisite and equality stages and each of their refusals.
/-- A returning run of the primitive check on a represented input replays its universe arity, prerequisite and
equality stages with the source, up to the signature stage. -/
private theorem quotientPrimitiveReach
    {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32} {r : QuotVerdict}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).entry q = .ok ((r, out), rest)) :
    QuotPrimReach owner s d kind quot mk eq r out (quotient.check_primitive s d kind quot mk eq) := by
  have phys := hrep.2.2.1.core
  have declsNone := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
  have declsFlat : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro fm flat
    change s.env.decls.flat = some fm at flat
    rw [declsNone] at flat
    cases flat
  rw [Twin.Body.Kernel.quotient.check_primitive.eq_body] at run
  unfold quotient.check_primitive
  obtain ⟨isLift, liftAt, run⟩ := body_bind_lift_ok run
  rw [liftAt, bind_ok]
  obtain ⟨count, countAt, run⟩ := body_bind_lift_ok run
  rw [countAt, bind_ok]
  by_cases wrongCount : (d.params.len != count) = true
  · replace run := (body_dite_pos wrongCount).symm.trans run
    rw [ite_eq_left wrongCount]
    exact .inl (body_lift_ok run).1
  rw [ite_eq_right wrongCount]
  replace run := (body_dite_neg wrongCount).symm.trans run
  obtain ⟨p, param, run⟩ := body_bind_lift_ok run
  rw [param, bind_ok]
  have start := QuotTerms.start phys.terms phys.termNames
  obtain ⟨⟨u, t⟩, cursor, firstLevel, run⟩ := body_bind_ok run
  obtain ⟨firstAt, firstReplay⟩ := TermReplayOK.level_src (TermReplayOK.fromPhys phys) legal firstLevel
  rw [firstAt, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := quotientSourceRest legal firstLevel
  have firstState := start.level (paramsBound p (List.mem_of_getElem? (Layered.Check.ModuleCodec.vector_index_at param))) firstAt
  obtain ⟨⟨t₁, v⟩, cursor, secondLevel, run⟩ := body_bind_ok run
  have nextLegal := quotientSourceRest legal secondLevel
  refine QuotPrimReach.bind (a := (t₁, v)) (P := QuotTerms s t₁) ?_ ?_
  · by_cases two : count = 2#usize
    · rw [ite_eq_left two]
      replace secondLevel := (body_dite_pos two).symm.trans secondLevel
      obtain ⟨p₂, param₂, secondLevel⟩ := body_bind_lift_ok secondLevel
      rw [param₂, bind_ok]
      obtain ⟨⟨idx, t₂⟩, cursor, second, finish⟩ := body_bind_ok secondLevel
      obtain ⟨secondAt, secondReplay⟩ := TermReplayOK.level_src (TermReplayOK.fromPhys (firstState.phys hrep)) legal second
      rw [secondAt, bind_ok]
      have returned := (body_lift_ok finish).1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
      exact ⟨rfl, firstState.level (paramsBound p₂ (List.mem_of_getElem? (Layered.Check.ModuleCodec.vector_index_at param₂))) secondAt⟩
    · rw [ite_eq_right two]
      replace secondLevel := (body_dite_neg two).symm.trans secondLevel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok secondLevel).1)
      exact ⟨rfl, firstState⟩
  · intro staged
    simp only [Aeneas.Std.uncurry_apply_pair]
    have legal := nextLegal
    obtain ⟨isMember, classify, run⟩ := body_bind_lift_ok run
    rw [classify, bind_ok]
    obtain ⟨gate, cursor, familyRun, run⟩ := body_bind_ok run
    have later := quotientSourceRest legal familyRun
    refine QuotPrimReach.bind (a := gate) (P := True) ?_ ?_
    · by_cases check : isMember = true
      · rw [ite_eq_left check]
        replace familyRun := (body_dite_pos check).symm.trans familyRun
        obtain ⟨found, cursor, read, finish⟩ := body_bind_ok familyRun
        have source := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
        rw [source, bind_ok]
        exact ⟨(body_lift_ok finish).1, trivial⟩
      · rw [ite_eq_right check]
        exact ⟨(body_lift_ok ((body_dite_neg check).symm.trans familyRun)).1, trivial⟩
    · intro gated
      cases gate with
      | inr refused => exact .inl (body_lift_ok run).1
      | inl proceed =>
        cases proceed
        have legal := later
        obtain ⟨value, liftAgain, run⟩ := body_bind_lift_ok run
        cases Result.ok_injective (liftAgain.symm.trans liftAt)
        simp only [bind_ok]
        obtain ⟨needsCtor, classify, run⟩ := body_bind_lift_ok run
        rw [classify, bind_ok]
        obtain ⟨gate, cursor, ctorRun, run⟩ := body_bind_ok run
        have later := quotientSourceRest legal ctorRun
        refine QuotPrimReach.bind (a := gate) (P := True) ?_ ?_
        · by_cases check : needsCtor = true
          · rw [ite_eq_left check]
            replace ctorRun := (body_dite_pos check).symm.trans ctorRun
            obtain ⟨found, cursor, read, finish⟩ := body_bind_ok ctorRun
            have source := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
            rw [source, bind_ok]
            exact ⟨(body_lift_ok finish).1, trivial⟩
          · rw [ite_eq_right check]
            exact ⟨(body_lift_ok ((body_dite_neg check).symm.trans ctorRun)).1, trivial⟩
        · intro gated
          cases gate with
          | inr refused => exact .inl (body_lift_ok run).1
          | inl proceed =>
            cases proceed
            have legal := later
            obtain ⟨gate, cursor, eqRun, run⟩ := body_bind_ok run
            have later := quotientSourceRest legal eqRun
            refine QuotPrimReach.bind (a := gate)
              (P := match gate with
                | .inl (t₂, chosen) => QuotTerms s t₂ ∧ chosen = eq
                | .inr refused => True) ?_ ?_
            · cases eq with
              | none =>
                have returned := (body_lift_ok eqRun).1
                cases Result.ok_injective returned
                exact ⟨rfl, staged, rfl⟩
              | some eqKey =>
                try dsimp only
                obtain ⟨found, cursor, read, eqRun⟩ := body_bind_ok eqRun
                have formerAt := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
                have legal := quotientSourceRest legal read
                rw [formerAt, bind_ok]
                cases found with
                | Err err => quotient_gate_return eqRun
                | Ok info =>
                  clear later run
                  rcases info with ⟨eqName, eqParams, eqTy, familyKind, eqUnsafe, eqPartial, eqIdentity⟩
                  cases familyKind <;> (try dsimp only at eqRun ⊢)
                  all_goals try quotient_gate_return eqRun
                  case Inductive params fields ctors types positions nested all refineCount reflexive =>
                    by_cases paramsAt : params.val = 2
                    · replace eqRun := (body_dite_pos paramsAt).symm.trans eqRun
                      simp only [paramsAt]
                      by_cases fieldsAt : fields.val = 1
                      · replace eqRun := (body_dite_pos fieldsAt).symm.trans eqRun
                        simp only [fieldsAt]
                        obtain ⟨value, sliceAt, eqRun⟩ := body_bind_lift_ok eqRun
                        rw [sliceAt, bind_ok]
                        obtain ⟨different, membersAt, eqRun⟩ := body_bind_lift_ok eqRun
                        rw [membersAt, bind_ok]
                        quotient_gate_guard (different = true)
                        quotient_gate_guard ((nested != 0#usize) = true)
                        quotient_gate_guard ((eqParams.len != 1#usize) = true)
                        quotient_gate_guard ((ctors.len != 1#usize) = true)
                        obtain ⟨value, ctorAt, eqRun⟩ := body_bind_lift_ok eqRun
                        rw [ctorAt, bind_ok]
                        obtain ⟨ctorRead, cursor, read, eqRun⟩ := body_bind_ok eqRun
                        have ctorAt := env.Environment.get_src declsFlat phys.keys.tables.1 legal read
                        have legal := quotientSourceRest legal read
                        rw [ctorAt, bind_ok]
                        cases ctorRead with
                        | Err err => quotient_gate_return eqRun
                        | Ok ctor =>
                          obtain ⟨⟨shapeRow, shape⟩, shapeAt, eqRun⟩ := body_bind_lift_ok eqRun
                          dsimp only
                          rw [shapeAt, bind_ok]
                          cases shape with
                          | false => quotient_gate_return eqRun
                          | true =>
                            have actual : shapeRow = ctor := by
                              clear * - shapeAt
                              unwind shapeAt
                              all_goals first | (cases Result.ok_injective shapeAt; rfl) | cases Result.ok_injective shapeAt
                            subst shapeRow
                            simp only [Aeneas.Std.uncurry_apply_pair] at eqRun ⊢
                            quotient_gate_guard (eqUnsafe = true)
                            quotient_gate_guard (eqPartial = true)
                            quotient_gate_guard (ctor.unsafe_ = true)
                            quotient_gate_guard (ctor.partial = true)
                            obtain ⟨p, param, eqRun⟩ := body_bind_lift_ok eqRun
                            rw [param, bind_ok]
                            obtain ⟨⟨eu, t₂⟩, cursor, level, eqRun⟩ := body_bind_ok eqRun
                            obtain ⟨levelAt, levelReplay⟩ := TermReplayOK.level_src (TermReplayOK.fromPhys (staged.phys hrep))
                              legal level
                            have legal := quotientSourceRest legal level
                            rw [levelAt, bind_ok]
                            simp only [Aeneas.Std.uncurry_apply_pair]
                            have foundRow := (env_get_rows phys.envRows _ _).mp formerAt
                            have bounded := (phys.envNames _ _ foundRow).2.1 p
                              (List.mem_of_getElem? (Layered.Check.ModuleCodec.vector_index_at param))
                            have levelState := staged.level bounded levelAt
                            have levelBound := (terms_level_phys_frame (u := .Param p) staged.terms
                              staged.names bounded levelAt).2.2.2
                            obtain ⟨taken, cursor, takeRun, eqRun⟩ := body_bind_ok eqRun
                            obtain ⟨replacement, cursor, makeTerms, takeRun⟩ := body_bind_ok takeRun
                            have termsAt := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
                            have legal := quotientSourceRest (quotientSourceRest legal makeTerms) takeRun
                            have takenAt := Result.ok_injective (body_lift_ok takeRun).1
                            subst taken
                            simp only [core.mem.take, termsAt, bind_ok, Aeneas.Std.uncurry_apply_pair]
                            obtain ⟨store, cursor, makeStore, eqRun⟩ := body_bind_ok eqRun
                            have storeAt := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
                            have legal := quotientSourceRest legal makeStore
                            rw [storeAt, bind_ok]
                            obtain ⟨params, cloned, eqRun⟩ := body_bind_lift_ok eqRun
                            rw [cloned, bind_ok]
                            obtain ⟨ck, cursor, opened, eqRun⟩ := body_bind_ok eqRun
                            have legal' := quotientSourceRest legal opened
                            obtain ⟨src, openedAt, tok, mode, wf, srcTerms, srcEnv⟩ :=
                              quotientCheckerNewRun (s := { s with t := t₂ }) (levelState.phys hrep) storeAt legal opened
                            rw [openedAt, bind_ok, checkerEqModToken_eq_withToken tok]
                            obtain ⟨⟨status, checked⟩, cursor, eqCheck, eqRun⟩ := body_bind_ok eqRun
                            have checkedAt := quotientCheckEqSrc src.en.budget.cancel wf mode legal' eqCheck
                            rw [checkedAt, bind_ok]
                            have source := checkedAt
                            rw [← checkerEqModToken_eq_withToken tok] at source
                            have after := quotientEqTerms hrep levelState (eqBound eqKey rfl) levelBound formerAt
                              ctorAt storeAt cloned openedAt source
                            have returned := (body_lift_ok eqRun).1
                            cases status <;>
                              simp only [Kernel.check.Checker.into_parts, nbe.Engine.into_parts,
                                Aeneas.Std.uncurry_apply_pair, bind_ok] at returned ⊢
                            all_goals cases Result.ok_injective returned
                            · exact ⟨rfl, after, rfl⟩
                            · exact ⟨rfl, trivial⟩
                      · replace eqRun := (body_dite_neg fieldsAt).symm.trans eqRun
                        split <;> first | contradiction | quotient_gate_return eqRun
                    · replace eqRun := (body_dite_neg paramsAt).symm.trans eqRun
                      split <;> first | contradiction | quotient_gate_return eqRun
            · intro post
              cases gate with
              | inr refused => exact .inl (body_lift_ok run).1
              | inl passed =>
                obtain ⟨t₂, resolved⟩ := passed
                obtain ⟨state, chosen⟩ := post
                subst resolved
                exact .inr ⟨t₂, u, v, _, _, state, later, run, fun verdict output h => h⟩

/-- The run of the primitive check on a represented input satisfies the conclusion of the source simulation: an
accepting or refusing run that the source replays applies `quotient_check_primitive_sim`, and a run whose signature
stage refuses, cancellation included, keeps the input represented with grown terms. -/
private theorem quotientPrimitiveRun {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {sig : Model.Signature} {qk : Model.QuotKind} {quotNm mkNm : Model.Name} {r : QuotVerdict}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hsig : DenotesSig s d sig)
    (hdH : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).entry q = .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    (r = .Ok () →
      Rep s' k g ctr ∧
      sig.params.length = Model.quotArity qk ∧
      (∀ e eqNm, eq = some e → DenotesName s e eqNm →
        Model.HasCanonicalEqAt eqNm (Model.logical k.entries) ∧
        sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params) ∧
      (kind ≠ toStr "type" → ∃ q, g.rows quot = some q ∧ q.kind = .Quot "type" ∧
        q.unsafe_ = false ∧ q.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ q, g.rows mk = some q ∧ q.kind = .Quot "ctor" ∧
        q.unsafe_ = false ∧ q.«partial» = false)) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  have keys := hrep.2.2.1.core.keys
  have replayed : quotient.check_primitive s d kind quot mk eq = .ok (r, s') ∨
      (∃ err, r = .Err err) ∧ s' = { s with t := s'.t } ∧ QuotTerms s s'.t := by
    rcases quotientPrimitiveReach hrep hdH.2.2.1 heq legal run with direct |
      ⟨t, u, v, q', rest', state, legal', tail, compose⟩
    · exact .inl direct
    · cases r with
      | Ok accepted =>
        cases accepted
        exact .inl (compose _ _ (quotientPrimitiveTailAcceptedSrc (state.phys hrep) legal' tail))
      | Err err =>
        exact .inr ⟨⟨err, rfl⟩, quotientPrimitiveTailFrame hrep state hdH.1.1 (quotientNameBound keys hquot)
          (quotientNameBound keys hmk) heq hdH.2.2.1 legal' tail⟩
  rcases replayed with source | ⟨⟨err, refusal⟩, shape, state⟩
  · obtain ⟨grow, envEq, accepted, refused⟩ :=
      quotient_check_primitive_sim hrep hinv hsig hdH hquot hmk heq hkind source
    refine ⟨grow, envEq, fun acceptedOk => ?_, refused⟩
    obtain ⟨rep', arity, canon⟩ := accepted acceptedOk
    subst acceptedOk
    obtain ⟨family, ctor⟩ := quotient_primitive_prerequisites hrep.2.2.1.core.envRows source
    exact ⟨rep', arity, canon, family, ctor⟩
  · subst refusal
    obtain ⟨grow, rep'⟩ := state.rep hrep
    rw [shape]
    refine ⟨grow, rfl, ?_, fun err refusal => quotientFailCore grow rep'⟩
    intro accepted
    cases accepted

/-- The primitive check run at a fixed cursor, as a function of its arguments. -/
private noncomputable def quotientPrimitiveAt (q : Cursor pureSignature)
    (s : parse.Input) (d : env.Decl) (kind : Str) (quot mk : U32) (eq : Option U32) :
    Result (QuotVerdict × parse.Input) :=
  Aeneas.Std.bind ((Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).eval
    (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).entry q) fun p => .ok p.1

private theorem quotientPrimitiveAt_sound {owner : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q) :
    QuotientPrimitiveSound (quotientPrimitiveAt q) := by
  intro s s' k g ctr d kind quot mk eq sig qk quotNm mkNm r hrep hinv hsig hdH hquot hmk heq hkind call
  unfold quotientPrimitiveAt at call
  obtain ⟨⟨⟨verdict, output⟩, rest⟩, run, returned⟩ := bind_eq_ok call
  cases Result.ok_injective returned
  exact quotientPrimitiveRun hrep hinv hsig hdH hquot hmk heq hkind legal run

/-- The flat bases a name lookup or interning reads. -/
private def QuotNameBasesOK (ev : env.Environment) : Prop :=
  FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names.base ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base ∧
  (∀ fm, ev.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) ∧
  (∀ fm, ev.name_map.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)

private theorem QuotNameBasesOK.of_phys {s : parse.Input} {rows : U32 → Option env.Decl}
    (phys : RepPhysFailed s rows) : QuotNameBasesOK s.env := by
  have internNone := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.1
  have mapNone := phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨phys.keys.tables.1.base, phys.keys.tables.2.1.base, ?_, ?_⟩
  · intro fm flat
    rw [internNone] at flat
    cases flat
  · intro fm flat
    rw [mapNone] at flat
    cases flat

private theorem quotient_name_loop_src {owner : Option InputId}
    {ev : env.Environment} {text : Str} {bytes : Slice U8} {pre : U32}
    {start index : Usize} {q rest : Cursor pureSignature} {out : U32 × env.Environment}
    (backing : QuotNameBasesOK ev) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.env.Environment.name_loop text ev bytes pre start index).eval
      (Twin.Body.Kernel.env.Environment.name_loop text ev bytes pre start index).entry q = .ok (out, rest)) :
    env.Environment.name_loop text ev bytes pre start index = .ok out := by
  rw [Twin.Body.Kernel.env.Environment.name_loop.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun index (a : Str × env.Environment × Slice U8 × U32 × Usize × Usize) q result rest =>
      (∃ front, q = front ++ rest) ∧ (QuotNameBasesOK a.2.1 →
      AllReplies (LegalReply pureClosures owner) q →
      env.Environment.name_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2 = .ok result))
    _ ?_ () (text, ev, bytes, pre, start, index) q out rest run).2 backing legal
  intro index ⟨text, ev, bytes, pre, start, index⟩ calls ih q out rest run
  have prefixOf := fun c a q r rest run => (ih c a q r rest run).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro backing legal
  rw [env.Environment.name_loop.eq_def]
  dsimp only at run ⊢
  by_cases more : index ≤ bytes.len
  · rw [ite_eq_left more]
    replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨part, partAt, run⟩ := bind_lift_ok run
    refine Layered.Check.bind_ok_of partAt ?_
    obtain ⟨⟨next, key, start'⟩, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨consumedPrefix, split⟩ := member_prefix prefixOf _ _ step
    have later := allReplies_suffix (split ▸ legal)
    refine Layered.Check.bind_ok_step (P := fun step => QuotNameBasesOK step.1) (a := (next, key, start')) ?_ ?_
    · cases part with
      | inr saved =>
        have result := (MBody.evalWith_lift_ok step).1
        refine ⟨result, ?_⟩
        split at partAt
        · cases Result.ok_injective partAt
        · obtain ⟨value, step, partAt⟩ := bind_eq_ok partAt
          split at partAt
          · cases Result.ok_injective partAt
          · cases Result.ok_injective partAt
            cases Result.ok_injective result
            exact backing
      | inl complete =>
        cases complete
        obtain ⟨⟨mid, key⟩, cursor, place, step⟩ := MBody.evalWith_bind_ok step
        change Aeneas.Std.bind
          (if index > start then do
            let part ← Str.Insts.CoreOpsIndexIndex.index
              core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr text { start, «end» := index }
            let (n, env) ← ev.str_name pre part
            .ok (env, n)
          else .ok (ev, pre)) _ = .ok (next, _, start') ∧ QuotNameBasesOK next
        refine Layered.Check.bind_ok_path (P := fun p : env.Environment × U32 => QuotNameBasesOK p.1)
          (Q := fun p : env.Environment × U32 × Usize => QuotNameBasesOK p.1) (a := (mid, key)) ?_ ?_
        · by_cases nonempty : index > start
          · rw [ite_eq_left nonempty]
            replace place := (evalWith_dite_pos nonempty).symm.trans place
            obtain ⟨value, sliceAt, place⟩ := bind_lift_ok place
            obtain ⟨⟨key', interned⟩, cursor, intern, place⟩ := bind_body_ok place
            have source := env.Environment.str_name_src backing.1 backing.2.1 backing.2.2.1
              backing.2.2.2 legal intern
            have result := (MBody.evalWith_lift_ok place).1
            cases Result.ok_injective result
            exact ⟨Layered.Check.bind_ok_of sliceAt (Layered.Check.bind_ok_of source rfl),
              nameBacking_reads (str_name_backing source) backing.1 backing.2.1 backing.2.2.1 backing.2.2.2⟩
          · rw [ite_eq_right nonempty]
            have result := (MBody.evalWith_lift_ok ((evalWith_dite_neg nonempty).symm.trans place)).1
            cases Result.ok_injective result
            exact ⟨rfl, backing⟩
        · intro midBacking
          have result := (MBody.evalWith_lift_ok step).1
          refine ⟨result, ?_⟩
          obtain ⟨value, step, result⟩ := bind_eq_ok result
          cases Result.ok_injective result
          exact midBacking
    · intro nextBacking
      obtain ⟨value, advance, run⟩ := bind_lift_ok run
      exact Layered.Check.bind_ok_of advance ((ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 nextBacking later)
  · rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1

/-- Transfer a spelling lookup and name interning on unpacked name tables. -/
private theorem quotient_env_name_src {owner : Option InputId} {ev : env.Environment} {text : Str}
    {q rest : Cursor pureSignature} {out : U32 × env.Environment}
    (backing : QuotNameBasesOK ev) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.env.Environment.name ev text).eval
      (Twin.Body.Kernel.env.Environment.name ev text).entry q = .ok (out, rest)) :
    env.Environment.name ev text = .ok out := by
  rw [Twin.Body.Kernel.env.Environment.name.eq_body] at run
  unfold env.Environment.name
  obtain ⟨m, mapAt, run⟩ := body_bind_lift_ok run
  have mapEq : m = ev.name_map.deref := (Result.ok_injective mapAt).symm
  subst m
  obtain ⟨found, cursor, read, run⟩ := body_bind_ok run
  have source := Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 backing.2.2.2 legal read
  have legal := quotientSourceRest legal read
  refine Layered.Check.bind_ok_of mapAt (Layered.Check.bind_ok_of source ?_)
  cases found with
  | none =>
    obtain ⟨value, bytes, run⟩ := body_bind_lift_ok run
    exact Layered.Check.bind_ok_of bytes (quotient_name_loop_src backing legal run)
  | some found => exact (body_lift_ok run).1

/-- A prerequisite of a non-root input interns its name and keeps everything else. -/
private theorem quotient_prerequisite_src {owner : Option InputId} {s : parse.Input} {text : Str}
    {q rest : Cursor pureSignature} {key : U32} {out : parse.Input}
    (backing : QuotNameBasesOK s.env) (root : s.root = false)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.prerequisite s text).eval
      (Twin.Body.Kernel.quotient.prerequisite s text).entry q = .ok ((key, out), rest)) :
    quotient.prerequisite s text = .ok (key, out) := by
  rw [Twin.Body.Kernel.quotient.prerequisite.eq_body] at run
  unfold quotient.prerequisite
  obtain ⟨⟨named, ev⟩, cursor, nameRun, run⟩ := body_bind_ok run
  rw [quotient_env_name_src backing legal nameRun, bind_ok]
  obtain ⟨isRoot, rootAt, run⟩ := body_bind_lift_ok run
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [rootAt, bind_ok]
  have notRoot : isRoot = false := by
    have same : (Result.ok s.root : Result Bool) = Result.ok isRoot := rootAt
    exact (Result.ok_injective same).symm.trans root
  subst notRoot
  exact (body_lift_ok ((body_dite_neg Bool.false_ne_true).symm.trans run)).1

/-- Transfer a dependency visibility check outside a module view. -/
private theorem quotient_visibility_src {owner : Option InputId} {s : parse.Input} {n : U32}
    {q rest : Cursor pureSignature} {out : QuotVerdict}
    (names : ArenaWF s.env.names) (idle : s.views.current = none)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.views.Input.check_dependency_visibility s n).eval
      (Twin.Body.Kernel.parse.views.Input.check_dependency_visibility s n).entry q = .ok (out, rest)) :
    parse.views.Input.check_dependency_visibility s n = .ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.check_dependency_visibility.eq_body] at run
  unfold parse.views.Input.check_dependency_visibility
  obtain ⟨visible, cursor, visibleRun, run⟩ := body_bind_ok run
  rw [parse.views.ModuleViews.visible_src (fun current found => by rw [idle] at found; cases found)
    legal visibleRun, bind_ok]
  have legal := quotientSourceRest legal visibleRun
  by_cases shown : visible = true
  · rw [ite_eq_left shown]
    exact (body_lift_ok ((body_dite_pos shown).symm.trans run)).1
  · rw [ite_eq_right shown]
    replace run := (body_dite_neg shown).symm.trans run
    obtain ⟨value, cursor, unknown, run⟩ := body_bind_ok run
    rw [env.Environment.unknown_constant_src names legal unknown, bind_ok]
    exact (body_lift_ok run).1

private theorem quotient_first_constructor_src {owner : Option InputId} {s : parse.Input} {n : U32}
    {q rest : Cursor pureSignature} {out : Option U32}
    (decls : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (names : ArenaWF s.env.names) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.first_constructor s n).eval
      (Twin.Body.Kernel.quotient.first_constructor s n).entry q = .ok (out, rest)) :
    quotient.first_constructor s n = .ok out := by
  rw [Twin.Body.Kernel.quotient.first_constructor.eq_body] at run
  unfold quotient.first_constructor
  obtain ⟨found, cursor, read, run⟩ := body_bind_ok run
  rw [env.Environment.get_src decls names legal read, bind_ok]
  exact (body_lift_ok run).1

/-- Transfer builtin validation of a quotient row: no quotient row reaches a computing reserved check. -/
private theorem builtins.validate_quot_src {ev : env.Environment} {t : term.Terms} {ctx : synthetic.Context}
    {d : env.Decl} {tag : String} {owner : Option InputId} {q rest : Cursor pureSignature}
    {out : QuotVerdict × term.Terms}
    (kindEq : d.kind = .Quot tag) (wf : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.builtins.validate t ev ctx d).eval
      (Twin.Body.Kernel.builtins.validate t ev ctx d).entry q = Result.ok (out, rest)) :
    builtins.validate t ev ctx d = Result.ok out := by
  rw [Twin.Body.Kernel.builtins.validate.eq_body] at run
  rw [builtins.validate.eq_def]
  obtain ⟨names, getNames, run⟩ := body_bind_lift_ok run
  have nameEq : ev.names = names := Result.ok_injective getNames
  subst names
  rw [getNames, bind_ok]
  obtain ⟨index, castName, run⟩ := body_bind_lift_ok run
  rw [castName, bind_ok]
  obtain ⟨value, mid, inspect, run⟩ := body_bind_ok run
  erw [Leap.Host.Accessors.arena_index_transfer .ArcStr wf.base legal inspect, bind_ok]
  obtain ⟨value, nameRef, run⟩ := body_bind_lift_ok run
  rw [nameRef, bind_ok]
  obtain ⟨value, quotRun, run⟩ := body_bind_lift_ok run
  rw [quotRun, bind_ok]
  obtain ⟨value, shapeRun, run⟩ := body_bind_lift_ok run
  rw [shapeRun, bind_ok]
  obtain ⟨route, fromShape, run⟩ := body_bind_lift_ok run
  rw [fromShape, bind_ok]
  cases route with
  | inr refused => exact (body_lift_ok run).1
  | inl shape =>
    dsimp only at run ⊢
    by_cases unsafeFlag : d.unsafe_ = true
    · rw [ite_eq_left unsafeFlag]
      exact (body_lift_ok ((body_dite_pos unsafeFlag).symm.trans run)).1
    rw [ite_eq_right unsafeFlag]
    replace run := (body_dite_neg unsafeFlag).symm.trans run
    by_cases partialFlag : d.partial = true
    · rw [ite_eq_left partialFlag]
      exact (body_lift_ok ((body_dite_pos partialFlag).symm.trans run)).1
    rw [ite_eq_right partialFlag]
    replace run := (body_dite_neg partialFlag).symm.trans run
    cases shape with
    | none => exact (body_lift_ok run).1
    | some shape =>
      obtain ⟨arity, kind⟩ := shape
      simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
      by_cases arityMismatch : (d.params.len != arity) = true
      · erw [ite_eq_left arityMismatch]
        exact (body_lift_ok ((body_dite_pos arityMismatch).symm.trans run)).1
      erw [ite_eq_right arityMismatch]
      replace run := (body_dite_neg arityMismatch).symm.trans run
      obtain ⟨step, midStep, before, run⟩ := body_bind_ok run
      rw [kindEq] at before ⊢
      cases kind <;> dsimp only at before ⊢
      all_goals rw [(body_lift_ok before).1, bind_ok]
      all_goals cases step
      all_goals try exact (body_lift_ok run).1
      all_goals
        have impossible := (body_lift_ok before).1
        unwind impossible
        all_goals cases Result.ok_injective impossible

private theorem quotient_name_cell_src {a : verified_arena.Arena (alloc.sync.Arc Str)} {i : Usize}
    {owner : Option InputId} {q rest : Cursor pureSignature} {v : alloc.sync.Arc Str}
    (base : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a.base)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_3
        a i).eval
      (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_3
        a i).entry q = .ok (v, rest)) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i = .ok v := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_3.eq_body] at run
  exact Leap.Host.Accessors.arena_get_transfer .ArcStr base legal run

private theorem quotientDeclBind {α : Type} {L : Cursor pureSignature → Prop} {x : Result α}
    {F : Cursor pureSignature → (parse.Input → U32 → Str → U32 → Result QuotVerdict) → α →
      Result (QuotVerdict × parse.Input)} {a : α}
    {b : QuotVerdict × parse.Input} {P : Prop}
    (head : x = .ok a ∧ P) (tail : P → ∃ c v, L c ∧ F c v a = .ok b) :
    ∃ c v, L c ∧ Aeneas.Std.bind x (F c v) = .ok b := by
  obtain ⟨c, v, legal, run⟩ := tail head.2
  exact ⟨c, v, legal, by rw [head.1, bind_ok]; exact run⟩

private theorem quotientPrimitiveAt_of {q rest : Cursor pureSignature} {s out : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32} {r : QuotVerdict}
    (run : (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).entry q = .ok ((r, out), rest)) :
    quotientPrimitiveAt q s d kind quot mk eq = .ok (r, out) := by
  unfold quotientPrimitiveAt
  rw [run, bind_ok]

/-- The membership check run at a fixed cursor. -/
private noncomputable def quotientMemberAt (q : Cursor pureSignature) (s : parse.Input) (quot : U32) (kind : Str)
    (display : U32) : Result QuotVerdict :=
  Aeneas.Std.bind ((Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).eval
    (Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).entry q) fun p => .ok p.1

private theorem quotient_insert_src {s out : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    {r : QuotVerdict} {owner : Option InputId} {q rest : Cursor pureSignature}
    (rowsOK : EnvRows s.env rows) (names : ArenaWF s.env.names)
    (noFlat : s.env.decls.flat = none) (nameMapFlat : s.env.name_map.flat = none)
    (idle : s.views.current = none)
    (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok 0#usize)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl s d).eval
      (Twin.Body.Kernel.parse.Input.insert_decl s d).entry q = .ok ((r, out), rest)) :
    s.insert_decl d = .ok (r, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl.eq_body] at run
  rw [parse.Input.insert_decl.eq_def]
  obtain ⟨arc, lifted, run⟩ := body_bind_lift_ok run
  rw [lifted, bind_ok]
  exact insert_decl_arc_idle_src rowsOK names noFlat nameMapFlat idle empty legal run

private theorem quotientMemberAt_of {q rest : Cursor pureSignature} {s : parse.Input} {quot display : U32}
    {kind : Str} {r : QuotVerdict}
    (run : (Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).eval
      (Twin.Body.Kernel.parse.views.Input.check_quotient_member s quot kind display).entry q = .ok (r, rest)) :
    quotientMemberAt q s quot kind display = .ok r := by
  unfold quotientMemberAt
  rw [run, bind_ok]

/-- Every returning run of the primitive check's signature stage changes only the terms of its input. -/
private theorem quotientPrimitiveTailShape {input output : parse.Input} {d : env.Decl} {kind : Str}
    {quot mk u v : U32} {eq : Option U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (run : (quotientPrimitiveTailBody input d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody input d kind quot mk u v eq).entry q = .ok ((r, output), rest)) :
    output = { input with t := output.t } := by
  unfold quotientPrimitiveTailBody at run
  obtain ⟨terms, takenCursor, takeTerms, run⟩ := body_bind_ok run
  obtain ⟨store, storeCursor, makeStore, run⟩ := body_bind_ok run
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  obtain ⟨ck, openedCursor, opened, run⟩ := body_bind_ok run
  obtain ⟨eqKey, optionAt, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨status, checked⟩, checkedCursor, check, run⟩ := body_bind_ok run
  obtain ⟨finish, consumed⟩ := body_lift_ok run
  unfold Kernel.check.Checker.into_parts nbe.Engine.into_parts at finish
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at finish
  obtain ⟨verdictEq, outputEq⟩ := Prod.mk.inj (Result.ok_injective finish)
  rw [← outputEq]

/-- A returning run of the primitive check changes only the terms of its input. -/
private theorem quotientPrimitiveShape {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (hrep : Rep s k g ctr) (paramsBound : ∀ p ∈ d.params.val, p.val < arenaLen s.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive s d kind quot mk eq).entry q = .ok ((r, out), rest)) :
    out = { s with t := out.t } := by
  rcases quotientPrimitiveReach hrep paramsBound eqBound legal run with direct |
    ⟨t, u, v, q', rest', -, -, tail, -⟩
  · exact Layered.Check.quotient_primitive_frame direct
  · have shaped := quotientPrimitiveTailShape tail
    exact shaped

set_option hygiene false in
local macro "declare_return" : tactic => `(tactic| (
  exact ⟨q, fun input' quot' kind' display' => .ok (.Ok ()), legalStart, (body_lift_ok run).1⟩
))

set_option maxHeartbeats 4000000 in
-- The replay walks every stage of the declaration and each of its refusals.
/-- A returning run of `quotient::declare` on a represented input agrees with `quotientDeclareWith` at the primitive
check run on the run's cursor and the membership verdict of the run. -/
private theorem quotientDeclareReplay {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {r : QuotVerdict} {owner : Option InputId} {q rest : Cursor pureSignature}
    {sig : Model.Signature} {tag : String}
    (hrep : Rep s k g ctr) (hsig : DenotesSig s d sig) (kindEq : d.kind = .Quot tag)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.declare s d kind).eval
      (Twin.Body.Kernel.quotient.declare s d kind).entry q = .ok ((r, s'), rest)) :
    ∃ (qP : Cursor pureSignature) (member : parse.Input → U32 → Str → U32 → Result QuotVerdict),
      AllReplies (LegalReply pureClosures owner) qP ∧
      quotientDeclareWith (quotientPrimitiveAt qP) member s d kind = .ok (r, s') := by
  have phys := hrep.2.2.1.core
  have views := hrep.2.2.2.2.1.views
  have root : s.root = false := views.root
  have legalStart := legal
  rw [Twin.Body.Kernel.quotient.declare.eq_body] at run
  unfold quotientDeclareWith
  obtain ⟨closed, cursor, closedRun, run⟩ := body_bind_ok run
  have closedAt := parse.Input.check_closed_src phys.keys.tables.1 phys.terms.store.terms.store.packed legal closedRun
  simp only [closedAt, bind_ok]
  have legal₁ := quotientSourceRest legal closedRun
  cases closed with
  | Err err => declare_return
  | Ok closedOk =>
  obtain ⟨named, namedAt, run⟩ := body_bind_lift_ok run
  simp only [namedAt, bind_ok]
  cases named with
  | Err err => declare_return
  | Ok display =>
  obtain ⟨isRoot, rootAt, run⟩ := body_bind_lift_ok run
  have notRoot : isRoot = false := by
    have same : (Result.ok s.root : Result Bool) = Result.ok isRoot := rootAt
    exact (Result.ok_injective same).symm.trans root
  subst notRoot
  simp only [rootAt, bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨input₁, shown⟩, cursor, displayRun, run⟩ := body_bind_ok run
  obtain ⟨displayEq, consumed⟩ := body_lift_ok ((body_dite_neg Bool.false_ne_true).symm.trans displayRun)
  obtain ⟨inputEq, shownEq⟩ := Prod.mk.inj (Result.ok_injective displayEq).symm
  subst input₁ shown
  have legal := quotientSourceRest legal₁ displayRun
  obtain ⟨names, namesAt, run⟩ := body_bind_lift_ok run
  have namesEq : names = s.env.names := (Result.ok_injective namesAt).symm
  subst namesEq
  simp only [env.Environment.impl.names, bind_ok]
  obtain ⟨index, indexAt, run⟩ := body_bind_lift_ok run
  dsimp only at indexAt
  simp only [indexAt, bind_ok]
  obtain ⟨cell, cursor, cellRun, run⟩ := body_bind_ok run
  have cellAt : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names index = .ok cell :=
    quotient_name_cell_src phys.keys.tables.1.base legal cellRun
  simp only [cellAt, bind_ok]
  have legal := quotientSourceRest legal cellRun
  obtain ⟨spelled, spelledAt, run⟩ := body_bind_lift_ok run
  simp only [spelledAt, bind_ok]
  obtain ⟨mismatch, mismatchAt, run⟩ := body_bind_lift_ok run
  simp only [mismatchAt, bind_ok]
  by_cases wrongName : mismatch = true
  · replace run := (body_dite_pos wrongName).symm.trans run
    simp only [wrongName, ↓reduceIte]
    declare_return
  replace run := (body_dite_neg wrongName).symm.trans run
  simp only [wrongName, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨isType, typeAt, run⟩ := body_bind_lift_ok run
  simp only [typeAt, bind_ok]
  obtain ⟨⟨input₂, quot⟩, cursor, quotRun, run⟩ := body_bind_ok run
  have legal₂ := quotientSourceRest legal quotRun
  refine quotientDeclBind (a := (input₂, quot))
    (P := Rep input₂ k g ctr ∧ ArenasExtend s input₂ ∧ input₂ = { s with env := input₂.env }) ?_ ?_
  · by_cases typeKind : isType = true
    · simp only [typeKind, ↓reduceIte]
      obtain ⟨same, consumed⟩ := body_lift_ok ((body_dite_pos typeKind).symm.trans quotRun)
      obtain ⟨inputEq, quotEq⟩ := Prod.mk.inj (Result.ok_injective same).symm
      subst input₂ quot
      exact ⟨rfl, hrep, ArenasExtend.refl _, rfl⟩
    · simp only [typeKind, Bool.false_eq_true, ↓reduceIte]
      replace quotRun := (body_dite_neg typeKind).symm.trans quotRun
      obtain ⟨⟨quot₁, input₃⟩, cursor, prereqRun, finish⟩ := body_bind_ok quotRun
      have prereqAt := quotient_prerequisite_src (QuotNameBasesOK.of_phys phys) root legal prereqRun
      obtain ⟨same, consumed⟩ := body_lift_ok finish
      obtain ⟨inputEq, quotEq⟩ := Prod.mk.inj (Result.ok_injective same).symm
      subst input₂ quot
      simp only [prereqAt, bind_ok]
      obtain ⟨ev, named, rfl⟩ := quotient_prerequisite_nonroot root prereqAt
      obtain ⟨grow, rep, -⟩ := quotient_plain_name hrep (text := "Quot")
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl named
      exact ⟨rfl, rep, grow, rfl⟩
  intro ⟨rep₂, grow₂, shape₂⟩
  obtain ⟨⟨mk, input₃⟩, cursor, mkRun, run⟩ := body_bind_ok run
  have mkAt := quotient_prerequisite_src (QuotNameBasesOK.of_phys rep₂.2.2.1.core)
    rep₂.2.2.2.2.1.views.root legal₂ mkRun
  simp only [mkAt, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have legal₃ := quotientSourceRest legal₂ mkRun
  obtain ⟨ev₃, named₃, rfl⟩ := quotient_prerequisite_nonroot rep₂.2.2.2.2.1.views.root mkAt
  obtain ⟨grow₃, rep₃, -⟩ := quotient_mk_name rep₂ named₃
  obtain ⟨notType, notTypeAt, run⟩ := body_bind_lift_ok run
  simp only [notTypeAt, bind_ok]
  obtain ⟨gate₁, cursor, gate₁Run, run⟩ := body_bind_ok run
  have legal₄ := quotientSourceRest legal₃ gate₁Run
  refine quotientDeclBind (a := gate₁) (P := ∀ x, gate₁ = .inl x → x = { input₂ with env := ev₃ }) ?_ ?_
  · by_cases other : notType = true
    · simp only [other, ↓reduceIte]
      replace gate₁Run := (body_dite_pos other).symm.trans gate₁Run
      obtain ⟨visible, cursor, visRun, finish⟩ := body_bind_ok gate₁Run
      simp only [quotient_visibility_src rep₃.2.2.1.core.keys.tables.1 rep₃.2.2.2.2.1.views.current legal₃ visRun,
        bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases visible <;> cases Result.ok_injective returned
      rfl
    · simp only [other, Bool.false_eq_true, ↓reduceIte]
      have returned := (body_lift_ok ((body_dite_neg other).symm.trans gate₁Run)).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases Result.ok_injective returned
      rfl
  intro passed₁
  cases gate₁ with
  | inr refused => declare_return
  | inl input₄ =>
  have same₄ := passed₁ input₄ rfl
  subst same₄
  obtain ⟨isLift, liftAt, run⟩ := body_bind_lift_ok run
  simp only [liftAt, bind_ok]
  obtain ⟨needsMk, needsMkAt, run⟩ := body_bind_lift_ok run
  simp only [needsMkAt, bind_ok]
  obtain ⟨gate₂, cursor, gate₂Run, run⟩ := body_bind_ok run
  have legal₅ := quotientSourceRest legal₄ gate₂Run
  refine quotientDeclBind (a := gate₂) (P := True) ?_ ?_
  · by_cases eliminator : needsMk = true
    · simp only [eliminator, ↓reduceIte]
      replace gate₂Run := (body_dite_pos eliminator).symm.trans gate₂Run
      obtain ⟨visible, cursor, visRun, finish⟩ := body_bind_ok gate₂Run
      simp only [quotient_visibility_src rep₃.2.2.1.core.keys.tables.1 rep₃.2.2.2.2.1.views.current legal₄ visRun,
        bind_ok]
      exact ⟨(body_lift_ok finish).1, trivial⟩
    · simp only [eliminator, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(body_lift_ok ((body_dite_neg eliminator).symm.trans gate₂Run)).1, trivial⟩
  intro gated
  cases gate₂ with
  | inr refused => declare_return
  | inl passed₂ =>
  cases passed₂
  obtain ⟨⟨eq, input₅⟩, cursor, eqRun, run⟩ := body_bind_ok run
  have eqAt := quotient_prerequisite_src (QuotNameBasesOK.of_phys rep₃.2.2.1.core)
    rep₃.2.2.2.2.1.views.root legal₅ eqRun
  simp only [eqAt, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have legal₆ := quotientSourceRest legal₅ eqRun
  obtain ⟨ev₅, named₅, rfl⟩ := quotient_prerequisite_nonroot rep₃.2.2.2.2.1.views.root eqAt
  obtain ⟨grow₅, rep₅, eqDen⟩ := quotient_plain_name rep₃ (text := "Eq")
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl named₅
  have names₅ := rep₅.2.2.1.core.keys.tables.1
  have idle₅ := rep₅.2.2.2.2.1.views.current
  obtain ⟨eqVisible, cursor, eqVisRun, run⟩ := body_bind_ok run
  simp only [quotient_visibility_src names₅ idle₅ legal₆ eqVisRun, bind_ok]
  have legal₇ := quotientSourceRest legal₆ eqVisRun
  cases eqVisible with
  | Err err => declare_return
  | Ok eqShown =>
  have declsNone := rep₅.2.2.1.core.unpacked.2.2.2.2.2.2.2.2.2.2.2.2.2
  have decls₅ : ∀ fm, (alloc.sync.Arc.deref ev₅.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro fm flat
    change ev₅.decls.flat = some fm at flat
    rw [show ev₅.decls.flat = none from declsNone] at flat
    cases flat
  obtain ⟨ctor, cursor, ctorRun, run⟩ := body_bind_ok run
  simp only [quotient_first_constructor_src decls₅ names₅ legal₇ ctorRun, bind_ok]
  have legal₈ := quotientSourceRest legal₇ ctorRun
  obtain ⟨gate₃, cursor₅, gate₃Run, run⟩ := body_bind_ok run
  have legal₉ := quotientSourceRest legal₈ gate₃Run
  refine quotientDeclBind (a := gate₃) (P := True) ?_ ?_
  · cases ctor with
    | none => exact ⟨(body_lift_ok gate₃Run).1, trivial⟩
    | some first =>
      obtain ⟨visible, cursor, visRun, finish⟩ := body_bind_ok gate₃Run
      simp only [quotient_visibility_src names₅ idle₅ legal₈ visRun, bind_ok]
      exact ⟨(body_lift_ok finish).1, trivial⟩
  intro gated
  cases gate₃ with
  | inr refused => declare_return
  | inl passed₃ =>
  cases passed₃
  obtain ⟨⟨checked, input₆⟩, cursor₆, primRun, run⟩ := body_bind_ok run
  have legal₁₀ := quotientSourceRest legal₉ primRun
  refine ⟨cursor₅, ?_⟩
  simp only [quotientPrimitiveAt_of primRun, bind_ok]
  cases checked with
  | Err err => exact ⟨fun input' quot' kind' display' => .ok (.Ok ()), legal₉, (body_lift_ok run).1⟩
  | Ok primOk =>
  have grow₅' : ArenasExtend s { { input₂ with env := ev₃ } with env := ev₅ } := (grow₂.trans grow₃).trans grow₅
  have keys₅ := rep₅.2.2.1.core.keys
  have sig₅ := hsig.mono grow₅'
  have shape₆ := quotientPrimitiveShape rep₅
    (fun p member => by
      obtain ⟨nm, present, den⟩ := Model.forall₂_mem_left sig₅.2.1 member
      exact quotientNameBound keys₅ den)
    (fun key chosen => by
      cases Option.some.inj chosen
      exact quotientNameBound keys₅ eqDen) legal₉ primRun
  generalize terms₆ : input₆.t = t₆ at shape₆
  subst shape₆
  obtain ⟨notType₂, notType₂At, run⟩ := body_bind_lift_ok run
  have sameTest : notType₂ = notType := Result.ok_injective (notType₂At.symm.trans notTypeAt)
  rw [sameTest] at run
  refine ⟨fun input' quot' kind' display' =>
      quotientMemberAt cursor₆ { { { input₂ with env := ev₃ } with env := ev₅ } with t := t₆ } quot kind d.name,
    legal₉, ?_⟩
  obtain ⟨gate₄, cursor, gate₄Run, run⟩ := body_bind_ok run
  have legal₁₁ := quotientSourceRest legal₁₀ gate₄Run
  refine quotientBindPost (a := gate₄)
    (P := ∀ x, gate₄ = .inl x → x = { { { input₂ with env := ev₃ } with env := ev₅ } with t := t₆ }) ?_ ?_
  · by_cases member : notType = true
    · simp only [member, ↓reduceIte]
      replace gate₄Run := (body_dite_pos member).symm.trans gate₄Run
      obtain ⟨rule, ruleAt, gate₄Run⟩ := body_bind_lift_ok gate₄Run
      have ruleOn : rule = true := (Result.ok_injective ruleAt).symm
      subst ruleOn
      simp only [ruleAt, bind_ok, ↓reduceIte]
      replace gate₄Run := (body_dite_pos rfl).symm.trans gate₄Run
      obtain ⟨verdict, cursor, memberRun, finish⟩ := body_bind_ok gate₄Run
      simp only [quotientMemberAt_of memberRun, bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases verdict <;> cases Result.ok_injective returned
      rfl
    · simp only [member, Bool.false_eq_true, ↓reduceIte]
      have returned := (body_lift_ok ((body_dite_neg member).symm.trans gate₄Run)).1
      refine ⟨returned, ?_⟩
      intro x selected
      rw [selected] at returned
      cases Result.ok_injective returned
      rfl
  intro passed₄
  cases gate₄ with
  | inr refused => exact (body_lift_ok run).1
  | inl input₇ =>
  have same₇ := passed₄ input₇ rfl
  subst same₇
  obtain ⟨⟨validated, t₇⟩, cursor, validateRun, run⟩ := body_bind_ok run
  have legal₁₂ := quotientSourceRest legal₁₁ validateRun
  simp only [builtins.validate_quot_src kindEq rep₅.2.2.1.core.keys.tables.1 legal₁₁ validateRun, bind_ok]
  cases validated with
  | Err err => exact (body_lift_ok run).1
  | Ok validOk =>
  have unpacked₅ := rep₅.2.2.1.core.unpacked
  exact quotient_insert_src rep₅.2.2.1.core.envRows rep₅.2.2.1.core.keys.tables.1
    unpacked₅.2.2.2.2.2.2.2.2.2.2.2.2.2 unpacked₅.2.2.2.2.2.2.2.2.2.2.2.1 rep₅.2.2.2.2.1.views.current
    rep₅.2.2.2.2.1.views.localMap.1 legal₁₂ run

private theorem quotient_kind_tags {qk : declaration.QuotientKind} {spelling : Str} {tag : String}
    (spelled : declaration.QuotientKind.as_str qk = .ok spelling)
    (converted : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag) :
    tag = (match quotKindOfRaw qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind") ∧
    strToUTF8? spelling = some (match quotKindOfRaw qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind") := by
  have strings := quotientWireStrings
  cases qk <;> cases Result.ok_injective spelled
  all_goals
    change StdModel.stringOfStr (toStr _) = .ok tag at converted
    rw [stringOfStr_toStr (lit_fits _ (by decide)) converted]
  · exact ⟨rfl, strings.1⟩
  · exact ⟨rfl, strings.2.1⟩
  · exact ⟨rfl, strings.2.2.1⟩
  · exact ⟨rfl, strings.2.2.2⟩

end QuotientRun

/-- m3-inductive §1.1–1.2 step 7 and §1.7: the quotient arm of `declare_inner` on the generated run. The run of
`quotient::declare` agrees with `quotientDeclareWith` at the primitive check run on its own cursor
(`quotientDeclareReplay`), which satisfies `QuotientPrimitiveSound` on every verdict, cancellation of the closing sort
inference included (`quotientPrimitiveAt_sound`). `quotient_declare_sim` gives the entry and its marks, and
`finish_package` closes it (`finish_package_frame`). -/
theorem declare_quotient_armP {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {result : DeclareResult}
    {sig : declaration.Signature} {qk : declaration.QuotientKind}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hid : declaration.identical.Input.identical_redeclaration s (.Quotient sig qk) = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Quotient sig qk)) q =
      .ok (result, s')) :
    DeclareInnerPost s k g ctr (.Quotient sig qk) result s' := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨answer, mid, duplicate, run⟩ := body_bind_ok run
  have source := identical_redeclaration_src hrep hq duplicate
  have newRow : answer = .Ok false := Result.ok_injective (source.symm.trans hid)
  subst answer
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  have phys := hrep.2.2.1.core
  have wf := phys.terms.store.terms.store
  obtain ⟨pre, hPre⟩ := body_prefix _ _ duplicate
  have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := allReplies_suffix (hPre ▸ hq)
  obtain ⟨spelling, spelled, run⟩ := body_bind_lift_ok run
  obtain ⟨tag, converted, run⟩ := body_bind_lift_ok run
  obtain ⟨lowered, q₁, lower, afterLower⟩ := body_bind_ok run
  have sourceLower := declaration.Signature.into_decl_flat_src phys.keys.tables.1 wf.packed.base wf.extra.base
    wf.wide_masks.base wf.free_bounds.base legalMid lower
  cases lowered with
  | Err err =>
    obtain ⟨eq, consumed⟩ := body_lift_ok afterLower
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
    exact ⟨ArenasExtend.refl _, (fun bad => nomatch bad), fun err refusal => IndFailCore.of_rep hrep⟩
  | Ok row =>
    obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
      into_decl_denotes phys sourceLower
    obtain ⟨⟨res, s₁⟩, q₂, declareRun, finishRun⟩ := body_bind_ok afterLower
    obtain ⟨consumedPrefix, hLower⟩ := body_prefix _ _ lower
    have legal₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (hLower ▸ legalMid)
    obtain ⟨qP, member, legalP, replayed⟩ := quotientDeclareReplay hrep rowSig kindEq legal₁ declareRun
    have tags := quotient_kind_tags spelled converted
    have sim : ArenasExtend s s₁ ∧
        (res = .Ok () →
          signature.name = Model.quotName (quotKindOfRaw qk) ∧
          ∃ sp rs g',
            sp ⊆ Model.spelledNames ∧
            Model.RowsOf k.entries (.quotient signature (quotKindOfRaw qk)) rs ∧
            Model.Checks sp k.entries (.quotient signature (quotKindOfRaw qk)) rs ∧
            g'.marks = g.marks ∧
            Rep s₁ { k with entries := k.entries ++ [⟨.quotient signature (quotKindOfRaw qk), rs, true, sp⟩] } g'
              ctr) ∧
        (∀ err, res = .Err err → IndFailCore s k g ctr s₁) := by
      cases qk
      all_goals
        obtain ⟨tagEq, spellingText⟩ := tags
        exact quotient_declare_sim hrep hinv hstdQuot rowSig nodup (by rw [kindEq, tagEq]; rfl)
          ⟨unsafeEq, partialEq⟩ spellingText identityEq (quotientPrimitiveAt_sound legalP) replayed
    have fin : parse.Input.finish_package s₁ res = Result.ok (result, s') := (body_lift_ok finishRun).1
    obtain ⟨sameResult, okShape, -, -, -, -, -, failKeep, -⟩ :=
      finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) fin
    subst sameResult
    cases result with
    | Err err =>
      have core := failKeep (sim.2.2 err rfl)
      exact ⟨core.2.1, (fun bad => nomatch bad), fun e he => by cases he; exact core⟩
    | Ok accepted =>
      cases accepted
      obtain ⟨canonical, sp, rs, g', spelledSub, rowsOf, checks, marks, rep⟩ := sim.2.1 rfl
      have grow' : ArenasExtend s s' := by
        rw [okShape rfl]
        exact sim.1
      refine ⟨grow', fun accepted => ⟨.quotient signature (quotKindOfRaw qk), _, g', ⟨rawSig, rfl⟩, ?_, ?_, marks,
        (finish_package_frame (s₀ := s) fin).2.2.2.2.2.2.2.2 rep⟩, fun err bad => nomatch bad⟩
      · intro named kind same
        cases same
        exact canonical
      · exact .declareNow hrep.2.1 trivial spelledSub rowsOf checks (fun np types same safe => nomatch same)

end Layered.Stateful

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Check

private abbrev Verdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

set_option maxHeartbeats 1500000 in
/-- Replay declaration insertion and its spelling-triggered context refresh in an idle view. -/
theorem parse.Input.insert_decl_arc_idle_of_frame_src
    {s out : parse.Input} {row : alloc.sync.Arc env.Decl} {result : Verdict}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF s.env.names) (unpackedNames : s.env.name_map.flat = none)
    (unpackedDecls : s.env.decls.flat = none) (idle : s.views.current = none)
    (empty : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = Result.ok 0#usize)
    (keepDecls : ∀ ev, s.env.insert_arc row = Result.ok (.Ok (), ev) → ev.decls.flat = none)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.insert_decl_arc s row).eval
      (Twin.Body.Kernel.parse.Input.insert_decl_arc s row).entry q = Result.ok ((result, out), rest)) :
    s.insert_decl_arc row = Result.ok (result, out) := by
  rw [Twin.Body.Kernel.parse.Input.insert_decl_arc.eq_body] at run
  rw [parse.Input.insert_decl_arc.eq_def]
  obtain ⟨_, getRow, run⟩ := body_bind_lift_ok run
  rw [getRow, bind_ok]
  obtain ⟨⟨verdict, ev⟩, _, insert, run⟩ := body_bind_ok run
  have source := env.Environment.insert_arc_src
    (by
      intro fm flat
      have impossible : none = some fm := unpackedDecls.symm.trans flat
      cases impossible) names legal insert
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases verdict with
  | Err err => exact (body_lift_ok run).1
  | Ok u =>
    cases u
    dsimp only at run ⊢
    obtain ⟨_, pre⟩ := body_prefix _ _ insert
    replace legal := allReplies_suffix (pre ▸ legal)
    have ⟨namesEq, mapEq, _, _⟩ := env_insert_arc_name_tables source
    obtain ⟨flag, _, spelling, run⟩ := body_bind_ok run
    rw [synthetic.is_spelling_src (namesEq.symm ▸ names) legal spelling, bind_ok]
    by_cases refreshed : flag = true
    · rw [ite_eq_left refreshed]
      replace run := (body_dite_pos refreshed).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ spelling
      obtain ⟨_, _, refresh, run⟩ := body_bind_ok run
      rw [parse.views.Input.refresh_context_idle_src (s := { s with env := ev }) idle empty (mapEq.symm ▸ unpackedNames)
        (keepDecls ev source) (allReplies_suffix (pre ▸ legal)) refresh, bind_ok]
      exact (body_lift_ok run).1
    · rw [ite_eq_right refreshed]
      exact (body_lift_ok ((body_dite_neg refreshed).symm.trans run)).1

end Leap.Host.Transfer
