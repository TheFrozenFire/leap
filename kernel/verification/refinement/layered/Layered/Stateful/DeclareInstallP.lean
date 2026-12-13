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

/-! Lower single constant declarations to the installation body on a legal reply cursor. -/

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
    caches.stringPackageSafe caches.natLitVisible success).2.1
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


/-- m3-inductive §1.1–1.2 step 7 and §1.7: the quotient arm of `declare_inner` on the generated run. The source
`quotient_declare_sim` does not supply it as stated: `quotient::declare` reaches `cancelNever` and `cancelPoll`, so on
the generated run its accepting half applies only through the false-poll simulation of §1.7, the refusal and
cancellation frame is on the run, and its conclusion does not state the marks equality. -/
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
  sorry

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
