import Layered.Stateful.WorkerVerdictPhysP
import LeapRefinement.Host.Twin.Bodies.L021_1

/-!
# Worker Physical Run Wiring (`WorkerPhysWiringP`)

Composes `engine_is_level_zero_worker_phys_runP` (via `Leap.Host.Transfer.nbe.Engine.level_eq_src`),
`diagnostic_verdict_phys_frameP` (`WorkerVerdictPhysP`), and HostRef's seven public pre-verdict
worker theorems (`EvalPollSimWorkerSpecs`) directly to prove `check_typed_worker_phys_runP`
across all paths of `Twin.Body.Kernel.check.check_typed` (including the `Invalid` retry and
`DeclTypeMismatch` read-back paths, frame §4.1, plan §4 row 4).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Refinement.Terms Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Host.Transfer Leap.Statement Leap.EndStatement
open Layered.Sim Layered.Terms Layered.Check
open Layered.Nbe.Physical
open Layered.Stateful Layered.Stateful.EvalPollSim

namespace Layered.Stateful

/-! ### 1. `nbe.Engine.is_level_zero` physical and worker-names run frame -/

private theorem workerNames_withLevelEqs {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hW : WorkerEngineNamesOK rows en) :
    WorkerEngineNamesOK rows { en with s := { en.s with level_eqs := leqs } } where
  tNames       := hW.tNames
  storeNames   := ⟨hW.storeNames.lvlNames, hW.storeNames.valNames⟩
  envRows      := hW.envRows
  envNames     := hW.envNames
  keys         := hW.keys
  known        := hW.known
  ctxNames     := hW.ctxNames
  params       := hW.params
  failureNames := hW.failureNames

private theorem engineNames_withLevelEqs {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hE : EngineNamesOK rows en) :
    EngineNamesOK rows { en with s := { en.s with level_eqs := leqs } } where
  tNames       := hE.tNames
  storeNames   := ⟨hE.storeNames.lvlNames, hE.storeNames.valNames⟩
  envRows      := hE.envRows
  envNames     := hE.envNames
  keys         := hE.keys
  known        := hE.known
  ctxNames     := hE.ctxNames
  params       := hE.params
  failureNames := hE.failureNames

private theorem evalTransferWF_withLevelEqs {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hwf : EvalTransferWF en) :
    EvalTransferWF { en with s := { en.s with level_eqs := leqs } } where
  storeWF           := hwf.storeWF
  termLevelsWF      := hwf.termLevelsWF
  termLevelMapFlat  := hwf.termLevelMapFlat
  hintHeadsFlat     := hwf.hintHeadsFlat
  hintPrevFlat      := hwf.hintPrevFlat
  namesWF           := hwf.namesWF
  declsFlat         := hwf.declsFlat
  nameMapFlat       := hwf.nameMapFlat
  storeLevelsWF     := hwf.storeLevelsWF
  storeLevelMapFlat := hwf.storeLevelMapFlat

private theorem engineTermsPhys_withLevelEqs {en : nbe.Engine}
    {leqs : std.collections.hash.map.HashMap (U32 × U32) Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hp : EngineTermsPhysOK en) :
    EngineTermsPhysOK { en with s := { en.s with level_eqs := leqs } } where
  terms       := hp.terms
  storeTerms  := ⟨hp.storeTerms.1, hp.storeTerms.2⟩
  locals      := hp.locals
  frozen      := hp.frozen
  failureExpr := hp.failureExpr

/-- frame §4.1, plan §4 row 4: Physical, transfer, interner-free worker names, and `NamesKey`
run frame for `nbe.Engine.is_level_zero` in the uniform `WorkerEnginePhysRunPost` shape
(with `en'.t = en.t`), proved directly via `Leap.Host.Transfer.nbe.Engine.level_eq_src`. -/
theorem engine_is_level_zero_worker_phys_runP
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {l : U32} {b : Bool} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.is_level_zero en l).eval
      (Twin.Body.Kernel.nbe.Engine.is_level_zero en l).entry q = .ok ((b, en'), rest)) :
    WorkerEnginePhysRunPost rows en en' ∧ en'.t = en.t := by
  rw [Twin.Body.Kernel.nbe.Engine.is_level_zero.eq_body] at run
  have hsrc := Leap.Host.Transfer.nbe.Engine.level_eq_src hwf.storeLevelsWF legal run
  unfold nbe.Engine.level_eq at hsrc
  by_cases hsame : l = 0#u32
  · rw [ite_eq_left hsame] at hsrc
    cases Result.ok_injective hsrc
    exact ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩
  · rw [ite_eq_right hsame] at hsrc
    obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
    obtain ⟨key, _, hsrc⟩ := bind_eq_ok hsrc
    obtain ⟨cached, _, hsrc⟩ := bind_eq_ok hsrc
    cases cached with
    | some _ =>
      cases Result.ok_injective hsrc
      exact ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩
    | none =>
      obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
      obtain ⟨⟨_, leqs⟩, _, hsrc⟩ := bind_eq_ok hsrc
      cases Result.ok_injective hsrc
      exact ⟨⟨⟨engineTermsPhys_withLevelEqs hp, TermsPrefix.refl _, rfl, rfl,
               engineNames_withLevelEqs⟩,
              workerNames_withLevelEqs, evalTransferWF_withLevelEqs hwf, rfl⟩, rfl⟩

/-! ### 2. Pre-verdict + verdict wrapper frames for the six `nbe.Engine` methods called by `check_typed` -/

/-- Shared postcondition for every `nbe.Engine` wrapper returning `Result α (Error Diagnostic)`. -/
abbrev WorkerMethodPost {α : Type} (rows : U32 → Option env.Decl)
    (en en' : nbe.Engine) (r : core.result.Result α (error_ast.Error error.Diagnostic)) : Prop :=
  WorkerVerdictPost rows en en' ∧
    (WorkerEngineNamesOK rows en → ∀ err, r = .Err err →
      ErrorPhysOK err en'.env.names ∧
      (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
        TermStringsUtf8 storage.terms))

private theorem WorkerVerdictPost.refl' {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) :
    WorkerVerdictPost rows en en :=
  ⟨⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩, id, hwf, rfl⟩, rfl⟩

private theorem WorkerVerdictPost.trans' {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : WorkerVerdictPost rows a b) (h2 : WorkerVerdictPost rows b c) :
    WorkerVerdictPost rows a c :=
  ⟨⟨⟨h2.1.1.1, h1.1.1.2.1.trans h2.1.1.2.1,
     h2.1.1.2.2.1.trans h1.1.1.2.2.1, h2.1.1.2.2.2.1.trans h1.1.1.2.2.2.1,
     fun hE => h2.1.1.2.2.2.2 (h1.1.1.2.2.2.2 hE)⟩,
    fun hW => h2.1.2.1 (h1.1.2.1 hW),
    h2.1.2.2.1,
    h2.1.2.2.2.trans h1.1.2.2.2⟩,
   h2.2.trans h1.2⟩

private theorem WorkerVerdictPost.termLenLe' {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hp : EngineTermsPhysOK en) (h : WorkerVerdictPost rows en en') :
    termLen en.t.scope ≤ termLen en'.t.scope :=
  termLen_le_of_prefix hp.terms.store.terms.store h.1.1.1.terms.store.terms.store h.1.1.2.1

private theorem composeVerdict {α : Type} {own : Option InputId} {rows : U32 → Option env.Decl}
    {en mid en' : nbe.Engine} {r0 : core.result.Result α nbe.Fail}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    {q1 rest : Cursor pureSignature}
    (h1 : WorkerVerdictPost rows en mid)
    (legal1 : AllReplies (LegalReply pureClosures own) q1)
    (verdictRun : (workerVerdictBody mid r0).eval (workerVerdictBody mid r0).entry q1 =
      .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨hpost2, hstrs2, _, _, hErr2⟩ :=
    diagnostic_verdict_phys_frameP (rows := rows) h1.1.2.2.1 h1.1.1.1 legal1 verdictRun
  obtain ⟨_, cut⟩ := body_prefix _ _ verdictRun
  have h12 : WorkerVerdictPost rows en en' := h1.trans' ⟨hpost2, hstrs2⟩
  refine ⟨⟨h12, fun hW err he => ?_⟩, allReplies_suffix (cut ▸ legal1)⟩
  obtain ⟨hErrOK, hErrStr⟩ := hErr2 (h1.1.2.1 hW) err he
  exact ⟨hErrOK, fun hUtf8 => hErrStr (by simpa only [TermStringsUtf8, h1.2] using hUtf8)⟩

private theorem workerCheckDeclType_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (hty : ty.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_type en ty).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, teleRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ teleRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_check_telescope_worker_phys_runP (rows := rows) hwf hp hty hlegU (body_truncate _ teleRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_0.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

private theorem workerCheckDeclValue_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {value ty : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hval : value.val < termLen en.t.scope) (hty : ty.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_value en value ty).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_value en value ty).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_value.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, valRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ valRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_check_value_worker_phys_runP (rows := rows) hwf hp hval hty hlegU (body_truncate _ valRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L021_0.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerInferTerm_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {checked : Bool} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_term en checked e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term en checked e).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, inferRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ inferRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_infer_worker_phys_runP (rows := rows) hwf hp he hlegU (body_truncate _ inferRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerEvalTerm_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, evalRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ evalRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_eval_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ evalRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

/-- Physical, transfer, worker-names, and error-attachment frame for `nbe.Engine.weak_head`,
composing `engine_whnf_worker_phys_runP` with `diagnostic_verdict_phys_frameP`. -/
theorem workerWeakHead_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.weak_head en v).eval
      (Twin.Body.Kernel.nbe.Engine.weak_head en v).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, whnfRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ whnfRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_whnf_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ whnfRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerTypesAgree_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, convRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ convRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, ht1⟩ := engine_conv_types_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ convRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, by rw [ht1]⟩ hlegA vRun

theorem workerReadBack_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.read_back en v).eval
      (Twin.Body.Kernel.nbe.Engine.read_back en v).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, quoteRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, rfl⟩ := body_prefix _ _ quoteRun
  have hlegU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (List.mem_append_left _ hx)
  have hlegA : AllReplies (LegalReply pureClosures own) after :=
    fun x hx => legal x (List.mem_append_right _ hx)
  obtain ⟨hpost1, hstrs1, _⟩ := engine_quote_worker_phys_runP (rows := rows) hwf hp hlegU (body_truncate _ quoteRun)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body] at vRun
  exact composeVerdict ⟨hpost1, hstrs1⟩ hlegA vRun

/-! ### 3. Pure error-shaping helpers inside `check.check_typed` -/

private theorem structured_noStorage {α : Type} {format : core.convert.Into α String}
    {exc : error.KernelException} {msg : α} {err : error_ast.Error error.Diagnostic}
    (h : error.ErrorDiagnostic.structured format exc msg = .ok err) :
    ErrorNoStorage err := by
  unfold error.ErrorDiagnostic.structured error.ErrorDiagnostic.with_presentation error.Diagnostic.new at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem typeExpected_or_noStorage {α : Type} {format : core.convert.Into α String}
    {en : nbe.Engine} {err err' : error_ast.Error error.Diagnostic} {expr : U32} {msg : α}
    (h : nbe.Engine.type_expected format en err expr msg = .ok err') :
    err' = err ∨ ErrorNoStorage err' := by
  unfold nbe.Engine.type_expected at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inl (Result.ok_injective h).symm
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact .inr (structured_noStorage h)

private theorem error_ok_of_noStorage {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {t : term.Terms} {err : error_ast.Error error.Diagnostic} (hno : ErrorNoStorage err) :
    ErrorPhysOK err names ∧
      (TermStringsUtf8 t → ∀ storage, errorStorage err = some storage →
        TermStringsUtf8 storage.terms) :=
  ⟨fun _ hs => (by rw [hno] at hs; cases hs), fun _ _ hs => (by rw [hno] at hs; cases hs)⟩

private theorem workerLevelOfSort_physP {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (phys : EngineTermsPhysOK en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).eval
      (Twin.Body.Kernel.nbe.Engine.level_of_sort en v).entry q = .ok ((r, en'), rest)) :
    WorkerMethodPost rows en en' r ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.level_of_sort.eq_body] at run
  obtain ⟨⟨raw, middle⟩, afterSort, sortRun, verdictRun⟩ := body_bind_ok run
  have sortPost : WorkerVerdictPost rows en middle ∧
      AllReplies (LegalReply pureClosures own) afterSort := by
    rw [Twin.Body.Kernel.nbe.Engine.sort_level.eq_body] at sortRun
    obtain ⟨calls, actual, sortRun⟩ := Body.mutual_local_run _ sortRun
    change (Twin.Body.Kernel.nbe.Engine.sort_level.member (en, v)).evalWith calls _ q =
      .ok ((raw, middle), afterSort) at sortRun
    unfold Twin.Body.Kernel.nbe.Engine.sort_level.member at sortRun
    obtain ⟨⟨reduced, reducedEngine⟩, afterWhnf, whnfStep, sortRun⟩ := bind_call_ok sortRun
    have whnfRun : (Twin.Body.Kernel.nbe.Engine.whnf en v).eval
        (Twin.Body.Kernel.nbe.Engine.whnf en v).entry q = .ok ((reduced, reducedEngine), afterWhnf) := by
      rw [Twin.Body.Kernel.nbe.Engine.whnf.eq_body]
      exact actual Engine.whnf.index (en, v) q (reduced, reducedEngine) afterWhnf whnfStep
    obtain ⟨used, cut⟩ := body_prefix _ _ whnfRun
    have whnfLegal : AllReplies (LegalReply pureClosures own) used :=
      fun reply found => legal reply (cut.symm ▸ List.mem_append_left afterWhnf found)
    have afterLegal := allReplies_suffix (cut ▸ legal)
    obtain ⟨frame, sameTerms⟩ := engine_whnf_worker_phys_runP (rows := rows) wf phys whnfLegal
      (body_truncate _ (cut ▸ whnfRun))
    have reducedPost : WorkerVerdictPost rows en reducedEngine := ⟨frame, congrArg (·.scope.strs) sameTerms⟩
    cases reduced with
    | Err error =>
      obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok sortRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      exact ⟨reducedPost, cursor.symm ▸ afterLegal⟩
    | Ok value =>
      obtain ⟨finish, cursor⟩ := MBody.evalWith_lift_ok sortRun
      have tailLegal := cursor.symm ▸ afterLegal
      obtain ⟨_, _, finish⟩ := bind_eq_ok finish
      obtain ⟨observed, _, finish⟩ := bind_eq_ok finish
      cases observed <;> first
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
         exact ⟨reducedPost, tailLegal⟩)
      | (obtain ⟨⟨_, _⟩, failed, finish⟩ := bind_eq_ok finish
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
         have failedPost := fail_str_workerPost (rows := rows) frame.2.2.1 frame.1.1 failed
         exact ⟨reducedPost.trans' failedPost.1, tailLegal⟩)
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L021_1.eq_body]
    at verdictRun
  exact composeVerdict sortPost.1 sortPost.2 verdictRun

namespace EvalPollSim

/-- Returning sort inference preserves the checker frame and bounds any attached diagnostic. -/
theorem checker_infer_sort_phys_run : CheckerInferSortPhysRunSpec := by
  intro rows own used ck ck' e check1 res wf phys bounded legal run
  rw [Twin.Body.Kernel.check.Checker.infer_sort.eq_body] at run
  obtain ⟨⟨inferred, mid⟩, _, inferRun, run⟩ := body_bind_ok run
  obtain ⟨⟨inferPost, inferError⟩, legal⟩ :=
    workerInferTerm_physP (rows := rows) wf phys bounded legal inferRun
  cases inferred with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨inferPost.1.1, fun names error same => (inferError (EngineNamesOK.toWorker names) error same).1⟩
  | Ok val =>
    obtain ⟨⟨sorted, afterSort⟩, _, sortRun, run⟩ := body_bind_ok run
    obtain ⟨⟨sortPost, sortError⟩, legal⟩ :=
      workerLevelOfSort_physP (rows := rows) inferPost.1.2.2.1 inferPost.1.1.1 legal sortRun
    have beforeExport := inferPost.trans' sortPost
    obtain ⟨mapped, mapAt, run⟩ := body_bind_lift_ok run
    cases mapped with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      refine ⟨beforeExport.1.1, ?_⟩
      intro names error equal
      cases equal
      unfold core.result.Result.map_err at mapAt
      cases sorted with
      | Ok _ => cases Result.ok_injective mapAt
      | Err original =>
        obtain ⟨_, diagnosed, mapAt⟩ := bind_eq_ok mapAt
        cases Result.ok_injective mapAt
        change check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
          (afterSort, e) original = .ok err at diagnosed
        unfold check.Checker.infer_sort.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
          at diagnosed
        iterate 4 obtain ⟨_, _, diagnosed⟩ := bind_eq_ok diagnosed
        rcases typeExpected_or_noStorage diagnosed with rfl | noStorage
        · exact (sortError (inferPost.1.2.1 (EngineNamesOK.toWorker names)) _ rfl).1
        · exact (error_ok_of_noStorage (t := afterSort.t) noStorage).1
    | Ok _ =>
      obtain ⟨⟨_, _⟩, _, exportRun, run⟩ := body_bind_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      obtain ⟨exportPost, _, _⟩ := workerExportLevel_physP (rows := rows)
        sortPost.1.2.2.1 sortPost.1.1.1 legal exportRun
      exact ⟨(beforeExport.trans' exportPost).1.1, fun _ _ impossible => by cases impossible⟩

end EvalPollSim


/-! ### 4. Full `check.check_typed` physical run frame -/

/-- frame §4.1, plan §4 row 4: End-to-end physical, transfer, interner-free worker names, `NamesKey`,
string-arena, and error-attachment run frame for `Twin.Body.Kernel.check.check_typed`, composed
directly from HostRef's seven pre-verdict worker theorems (`EvalPollSimWorkerSpecs`),
`engine_is_level_zero_worker_phys_runP`, and `diagnostic_verdict_phys_frameP`, covering
all paths including the `Invalid` retry and `DeclTypeMismatch` read-back paths. -/
theorem check_typed_worker_phys_runP
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {en out : nbe.Engine} {d : env.Decl} {value : Option U32} {isThm : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF en) (hp : EngineTermsPhysOK en)
    (hty : d.ty.val < termLen en.t.scope)
    (hval : ∀ v, value = some v → v.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.check_typed en d value isThm).eval
      (Twin.Body.Kernel.check.check_typed en d value isThm).entry q = .ok ((r, out), rest)) :
    WorkerEnginePhysRunPost rows en out ∧
      out.t.scope.strs = en.t.scope.strs ∧
      (TermStringsUtf8 en.t → TermStringsUtf8 out.t) ∧
      (WorkerEngineNamesOK rows en → ∀ err, r = .Err err →
        ErrorPhysOK err out.env.names ∧
        (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms)) := by
  have finish {en' : nbe.Engine} {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (hpost : WorkerVerdictPost rows en en')
      (hErr : WorkerEngineNamesOK rows en → ∀ err, res = .Err err →
        ErrorPhysOK err en'.env.names ∧
        (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
          TermStringsUtf8 storage.terms))
      (heq : res = r ∧ en' = out) :
      WorkerEnginePhysRunPost rows en out ∧
        out.t.scope.strs = en.t.scope.strs ∧
        (TermStringsUtf8 en.t → TermStringsUtf8 out.t) ∧
        (WorkerEngineNamesOK rows en → ∀ err, r = .Err err →
          ErrorPhysOK err out.env.names ∧
          (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
            TermStringsUtf8 storage.terms)) := by
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hpost.1, hpost.2, fun h => by simpa only [TermStringsUtf8, hpost.2] using h, hErr⟩
  rw [Twin.Body.Kernel.check.check_typed.eq_body] at run
  obtain ⟨⟨tyRes, en1⟩, q1, tyRun, run⟩ := body_bind_ok run
  obtain ⟨⟨hp1, hErr1⟩, legal1⟩ :=
    workerCheckDeclType_physP (rows := rows) hwf hp hty legal tyRun
  obtain ⟨mappedRes, hmapErr, run⟩ := body_bind_lift_ok run
  have hMapErrOK : WorkerEngineNamesOK rows en → ∀ err, mappedRes = .Err err →
      ErrorPhysOK err en1.env.names ∧
      (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
        TermStringsUtf8 storage.terms) := by
    intro hW err he
    unfold core.result.Result.map_err at hmapErr
    cases tyRes with
    | Ok _ =>
      cases Result.ok_injective hmapErr
      cases he
    | Err e0 =>
      obtain ⟨e1, hcall, hmapErr⟩ := bind_eq_ok hmapErr
      cases Result.ok_injective hmapErr
      cases he
      change check.check_typed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
        (en1, d) e0 = .ok err at hcall
      unfold check.check_typed.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once at hcall
      rcases typeExpected_or_noStorage hcall with rfl | hno
      · exact hErr1 hW _ rfl
      · exact error_ok_of_noStorage hno
  cases mappedRes with
  | Err err =>
    obtain ⟨done, _⟩ := body_lift_ok run
    exact finish hp1 (fun hW e he => by cases he; exact hMapErrOK hW _ rfl)
      (Prod.mk.inj (Result.ok_injective done))
  | Ok level =>
    obtain ⟨thmRes, q2, thmRun, run⟩ := body_bind_ok run
    have hThm : WorkerVerdictPost rows en (thmRes.elim id Prod.snd) ∧
        (∀ res en2, thmRes = .inr (res, en2) →
          WorkerEngineNamesOK rows en → ∀ err, res = .Err err →
            ErrorPhysOK err en2.env.names ∧
            (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
              TermStringsUtf8 storage.terms)) ∧
        AllReplies (LegalReply pureClosures own) q2 := by
      by_cases hIsThm : isThm = true
      · replace thmRun := (body_dite_pos hIsThm).symm.trans thmRun
        obtain ⟨⟨isZero, en2⟩, qZero, zeroRun, thmRun⟩ := body_bind_ok thmRun
        obtain ⟨hpZero, htZero⟩ :=
          engine_is_level_zero_worker_phys_runP (rows := rows) hp1.1.2.2.1 hp1.1.1.1 legal1 zeroRun
        have hp12 : WorkerVerdictPost rows en en2 := hp1.trans' ⟨hpZero, by rw [htZero]⟩
        obtain ⟨_, cutZero⟩ := body_prefix _ _ zeroRun
        have legalZero := allReplies_suffix (cutZero ▸ legal1)
        obtain ⟨done, rfl⟩ := body_lift_ok thmRun
        cases isZero with
        | true =>
          cases Result.ok_injective done
          exact ⟨hp12, (fun _ _ h => by cases h), legalZero⟩
        | false =>
          obtain ⟨err, herr, done⟩ := bind_eq_ok done
          cases Result.ok_injective done
          have hno := structured_noStorage herr
          exact ⟨hp12, fun res _ h _ e he => by
            cases h; cases he; exact error_ok_of_noStorage hno, legalZero⟩
      · replace thmRun := (body_dite_neg hIsThm).symm.trans thmRun
        obtain ⟨done, rfl⟩ := body_lift_ok thmRun
        cases Result.ok_injective done
        exact ⟨hp1, (fun _ _ h => by cases h), legal1⟩
    obtain ⟨hp2, hThmErr, legal2⟩ := hThm
    cases thmRes with
    | inr p =>
      obtain ⟨done, _⟩ := body_lift_ok run
      exact finish hp2 (hThmErr p.1 p.2 rfl) (Prod.mk.inj (Result.ok_injective done))
    | inl en2 =>
      cases value with
      | none =>
        obtain ⟨done, _⟩ := body_lift_ok run
        exact finish hp2 (fun _ _ h => by cases h) (Prod.mk.inj (Result.ok_injective done))
      | some v =>
        have hv2 : v.val < termLen en2.t.scope := Nat.lt_of_lt_of_le (hval v rfl) (hp2.termLenLe' hp)
        have hty2 : d.ty.val < termLen en2.t.scope := Nat.lt_of_lt_of_le hty (hp2.termLenLe' hp)
        obtain ⟨⟨valRes, en3⟩, q3, valRun, run⟩ := body_bind_ok run
        obtain ⟨⟨hp3, hErr3⟩, legal3⟩ :=
          workerCheckDeclValue_physP (rows := rows) hp2.1.2.2.1 hp2.1.1.1
            hv2 hty2 legal2 valRun
        have hp13 := hp2.trans' hp3
        obtain ⟨nextRes, q4, nextRun, run⟩ := body_bind_ok run
        have hNext : WorkerVerdictPost rows en (nextRes.elim id Prod.snd) ∧
            (∀ res en4, nextRes = .inr (res, en4) →
              WorkerEngineNamesOK rows en → ∀ err, res = .Err err →
                ErrorPhysOK err en4.env.names ∧
                (TermStringsUtf8 en.t → ∀ storage, errorStorage err = some storage →
                  TermStringsUtf8 storage.terms)) ∧
            AllReplies (LegalReply pureClosures own) q4 := by
          cases valRes with
          | Ok okB =>
            obtain ⟨done, rfl⟩ := body_lift_ok nextRun
            cases okB with
            | true =>
              cases Result.ok_injective done
              exact ⟨hp13, (fun _ _ h _ _ he => by cases h; cases he), legal3⟩
            | false =>
              cases Result.ok_injective done
              exact ⟨hp13, (fun _ _ h => by cases h), legal3⟩
          | Err err =>
            cases err with
            | Unsupported diag =>
              obtain ⟨done, rfl⟩ := body_lift_ok nextRun
              cases Result.ok_injective done
              refine ⟨hp13, fun res _ h hW e he => ?_, legal3⟩
              cases h; cases he
              obtain ⟨hEO, hES⟩ := hErr3 (hp2.1.2.1 hW) _ rfl
              exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp2.2] using hU)⟩
            | Invalid diag =>
              have hv3 : v.val < termLen en3.t.scope := Nat.lt_of_lt_of_le (hval v rfl) (hp13.termLenLe' hp)
              obtain ⟨⟨rInf, en4⟩, qInf, infRun, nextRun⟩ := body_bind_ok nextRun
              obtain ⟨⟨hp4, hErr4⟩, legalInf⟩ :=
                workerInferTerm_physP (rows := rows) hp13.1.2.2.1 hp13.1.1.1
                  hv3 legal3 infRun
              have hp14 := hp13.trans' hp4
              cases rInf with
              | Err eInf =>
                obtain ⟨done, rfl⟩ := body_lift_ok nextRun
                cases Result.ok_injective done
                refine ⟨hp14, fun res _ h hW e he => ?_, legalInf⟩
                cases h; cases he
                obtain ⟨hEO, hES⟩ := hErr4 (hp13.1.2.1 hW) _ rfl
                exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp13.2] using hU)⟩
              | Ok inferred =>
                obtain ⟨⟨rEv, en5⟩, qEv, evRun, nextRun⟩ := body_bind_ok nextRun
                obtain ⟨⟨hp5, hErr5⟩, legalEv⟩ :=
                  workerEvalTerm_physP (rows := rows) hp14.1.2.2.1 hp14.1.1.1
                    legalInf evRun
                have hp15 := hp14.trans' hp5
                cases rEv with
                | Err eEv =>
                  obtain ⟨done, rfl⟩ := body_lift_ok nextRun
                  cases Result.ok_injective done
                  refine ⟨hp15, fun res _ h hW e he => ?_, legalEv⟩
                  cases h; cases he
                  obtain ⟨hEO, hES⟩ := hErr5 (hp14.1.2.1 hW) _ rfl
                  exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp14.2] using hU)⟩
                | Ok expected =>
                  obtain ⟨⟨rAg, en6⟩, qAg, agRun, nextRun⟩ := body_bind_ok nextRun
                  obtain ⟨⟨hp6, hErr6⟩, legalAg⟩ :=
                    workerTypesAgree_physP (rows := rows) hp15.1.2.2.1 hp15.1.1.1
                      legalEv agRun
                  have hp16 := hp15.trans' hp6
                  obtain ⟨done, rfl⟩ := body_lift_ok nextRun
                  cases rAg with
                  | Err eAg =>
                    cases Result.ok_injective done
                    refine ⟨hp16, fun res _ h hW e he => ?_, legalAg⟩
                    cases h; cases he
                    obtain ⟨hEO, hES⟩ := hErr6 (hp15.1.2.1 hW) _ rfl
                    exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp15.2] using hU)⟩
                  | Ok same =>
                    cases same with
                    | false =>
                      cases Result.ok_injective done
                      exact ⟨hp16, (fun _ _ h => by cases h), legalAg⟩
                    | true =>
                      cases Result.ok_injective done
                      refine ⟨hp16, fun res _ h hW e he => ?_, legalAg⟩
                      cases h; cases he
                      obtain ⟨hEO, hES⟩ := hErr3 (hp2.1.2.1 hW) (.Invalid diag) rfl
                      have hEnvEq : en6.env = en3.env :=
                        hp6.1.1.2.2.1.trans (hp5.1.1.2.2.1.trans hp4.1.1.2.2.1)
                      exact ⟨hEnvEq ▸ hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp2.2] using hU)⟩
        obtain ⟨hp4, hNextErr, legal4⟩ := hNext
        cases nextRes with
        | inr p =>
          obtain ⟨done, _⟩ := body_lift_ok run
          exact finish hp4 (hNextErr p.1 p.2 rfl) (Prod.mk.inj (Result.ok_injective done))
        | inl en4 =>
          have hv4 : v.val < termLen en4.t.scope := Nat.lt_of_lt_of_le (hval v rfl) (hp4.termLenLe' hp)
          obtain ⟨⟨rInf, en5⟩, q5, infRun, run⟩ := body_bind_ok run
          obtain ⟨⟨hp5, hErr5⟩, legal5⟩ :=
            workerInferTerm_physP (rows := rows) hp4.1.2.2.1 hp4.1.1.1
              hv4 legal4 infRun
          have hp15 := hp4.trans' hp5
          cases rInf with
          | Err eInf =>
            obtain ⟨done, _⟩ := body_lift_ok run
            exact finish hp15 (fun hW e he => by
              cases he
              obtain ⟨hEO, hES⟩ := hErr5 (hp4.1.2.1 hW) _ rfl
              exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp4.2] using hU)⟩)
              (Prod.mk.inj (Result.ok_injective done))
          | Ok inferred =>
            obtain ⟨⟨rRead, en6⟩, q6, readRun, run⟩ := body_bind_ok run
            obtain ⟨⟨hp6, hErr6⟩, _⟩ :=
              workerReadBack_physP (rows := rows) hp15.1.2.2.1 hp15.1.1.1
                legal5 readRun
            have hp16 := hp15.trans' hp6
            obtain ⟨done, _⟩ := body_lift_ok run
            cases rRead with
            | Err eRead =>
              exact finish hp16 (fun hW e he => by
                cases he
                obtain ⟨hEO, hES⟩ := hErr6 (hp15.1.2.1 hW) _ rfl
                exact ⟨hEO, fun hU => hES (by simpa only [TermStringsUtf8, hp15.2] using hU)⟩)
                (Prod.mk.inj (Result.ok_injective done))
            | Ok quoted =>
              obtain ⟨_, _, done1⟩ := bind_eq_ok done
              obtain ⟨⟨en7, decl⟩, hdecl, done2⟩ := bind_eq_ok done1
              have hsame : en7 = en6 := by
                split at hdecl
                · exact (Prod.mk.inj (Result.ok_injective hdecl)).1.symm
                · split at hdecl
                  · obtain ⟨⟨e0, _⟩, hsafety, hdecl⟩ := bind_eq_ok hdecl
                    have he0 : e0 = en6 := by
                      split at hsafety
                      · exact (Prod.mk.inj (Result.ok_injective hsafety)).1.symm
                      · obtain ⟨_, _, hsafety⟩ := bind_eq_ok hsafety
                        exact (Prod.mk.inj (Result.ok_injective hsafety)).1.symm
                    exact (Prod.mk.inj (Result.ok_injective hdecl)).1.symm.trans he0
                  · exact (Prod.mk.inj (Result.ok_injective hdecl)).1.symm
              subst hsame
              change Std.bind (error.ErrorDiagnostic.structured _ _ _) _ = Result.ok _ at done2
              obtain ⟨err, herr, done3⟩ := bind_eq_ok done2
              have hno := structured_noStorage herr
              exact finish hp16 (fun _ e he => by cases he; exact error_ok_of_noStorage hno)
                (Prod.mk.inj (Result.ok_injective done3))

end Layered.Stateful
