import Layered.Stateful.Phys
import Layered.Nbe.Physical.EngineTermsFrame

/-!
# Pure physical `Engine`, `Checker`, `Error::import`, and `native::authorized` frame lemmas (Milestone 2, `stateful-layer-frame.md` §§3–4)

Establishes `EnginePhysOK` preservation and `TermsPrefix` across every `nbe::Engine`,
`check::Checker`, `Error::attach`, `Error::import`, and `native::authorized` entry point on both
`Ok` and `Err` outcomes — with zero premises on `EnvOK`, `StoreInv`, or `CachedContextOK`, and
uniformly on both live inputs (`base_len = 0`) and worker forks (`base_len > 0`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Nbe.Physical

namespace Layered.Stateful

/-! ### Pure physical `Store`, `Engine`, `Error`, and `Failure` predicates (`stateful-layer-frame.md` §3.1) -/

/-- Purely syntactic bounds on `nbe::Store`: every `Val::Str(e)` holds an in-range node handle,
and every `Name` handle inside `s.u.levels` and `s.vals` is interned in `names`.
No semantic `StoreInv` and no `EnvOK`. -/
structure StorePhysOK (s : nbe.Store) (nodes : verified_arena.Arena expr_ast.Node)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  strIn    : ∀ (i : Nat) (slot : nbe.Slot) (e : U32),
      s.vals.val[i]? = some slot → slot.val = .Str e → e.val < arenaLen nodes
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ (i : Nat) (slot : nbe.Slot), s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True

/-- Every resolved `Option Name` inside a `nbe::Known` is below `arenaLen names`. -/
def KnownNamesIn (k : nbe.Known) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ n, k.nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_zero = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_succ = some n → n.val < arenaLen names) ∧
  (∀ n, k.string = some n → n.val < arenaLen names) ∧
  (∀ n, k.string_of_list = some n → n.val < arenaLen names) ∧
  (∀ n, k.char_ = some n → n.val < arenaLen names) ∧
  (∀ n, k.char_of_nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.list = some n → n.val < arenaLen names) ∧
  (∀ n, k.list_nil = some n → n.val < arenaLen names) ∧
  (∀ n, k.list_cons = some n → n.val < arenaLen names) ∧
  (∀ n, k.bool_true = some n → n.val < arenaLen names) ∧
  (∀ n, k.bool_false = some n → n.val < arenaLen names) ∧
  (∀ n, k.eager_reduce = some n → n.val < arenaLen names) ∧
  (∀ n, k.and = some n → n.val < arenaLen names)

/-- Every resolved `Option Name` inside a `synthetic::Context` is interned in `names`. -/
def ContextNamesIn (ctx : synthetic.Context)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ o ∈ ctx.names.val, ∀ n, o = some n → n.val < arenaLen names) ∧
  KnownNamesIn ctx.known names

/-- Every local declaration registered on `Engine.locals` holds in-range expression handles. -/
def LocalsIn (locals : alloc.vec.Vec (U32 × Option U32))
    (nodes : verified_arena.Arena expr_ast.Node) : Prop :=
  ∀ p ∈ locals.val, p.1.val < arenaLen nodes ∧ ∀ v, p.2 = some v → v.val < arenaLen nodes

/-- Pure physical invariant of an `nbe::Engine` over row table `rows`.
Works uniformly at both captured contexts and `Context::LIVE`, and on both live inputs and worker
forks (`base_len > 0`), with zero `EnvOK`/`StoreInv`/`CachedContextOK` premises. -/
structure EnginePhysOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  terms    : TermsPhysOK en.t
  tNames   : TermNamesIn en.t en.env.names
  store    : StorePhysOK en.s en.t.scope.nodes en.env.names
  envRows  : EnvRows en.env rows
  envNames : EnvNamesIn rows (arenaLen en.env.names)
  keys     : NameKeysOK en.env
  known    : KnownNamesIn en.known en.env.names
  ctxNames : ContextNamesIn en.context en.env.names
  params   : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  locals   : LocalsIn en.locals en.t.scope.nodes
  frozen   : en.nodes.val <+: arenaVals en.t.scope.nodes ∧
             en.«meta».val <+: arenaVals en.t.scope.«meta»

/-- Extract the optional `error.Storage` attached to an `error_ast.Error error.Diagnostic`. -/
def errorStorage (err : error_ast.Error error.Diagnostic) : Option error.Storage :=
  match err with
  | .Invalid d | .Unsupported d => d.storage

/-- Every error whose `Diagnostic.storage` was attached carries well-formed, name-bounded terms. -/
def ErrorPhysOK (err : error_ast.Error error.Diagnostic)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ st, errorStorage err = some st → TermsPhysOK st.terms ∧ TermNamesIn st.terms names

/-- An error no `attach` has run on yet. -/
def ErrorNoStorage (err : error_ast.Error error.Diagnostic) : Prop :=
  errorStorage err = none

/-- The handles of a diagnostic expression are in range. -/
def DiagExprIn (de : nbe.diagnostic.DiagnosticExpr) (nodes : verified_arena.Arena expr_ast.Node)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match de with
  | .Source _ e => e.val < arenaLen nodes
  | .Projection _ n _ => n.val < arenaLen names
  | _ => True

/-- Every `Name` inside a `PendingDiagnostic` is interned in `names`, every `Source`/`Mismatch`
expression handle is `< arenaLen nodes`, and every inner error carries no storage yet. -/
def FailurePhysOK (f : nbe.Failure) (nodes : verified_arena.Arena expr_ast.Node)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match f with
  | .Error err => ErrorNoStorage err
  | .Diagnostic pd =>
    (∀ b ∈ pd.binders.val, ∀ n, b.2.2 = some n → n.val < arenaLen names) ∧
    match pd.kind with
    | .Mismatch m => m.e.val < arenaLen nodes ∧ m.a.val < arenaLen nodes
    | .FunExpected de err | .InvalidProj de err => DiagExprIn de nodes names ∧ ErrorNoStorage err
    | .TypeExpected de | .AppTypeMismatch de _ _ => DiagExprIn de nodes names
    | .LetTypeMismatch e _ _ => e.val < arenaLen nodes
    | .ExprTypeMismatch _ _ => True

/-! ### Step 1: Core evaluator terms-frame projections (`stateful-layer-frame.md` §0.1, §3.2) -/

/-- Core `Engine.eval` never mutates `en.t` (`evaluator_keeps_terms`). -/
theorem engine_eval_terms_frame {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32}
    {r : core.result.Result nbe.V nbe.Failure}
    (h : nbe.Engine.eval en envId e = .ok (r, en')) : en'.t = en.t := by
  sorry

theorem engine_conv_types_terms_frame {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool nbe.Failure}
    (h : nbe.Engine.conv_types en x y = .ok (r, en')) : en'.t = en.t := by
  sorry

theorem engine_sort_level_terms_frame {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Failure}
    (h : nbe.Engine.sort_level en v = .ok (r, en')) : en'.t = en.t := by
  sorry

theorem engine_check_telescope_terms_frame {en en' : nbe.Engine} {ty : U32}
    {r : core.result.Result U32 nbe.Failure}
    (h : nbe.Engine.check_telescope en ty = .ok (r, en')) : en'.t = en.t := by
  sorry

theorem engine_check_value_terms_frame {en en' : nbe.Engine} {val ty : U32}
    {r : core.result.Result Bool nbe.Failure}
    (h : nbe.Engine.check_value en val ty = .ok (r, en')) : en'.t = en.t := by
  sorry

/-! ### Steps 2–4: `StorePhysOK`, `export_level`, `quote`, and `diagnostic::verdict` -/

/-- Step 2: `Engine.export_level` preserves `EnginePhysOK` and `TermsPrefix`.
Proof idea: structural recursion on `en.s.u.levels[l]`, using `StorePhysOK.lvlNames` +
`terms_level_phys_frame`. -/
theorem export_level_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {l l' : U32} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.export_level en l = .ok (l', en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧ l'.val < arenaLen en'.t.u.levels := by
  sorry

/-- Step 2: `Engine.quote` preserves `EnginePhysOK`, `TermsPrefix`, and `FailurePhysOK` on `Err`.
Proof idea: mutual recursion over `quote` using `export_level_phys_frame`, `StorePhysOK.strIn`,
`StorePhysOK.valNames`, and `terms_{node,constant,app}_phys_frame`. -/
theorem quote_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Failure} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.quote en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < arenaLen en'.t.scope.nodes) ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

/-- Step 3: core evaluator calls preserve `EnginePhysOK` (`en'.t = en.t`, `StorePhysOK`, and
`FailurePhysOK` on `Err`) with zero `EnvOK`/`StoreInv` premises. -/
theorem engine_eval_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Failure}
    (hp : EnginePhysOK rows en) (he : e.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.eval en envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

theorem engine_infer_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Failure}
    (hp : EnginePhysOK rows en) (he : e.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

theorem engine_whnf_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Failure}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.whnf en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

/-- Step 4: `Error::attach` builds a private `Terms` satisfying `ErrorPhysOK`, leaving `t` untouched. -/
theorem error_attach_phys_ok {t : term.Terms} {ev : env.Environment}
    {err err' : error_ast.Error error.Diagnostic}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hcall : error.ErrorDiagnostic.attach err t ev = .ok err') :
    ErrorPhysOK err' ev.names := by
  sorry

/-- Step 4: `nbe.diagnostic.verdict` preserves `EnginePhysOK`, `TermsPrefix`, and establishes
`ErrorPhysOK` on `Err` from `FailurePhysOK`.
Proof idea: on `.Ok`, returns unchanged; on `.Err f`, runs `build_diagnostic`
(`terms_instantiate_levels_phys_frame`, `terms_subst_many_phys_frame`, `quote_phys_frame`) and
`error_attach_phys_ok`. -/
theorem diagnostic_verdict_phys_frame {T : Type} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {r : core.result.Result T nbe.Failure}
    {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en)
    (hf : ∀ f, r = .Err f → FailurePhysOK f en.t.scope.nodes en.env.names)
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r' = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-! ### Step 5: Public `Engine`, `Checker`, and `Error::import` physical frames -/

/-- `Engine.check_decl_type` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_check_decl_type_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (hty : ty.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.check_decl_type en ty = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- `Engine.check_decl_value` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_check_decl_value_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {val ty : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en)
    (hval : val.val < arenaLen en.t.scope.nodes) (hty : ty.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.check_decl_value en val ty = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- `Engine.read_back` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_read_back_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.read_back en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < arenaLen en'.t.scope.nodes) ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- `Engine.weak_head` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_weak_head_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.weak_head en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- `Engine.types_agree` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_types_agree_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {x y : nbe.V} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.types_agree en x y = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- `Checker.{infer, defeq, whnf}` preserve `EnginePhysOK`, `TermsPrefix`, and
`ErrorPhysOK` on both `Ok` and `Err` outcomes (enabling non-poisoning refused queries). -/
theorem checker_infer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {check1 : Bool} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.infer ck e check1 = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < arenaLen ck'.en.t.scope.nodes) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  sorry

theorem checker_defeq_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {a b : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (ha : a.val < arenaLen ck.en.t.scope.nodes) (hb : b.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.defeq ck a b = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  sorry

theorem checker_whnf_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.whnf ck e = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < arenaLen ck'.en.t.scope.nodes) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  sorry

/-- `Error::import` into a caller's `Terms` preserves `TermsPhysOK`, `TermNamesIn`, and
`TermsPrefix` whenever `ErrorPhysOK err names` holds (`parse.rs:1844`, worker error import). -/
theorem error_import_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {err err' : error_ast.Error error.Diagnostic}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (herr : ErrorPhysOK err names)
    (hcall : error.ErrorDiagnostic.import err t = .ok (err', t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' := by
  sorry

/-! ### Step 6: `native::authorized` physical frame (preserves `arenaVals` via rewind) -/

/-- `native::authorized` builds schema terms on a temporary checkpoint of `t` and rewinds back to
the exact pre-call arena lengths, preserving `TermsPhysOK`, `TermNamesIn`, and exact `arenaVals`
(so caller `StorePhysOK.strIn` survives intact). -/
theorem native_authorized_phys_frame {rows : U32 → Option env.Decl}
    {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {vs vs' : NativeVerdicts} {n : U32} {b : Bool}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
    (hcall : native.authorized t ev ctx vs n = .ok (b, t', vs')) :
    TermsPhysOK t' ∧ TermNamesIn t' ev.names ∧
    arenaVals t'.scope.nodes = arenaVals t.scope.nodes ∧
    arenaVals t'.scope.«meta» = arenaVals t.scope.«meta» ∧
    arenaVals t'.u.levels = arenaVals t.u.levels := by
  sorry

/-! ### Step 7: `StorePhysOK` lifecycle and `Engine::new` establishment -/

/-- `Store::default` satisfies `StorePhysOK` for any `nodes` and `names` arenas. -/
theorem storePhysOK_default {st : nbe.Store}
    {nodes : verified_arena.Arena expr_ast.Node}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.Insts.CoreDefaultDefault.default = .ok st) :
    StorePhysOK st nodes names := by
  sorry

/-- `StorePhysOK` is preserved when `nodes` and `names` grow. -/
theorem storePhysOK_mono {st : nbe.Store} {t₀ t : term.Terms} {e₀ e : env.Environment}
    (hs : StorePhysOK st t₀.scope.nodes e₀.names)
    (ht : TermsPrefix t₀ t) (hn : NamesPrefix e₀ e) :
    StorePhysOK st t.scope.nodes e.names := by
  sorry

/-- `Store::clear` resets all value and level arenas to empty/sentinel slots, establishing `StorePhysOK`. -/
theorem storePhysOK_clear {st st' : nbe.Store}
    {nodes : verified_arena.Arena expr_ast.Node}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.clear st = .ok st') :
    StorePhysOK st' nodes names := by
  sorry

/-- `Store::release_values` keeps only `native`/`signatures`/`generation`/`verdict_known`, establishing `StorePhysOK`. -/
theorem storePhysOK_release_values {st st' : nbe.Store}
    {nodes : verified_arena.Arena expr_ast.Node}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.release_values st = .ok st') :
    StorePhysOK st' nodes names := by
  sorry

/-- `Store::reset_keeping_verdicts` resets value/level arenas while preserving verdicts, establishing `StorePhysOK`. -/
theorem storePhysOK_reset_keeping_verdicts {st st' : nbe.Store}
    {nodes : verified_arena.Arena expr_ast.Node}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.reset_keeping_verdicts st = .ok st') :
    StorePhysOK st' nodes names := by
  sorry

/-- `Store::with_verdicts` builds a fresh store with empty value/level arenas, establishing `StorePhysOK`. -/
theorem storePhysOK_with_verdicts {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    {nodes : verified_arena.Arena expr_ast.Node}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st nodes names := by
  sorry

/-- `Store::for_context` preserves `StorePhysOK` on both the generation-hit (reused values) and
generation-miss (fresh store keeping verdicts) branches. -/
theorem storePhysOK_for_context {st st' : nbe.Store} {ctx : synthetic.Context}
    {nodes : verified_arena.Arena expr_ast.Node}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hs : StorePhysOK st nodes names)
    (hcall : nbe.Store.for_context st ctx = .ok st') :
    StorePhysOK st' nodes names := by
  sorry

/-- `Engine::new` establishes `EnginePhysOK` on both main-thread inputs (`base_len = 0`) and
worker forks (`base_len > 0`) whenever the input terms, environment, context, store, and
parameter names satisfy the physical bounds. -/
theorem engine_new_phys_ok {rows : U32 → Option env.Decl}
    {t : term.Terms} {nodesB : Option (storage.Base expr_ast.Node)}
    {metaB : Option (storage.Base scope_backend.Meta)}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {u p : Bool} {en : nbe.Engine}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
    (hst : StorePhysOK st t.scope.nodes ev.names)
    (hcall : nbe.Engine.new t nodesB metaB ev ctx st params u p = .ok en) :
    EnginePhysOK rows en := by
  sorry

end Layered.Stateful
