import Layered.Stateful.Phys
import Layered.Nbe.Physical.EngineTermsFrame

/-!
# Pure physical `Engine`, `Checker`, `Error::import`, and `native::authorized` frame lemmas (Milestone 2, `stateful-layer-frame.md` §§3–4)

Establishes `EngineTermsPhysOK` (name-blind) and `EnginePhysOK` (name-bounded) preservation and
`TermsPrefix` across every `nbe::Engine`, `check::Checker`, `Error::attach`, `Error::import`, and
`native::authorized` entry point on both `Ok` and `Err` outcomes — with zero premises on `EnvOK`,
`StoreInv`, or `CachedContextOK`, and uniformly on both live inputs (`base_len = 0`) and worker
forks (`base_len > 0`).

`EngineTermsPhysOK` and `EngineNamesOK` are kept separate (do not merge them): inside
`Nested::check_zero_rank_inner`, `Nested::new_template` mints synthetic auxiliary name ids counted
down from `u32::MAX` (`fresh_local_name`) and `replace_ctors` stores `Node::Const` nodes with those
out-of-table ids in `input.t`. Between the first `replace_ctors` and the single `input.t.rewind(t_cp)`
after the group loop, global `TermNamesIn` — and hence `EngineNamesOK` — is false, while `tmpl.bind`
and subsequent groups' `Nested::new_template` (`param_locals`) still execute under `EngineTermsPhysOK`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Nbe.Physical

namespace Layered.Stateful

/-! ### Pure physical `Store`, `Engine`, `Error`, and `Failure` predicates (`stateful-layer-frame.md` §3.1) -/

/-- Name-blind string-handle bound on `nbe::Store`: every `Val::Str(e)` pushed into `s.vals` is
a valid handle into `nodes`. -/
def StoreStrIn (s : nbe.Store) (nodes : verified_arena.Arena expr_ast.Node) : Prop :=
  ∀ (i : Nat) (slot : nbe.Slot) (e : U32),
    s.vals.val[i]? = some slot → slot.val = .Str e → e.val < arenaLen nodes

/-- Name-boundedness half of `StorePhysOK`: every `Name` handle inside `s.u.levels` or `s.vals`'s
`Head::{Const, Proj}` is interned in `names`. -/
structure StoreNamesOK (s : nbe.Store)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ (i : Nat) (slot : nbe.Slot), s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True

/-- Pure physical invariant of an `nbe::Store` relative to `(nodes, names)`.
Factors into the name-blind handle bound `StoreStrIn` and the name bound `StoreNamesOK`. -/
structure StorePhysOK (s : nbe.Store) (nodes : verified_arena.Arena expr_ast.Node)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  strIn : StoreStrIn s nodes
  names : StoreNamesOK s names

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

/-- Name-blind expression handle bound on a diagnostic expression. -/
def DiagExprSourceIn (de : nbe.diagnostic.DiagnosticExpr)
    (nodes : verified_arena.Arena expr_ast.Node) : Prop :=
  match de with
  | .Source _ e => e.val < arenaLen nodes
  | _ => True

/-- Name-boundedness half of a diagnostic expression. -/
def DiagExprProjIn (de : nbe.diagnostic.DiagnosticExpr)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match de with
  | .Projection _ n _ => n.val < arenaLen names
  | _ => True

/-- Name-blind half of a `DiagnosticKind`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< arenaLen nodes`, and every carried error has no storage yet. -/
def DiagKindExprPhysOK (kind : nbe.diagnostic.DiagnosticKind)
    (nodes : verified_arena.Arena expr_ast.Node) : Prop :=
  match kind with
  | .Mismatch m => m.e.val < arenaLen nodes ∧ m.a.val < arenaLen nodes
  | .FunExpected de err | .InvalidProj de err => DiagExprSourceIn de nodes ∧ ErrorNoStorage err
  | .TypeExpected de | .AppTypeMismatch de _ _ => DiagExprSourceIn de nodes
  | .LetTypeMismatch e _ _ => e.val < arenaLen nodes
  | .ExprTypeMismatch _ _ => True

/-- Name-bounded half of a `DiagnosticKind`: every `Projection` name is interned in `names`. -/
def DiagKindNamesOK (kind : nbe.diagnostic.DiagnosticKind)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match kind with
  | .FunExpected de _ | .InvalidProj de _ | .TypeExpected de | .AppTypeMismatch de _ _ =>
    DiagExprProjIn de names
  | _ => True

/-- Name-blind half of `FailurePhysOK`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< arenaLen nodes`, and every carried error has no storage yet. -/
def FailureExprPhysOK (f : nbe.Failure) (nodes : verified_arena.Arena expr_ast.Node) : Prop :=
  match f with
  | .Error err => ErrorNoStorage err
  | .Diagnostic pd => DiagKindExprPhysOK pd.kind nodes

/-- Name-bounded half of `FailurePhysOK`: every binder and `Projection` name inside `pd` is
interned in `names`. -/
def FailureNamesOK (f : nbe.Failure)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match f with
  | .Error _ => True
  | .Diagnostic pd =>
    (∀ b ∈ pd.binders.val, ∀ n, b.2.2 = some n → n.val < arenaLen names) ∧
    DiagKindNamesOK pd.kind names

/-- Full failure invariant pairing `FailureExprPhysOK` and `FailureNamesOK`. -/
structure FailurePhysOK (f : nbe.Failure) (nodes : verified_arena.Arena expr_ast.Node)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  expr : FailureExprPhysOK f nodes
  names : FailureNamesOK f names

/-- Name-blind physical invariant of an `nbe::Engine`. Takes NO premise on `TermNamesIn`,
`EnvNamesIn`, `EnvOK`, `StoreInv`, `CachedContextOK`, or `World`. Kept separate from
`EngineNamesOK` so `Nested::check_zero_rank_inner` (which stores synthetic out-of-table template
name ids in `input.t` until `input.t.rewind(t_cp)`) can run `Checker` methods without global
`TermNamesIn`. -/
structure EngineTermsPhysOK (en : nbe.Engine) : Prop where
  terms    : TermsPhysOK en.t
  storeStr : StoreStrIn en.s en.t.scope.nodes
  locals   : LocalsIn en.locals en.t.scope.nodes
  frozen   : en.nodes.val <+: arenaVals en.t.scope.nodes ∧
             en.«meta».val <+: arenaVals en.t.scope.«meta»

/-- Name-boundedness companion to `EngineTermsPhysOK` over row table `rows`. Works uniformly at
both captured contexts and `Context::LIVE`, and on both live inputs and worker forks. -/
structure EngineNamesOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  tNames     : TermNamesIn en.t en.env.names
  storeNames : StoreNamesOK en.s en.env.names
  envRows    : EnvRows en.env rows
  envNames   : EnvNamesIn rows (arenaLen en.env.names)
  keys       : NameKeysOK en.env
  known      : KnownNamesIn en.known en.env.names
  ctxNames   : ContextNamesIn en.context en.env.names
  params     : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names

/-- Full pure physical invariant of an `nbe::Engine`: the name-blind half `EngineTermsPhysOK`
paired with the name-bounded companion `EngineNamesOK`. -/
structure EnginePhysOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  terms : EngineTermsPhysOK en
  names : EngineNamesOK rows en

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

/-! ### Steps 2–4: Name-blind (`EngineTermsPhysOK`) and full (`EnginePhysOK`) frames for
`export_level`, `quote`, core evaluator, and `diagnostic::verdict` -/

/-- Step 2 (name-blind half): `Engine.export_level` preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem export_level_terms_phys_frame {en en' : nbe.Engine} {l l' : U32}
    (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.export_level en l = .ok (l', en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧ l'.val < arenaLen en'.t.u.levels := by
  sorry

/-- Step 2 (full): `Engine.export_level` preserves `EnginePhysOK` and `TermsPrefix`.
Proof idea: structural recursion on `en.s.u.levels[l]`, using `StoreNamesOK.lvlNames` +
`terms_level_phys_frame`. -/
theorem export_level_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {l l' : U32} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.export_level en l = .ok (l', en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧ l'.val < arenaLen en'.t.u.levels := by
  sorry

/-- Step 3 (name-blind half): `Engine.quote` preserves `EngineTermsPhysOK`, `TermsPrefix`,
and `FailureExprPhysOK` on `Err`. -/
theorem quote_terms_phys_frame {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Failure} (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.quote en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < arenaLen en'.t.scope.nodes) ∧
    (∀ f, r = .Err f → FailureExprPhysOK f en'.t.scope.nodes) := by
  sorry

/-- Step 3 (full): `Engine.quote` preserves `EnginePhysOK`, `TermsPrefix`, and `FailurePhysOK` on `Err`.
Proof idea: mutual recursion over `quote` using `export_level_phys_frame`, `StoreStrIn`,
`StoreNamesOK.valNames`, and `terms_{node,constant,app}_phys_frame`. -/
theorem quote_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Failure} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.quote en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < arenaLen en'.t.scope.nodes) ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

/-- Step 1 (name-blind half): core evaluator calls preserve `EngineTermsPhysOK` (`en'.t = en.t`,
`StoreStrIn`, and `FailureExprPhysOK` on `Err`) with zero `TermNamesIn`/`EnvOK`/`StoreInv` premises. -/
theorem engine_eval_terms_phys_frame {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Failure}
    (hp : EngineTermsPhysOK en) (he : e.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.eval en envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t ∧
    (∀ f, r = .Err f → FailureExprPhysOK f en'.t.scope.nodes) := by
  sorry

theorem engine_infer_terms_phys_frame {en en' : nbe.Engine}
    {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Failure}
    (hp : EngineTermsPhysOK en) (he : e.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t ∧
    (∀ f, r = .Err f → FailureExprPhysOK f en'.t.scope.nodes) := by
  sorry

theorem engine_whnf_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Failure}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.whnf en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t ∧
    (∀ f, r = .Err f → FailureExprPhysOK f en'.t.scope.nodes) := by
  sorry

/-- Step 1 (full): core evaluator calls preserve `EnginePhysOK` (`en'.t = en.t`, `StorePhysOK`, and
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

/-- Step 4a (name-blind): `nbe.diagnostic.diagnostic_expr` (`exact_vars` + `quote` loop +
optional `export_level`/`instantiate_levels` + `subst_many`) preserves `EngineTermsPhysOK`,
`TermsPrefix`, output bound on `Ok`, and `FailureExprPhysOK` on `Err`. -/
theorem diagnostic_expr_terms_phys_frame {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Failure}
    (hp : EngineTermsPhysOK en) (he : e.val < arenaLen en.t.scope.nodes)
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < arenaLen en'.t.scope.nodes) ∧
    (∀ f, r = .Err f → FailureExprPhysOK f en'.t.scope.nodes) := by
  sorry

/-- Step 4a (full): `nbe.diagnostic.diagnostic_expr` preserves `EnginePhysOK`, `TermsPrefix`,
output bound on `Ok`, and `FailurePhysOK` on `Err`. -/
theorem diagnostic_expr_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Failure}
    (hp : EnginePhysOK rows en) (he : e.val < arenaLen en.t.scope.nodes)
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < arenaLen en'.t.scope.nodes) ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

/-- Step 4b (name-blind): `nbe.diagnostic.diagnostic_term` dispatches to `quote`,
`diagnostic_expr`, `Terms::app`, and `Terms::node(Proj)`, preserving `EngineTermsPhysOK`,
`TermsPrefix`, output bound on `Ok`, and `FailureExprPhysOK` on `Err`. -/
theorem diagnostic_term_terms_phys_frame {en en' : nbe.Engine}
    {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Failure}
    (hp : EngineTermsPhysOK en) (hde : DiagExprSourceIn de en.t.scope.nodes)
    (h : nbe.diagnostic.diagnostic_term en de = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < arenaLen en'.t.scope.nodes) ∧
    (∀ f, r = .Err f → FailureExprPhysOK f en'.t.scope.nodes) := by
  sorry

/-- Step 4b (full): `nbe.diagnostic.diagnostic_term` preserves `EnginePhysOK`, `TermsPrefix`,
output bound on `Ok`, and `FailurePhysOK` on `Err`. -/
theorem diagnostic_term_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Failure}
    (hp : EnginePhysOK rows en)
    (hde : DiagExprSourceIn de en.t.scope.nodes ∧ DiagExprProjIn de en.env.names)
    (h : nbe.diagnostic.diagnostic_term en de = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < arenaLen en'.t.scope.nodes) ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

/-- Step 4c (name-blind): `nbe.diagnostic.build_diagnostic` preserves `EngineTermsPhysOK` and
`TermsPrefix`, returning an `ErrorNoStorage` error on `Ok` and `FailureExprPhysOK` on `Err`. -/
theorem build_diagnostic_terms_phys_frame {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind}
    {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Failure}
    (hp : EngineTermsPhysOK en)
    (hkind : DiagKindExprPhysOK kind en.t.scope.nodes)
    (h : nbe.diagnostic.build_diagnostic en kind = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Ok err → ErrorNoStorage err) ∧
    (∀ f, r = .Err f → FailureExprPhysOK f en'.t.scope.nodes) := by
  sorry

/-- Step 4c (full): `nbe.diagnostic.build_diagnostic` preserves `EnginePhysOK` and `TermsPrefix`,
returning an `ErrorNoStorage` error on `Ok` and `FailurePhysOK` on `Err`. -/
theorem build_diagnostic_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind}
    {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Failure}
    (hp : EnginePhysOK rows en)
    (hkind : DiagKindExprPhysOK kind en.t.scope.nodes ∧ DiagKindNamesOK kind en.env.names)
    (h : nbe.diagnostic.build_diagnostic en kind = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Ok err → ErrorNoStorage err) ∧
    (∀ f, r = .Err f → FailurePhysOK f en'.t.scope.nodes en'.env.names) := by
  sorry

/-- Step 4d (name-blind): `nbe.diagnostic.exception` loops over `build_diagnostic` + binder
quoting, preserving `EngineTermsPhysOK` and `TermsPrefix` and returning an `ErrorNoStorage` error. -/
theorem exception_terms_phys_frame {en en' : nbe.Engine}
    {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (hp : EngineTermsPhysOK en) (hf : FailureExprPhysOK f en.t.scope.nodes)
    (h : nbe.diagnostic.exception en f = .ok (err, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧ ErrorNoStorage err := by
  sorry

/-- Step 4d (full): `nbe.diagnostic.exception` preserves `EnginePhysOK` and `TermsPrefix`,
returning an `ErrorNoStorage` error (discharging `error_attach_phys_ok`'s precondition). -/
theorem exception_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (hp : EnginePhysOK rows en) (hf : FailurePhysOK f en.t.scope.nodes en.env.names)
    (h : nbe.diagnostic.exception en f = .ok (err, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧ ErrorNoStorage err := by
  sorry

/-- Step 4e: `Error::attach` builds a private `Terms` satisfying `ErrorPhysOK`, leaving `t` untouched. -/
theorem error_attach_phys_ok {t : term.Terms} {ev : env.Environment}
    {err err' : error_ast.Error error.Diagnostic}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hno : ErrorNoStorage err)
    (hcall : error.ErrorDiagnostic.attach err t ev = .ok err') :
    ErrorPhysOK err' ev.names := by
  sorry

/-- Step 4 (name-blind half): `nbe.diagnostic.verdict` preserves `EngineTermsPhysOK` and
`TermsPrefix` on both `Ok` and `Err` without any `TermNamesIn` premise (`Diagnostic::attach`
takes `&Terms` immutably). -/
theorem diagnostic_verdict_terms_phys_frame {T : Type}
    {en en' : nbe.Engine} {r : core.result.Result T nbe.Failure}
    {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (hf : ∀ f, r = .Err f → FailureExprPhysOK f en.t.scope.nodes)
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  sorry

/-- Step 4 (full): `nbe.diagnostic.verdict` preserves `EnginePhysOK`, `TermsPrefix`, and establishes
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

/-! ### Step 5: Public `Engine`, `Checker`, and `Error::import` physical frames
(name-blind `*_terms_phys_frame` and full `*_phys_frame` halves) -/

/-- Name-blind `Engine.check_decl_type`: preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem engine_check_decl_type_terms_phys_frame {en en' : nbe.Engine}
    {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (hty : ty.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.check_decl_type en ty = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  sorry

/-- `Engine.check_decl_type` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_check_decl_type_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (hty : ty.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.check_decl_type en ty = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- Name-blind `Engine.check_decl_value`: preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem engine_check_decl_value_terms_phys_frame {en en' : nbe.Engine}
    {val ty : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (hval : val.val < arenaLen en.t.scope.nodes) (hty : ty.val < arenaLen en.t.scope.nodes)
    (h : nbe.Engine.check_decl_value en val ty = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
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

/-- Name-blind `Engine.read_back`: preserves `EngineTermsPhysOK`, `TermsPrefix`, and output bound. -/
theorem engine_read_back_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.read_back en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < arenaLen en'.t.scope.nodes) := by
  sorry

/-- `Engine.read_back` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_read_back_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.read_back en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < arenaLen en'.t.scope.nodes) ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- Name-blind `Engine.weak_head`: preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem engine_weak_head_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.weak_head en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  sorry

/-- `Engine.weak_head` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_weak_head_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.weak_head en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- Name-blind `Engine.types_agree`: preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem engine_types_agree_terms_phys_frame {en en' : nbe.Engine}
    {x y : nbe.V} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.types_agree en x y = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  sorry

/-- `Engine.types_agree` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_types_agree_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {x y : nbe.V} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.types_agree en x y = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- Name-blind `Checker.with_safety`: establishes `EngineTermsPhysOK` from `TermsPhysOK` and
`StoreStrIn` alone (zero `TermNamesIn` premise — used by `Nested::new_template` inside
`check_zero_rank_inner`). -/
theorem checker_with_safety_terms_phys_ok {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32}
    {u : Bool} {ck : check.Checker}
    (ht : TermsPhysOK t) (hst : StoreStrIn st t.scope.nodes)
    (hcall : check.Checker.with_safety t ev ctx st params u = .ok ck) :
    EngineTermsPhysOK ck.en ∧ ck.en.t = t ∧ ck.en.env = ev := by
  sorry

/-- Name-blind `Checker.bind`: uses only `abstract_range`/`abstract_free`/`Terms::node(Lam/Pi)`,
preserving `EngineTermsPhysOK`, `TermsPrefix`, and output bound with zero `TermNamesIn` premise
(covers `Nested.bind` inside `check_zero_rank_inner`). -/
theorem checker_bind_terms_phys_frame {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (hp : EngineTermsPhysOK ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < arenaLen ck.en.t.scope.nodes)
    (hbody : body.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    res.val < arenaLen ck'.en.t.scope.nodes := by
  sorry

/-- Name-blind `Checker.local`: pushes a local and allocates `Node::Free`, preserving
`EngineTermsPhysOK` and `TermsPrefix`. -/
theorem checker_local_terms_phys_frame {ck ck' : check.Checker}
    {ty res : U32} {val binder : Option U32}
    (hp : EngineTermsPhysOK ck.en)
    (hty : ty.val < arenaLen ck.en.t.scope.nodes)
    (hval : ∀ v, val = some v → v.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.local ck ty val binder = .ok (res, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    res.val < arenaLen ck'.en.t.scope.nodes := by
  sorry

/-- Name-blind `Checker.checked_local`: preserves `EngineTermsPhysOK` and `TermsPrefix` across
every `param_locals` iteration in `Nested::new_template` (zero `TermNamesIn` premise). -/
theorem checker_checked_local_terms_phys_frame {ck ck' : check.Checker}
    {ty : U32} {binder : Option U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (hty : ty.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.checked_local ck ty binder = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ res, r = .Ok res → res.val < arenaLen ck'.en.t.scope.nodes) := by
  sorry

/-- Name-blind `Checker.pi`: preserves `EngineTermsPhysOK`, `TermsPrefix`, and output bounds
across `param_locals` (zero `TermNamesIn` premise). -/
theorem checker_pi_terms_phys_frame {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (he : e.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.pi ck e = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ a b c, r = .Ok (a, b, c) →
      a.val < arenaLen ck'.en.t.scope.nodes ∧
      b.val < arenaLen ck'.en.t.scope.nodes ∧
      c.val < arenaLen ck'.en.t.scope.nodes) := by
  sorry

/-- Name-blind `Checker.{infer, defeq, whnf}`: preserve `EngineTermsPhysOK` and `TermsPrefix`
on both `Ok` and `Err` outcomes with zero `TermNamesIn` premise. -/
theorem checker_infer_terms_phys_frame {ck ck' : check.Checker}
    {e : U32} {check1 : Bool} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (he : e.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.infer ck e check1 = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < arenaLen ck'.en.t.scope.nodes) := by
  sorry

theorem checker_defeq_terms_phys_frame {ck ck' : check.Checker}
    {a b : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en)
    (ha : a.val < arenaLen ck.en.t.scope.nodes) (hb : b.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.defeq ck a b = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t := by
  sorry

theorem checker_whnf_terms_phys_frame {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (he : e.val < arenaLen ck.en.t.scope.nodes)
    (h : check.Checker.whnf ck e = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < arenaLen ck'.en.t.scope.nodes) := by
  sorry

/-- Full `Checker.{infer, defeq, whnf}` preserve `EnginePhysOK`, `TermsPrefix`, and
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
(so caller `StoreStrIn` survives intact). -/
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

/-! ### Step 7: `StorePhysOK` / `StoreStrIn` lifecycle and `Engine::new` establishment -/

/-- `Store::default` satisfies `StorePhysOK` (hence `StoreStrIn` and `StoreNamesOK`) for any
`nodes` and `names` arenas. -/
theorem storePhysOK_default {st : nbe.Store}
    {nodes : verified_arena.Arena expr_ast.Node}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.Insts.CoreDefaultDefault.default = .ok st) :
    StorePhysOK st nodes names := by
  sorry

/-- `StoreStrIn` is preserved when `nodes` grows (name-blind monotonicity). -/
theorem storeStrIn_mono {st : nbe.Store} {t₀ t : term.Terms}
    (hs : StoreStrIn st t₀.scope.nodes) (ht : TermsPrefix t₀ t) :
    StoreStrIn st t.scope.nodes := by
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

/-- Name-blind `Engine::new`: establishes `EngineTermsPhysOK` from `TermsPhysOK` and `StoreStrIn`
alone (zero `TermNamesIn` premise). -/
theorem engine_new_terms_phys_ok {t : term.Terms}
    {nodesB : Option (storage.Base expr_ast.Node)}
    {metaB : Option (storage.Base scope_backend.Meta)}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {u p : Bool} {en : nbe.Engine}
    (ht : TermsPhysOK t) (hst : StoreStrIn st t.scope.nodes)
    (hcall : nbe.Engine.new t nodesB metaB ev ctx st params u p = .ok en) :
    EngineTermsPhysOK en := by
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
    (hparams : ∀ x ∈ params.val, x.val < arenaLen ev.names)
    (hcall : nbe.Engine.new t nodesB metaB ev ctx st params u p = .ok en) :
    EnginePhysOK rows en := by
  sorry

end Layered.Stateful
