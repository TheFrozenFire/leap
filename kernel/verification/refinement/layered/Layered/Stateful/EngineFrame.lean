import Layered.Stateful.Phys
import Layered.Nbe.Physical.EngineTermsFrame
import Layered.Check.VerdictProvenance
import Layered.Nbe.Physical.InitEngine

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
open Layered.Terms Layered.Check

namespace Layered.Stateful

/-! ### Pure physical `Store`, `Engine`, `Error`, and `Failure` predicates (`stateful-layer-frame.md` §3.1) -/

/-- Name-blind string-handle bound on `nbe::Store`: every `Val::Str(e)` pushed into `s.vals` is
a valid handle into the term store `sc`. -/
def StoreStrIn (s : nbe.Store) (sc : scope_backend.Storage) : Prop :=
  ∀ (i : Nat) (slot : nbe.Slot) (e : U32),
    s.vals.val[i]? = some slot → slot.val = .Str e → e.val < termLen sc

/-- Name-boundedness half of `StorePhysOK`: every `Name` handle inside `s.u.levels` or `s.vals`'s
`Head::{Const, Proj}` is interned in `names`. -/
structure StoreNamesOK (s : nbe.Store)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ (i : Nat) (slot : nbe.Slot), s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True

/-- Pure physical invariant of an `nbe::Store` relative to `(sc, names)`.
Factors into the name-blind handle bound `StoreStrIn` and the name bound `StoreNamesOK`. -/
structure StorePhysOK (s : nbe.Store) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  strIn : StoreStrIn s sc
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
    (sc : scope_backend.Storage) : Prop :=
  ∀ p ∈ locals.val, p.1.val < termLen sc ∧ ∀ v, p.2 = some v → v.val < termLen sc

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
    (sc : scope_backend.Storage) : Prop :=
  match de with
  | .Source _ e => e.val < termLen sc
  | _ => True

/-- Name-boundedness half of a diagnostic expression. -/
def DiagExprProjIn (de : nbe.diagnostic.DiagnosticExpr)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match de with
  | .Projection _ n _ => n.val < arenaLen names
  | _ => True

/-- Name-blind half of a `DiagnosticKind`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< termLen sc`, and every carried error has no storage yet. -/
def DiagKindExprPhysOK (kind : nbe.diagnostic.DiagnosticKind)
    (sc : scope_backend.Storage) : Prop :=
  match kind with
  | .Mismatch m => m.e.val < termLen sc ∧ m.a.val < termLen sc
  | .FunExpected de err | .InvalidProj de err => DiagExprSourceIn de sc ∧ ErrorNoStorage err
  | .TypeExpected de | .AppTypeMismatch de _ _ => DiagExprSourceIn de sc
  | .LetTypeMismatch e _ _ => e.val < termLen sc
  | .ExprTypeMismatch _ _ => True

/-- Name-bounded half of a `DiagnosticKind`: every `Projection` name is interned in `names`. -/
def DiagKindNamesOK (kind : nbe.diagnostic.DiagnosticKind)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match kind with
  | .FunExpected de _ | .InvalidProj de _ | .TypeExpected de | .AppTypeMismatch de _ _ =>
    DiagExprProjIn de names
  | _ => True

/-- Name-blind half of `FailurePhysOK`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< termLen sc`, and every carried error has no storage yet. -/
def FailureExprPhysOK (f : nbe.Failure) (sc : scope_backend.Storage) : Prop :=
  match f with
  | .Error err => ErrorNoStorage err
  | .Diagnostic pd => DiagKindExprPhysOK pd.kind sc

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
structure FailurePhysOK (f : nbe.Failure) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  expr : FailureExprPhysOK f sc
  names : FailureNamesOK f names

/-- Name-blind physical invariant of an `nbe::Engine`. Takes NO premise on `TermNamesIn`,
`EnvNamesIn`, `EnvOK`, `StoreInv`, `CachedContextOK`, or `World`. Kept separate from
`EngineNamesOK` so `Nested::check_zero_rank_inner` (which stores synthetic out-of-table template
name ids in `input.t` until `input.t.rewind(t_cp)`) can run `Checker` methods without global
`TermNamesIn`. -/
structure EngineTermsPhysOK (en : nbe.Engine) : Prop where
  terms    : TermsPhysOK en.t
  storeStr : StoreStrIn en.s en.t.scope
  locals   : LocalsIn en.locals en.t.scope
  frozen   : en.packed.val <+: arenaVals en.t.scope.packed ∧
             en.extra.val <+: arenaVals en.t.scope.extra
  failureExpr : ∀ f, en.failure = some f → FailureExprPhysOK f en.t.scope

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
  failureNames : ∀ f, en.failure = some f → FailureNamesOK f en.env.names

/-- Full pure physical invariant of an `nbe::Engine`: the name-blind half `EngineTermsPhysOK`
paired with the name-bounded companion `EngineNamesOK`. -/
structure EnginePhysOK (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  terms : EngineTermsPhysOK en
  names : EngineNamesOK rows en

end Layered.Stateful

/-! Term-field frames of the core evaluator entry points the outer checks call, in the shape the
frame derivation looks up by name. -/

helper_frame_type Kernel.nbe.Engine.infer
theorem Kernel.nbe.Engine.infer.terms_kept : Kernel.nbe.Engine.infer.TermsFrame := by
  unfold Kernel.nbe.Engine.infer.TermsFrame
  intro self checked envId e out h
  obtain ⟨r, en'⟩ := out
  exact ⟨trivial, Layered.Check.engine_infer_terms_frame h⟩

helper_frame_type Kernel.nbe.Engine.eval
theorem Kernel.nbe.Engine.eval.terms_kept : Kernel.nbe.Engine.eval.TermsFrame := by
  unfold Kernel.nbe.Engine.eval.TermsFrame
  intro self envId e out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.eval.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.conv_types
theorem Kernel.nbe.Engine.conv_types.terms_kept : Kernel.nbe.Engine.conv_types.TermsFrame := by
  unfold Kernel.nbe.Engine.conv_types.TermsFrame
  intro self x y out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.conv_types.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.sort_level
theorem Kernel.nbe.Engine.sort_level.terms_kept : Kernel.nbe.Engine.sort_level.TermsFrame := by
  unfold Kernel.nbe.Engine.sort_level.TermsFrame
  intro self v out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.sort_level.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

helper_frame_type Kernel.nbe.Engine.source_sort_level
theorem Kernel.nbe.Engine.source_sort_level.terms_kept :
    Kernel.nbe.Engine.source_sort_level.TermsFrame := by
  unfold Kernel.nbe.Engine.source_sort_level.TermsFrame
  intro self v envId e out h
  obtain ⟨r, en'⟩ := out
  rw [← Proof.Core.source_sort_level.eq_functions] at h
  exact ⟨trivial, by terms_from_core h⟩

derive_terms_frame Kernel.nbe.Engine.take_failure
derive_terms_frame Kernel.nbe.Engine.check_value_binders_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.check_value_binders_loop0
derive_terms_frame Kernel.nbe.Engine.check_value_binders
derive_terms_frame Kernel.nbe.Engine.check_value
derive_terms_frame Kernel.nbe.Engine.check_telescope_inner_loop0_loop0
derive_terms_frame Kernel.nbe.Engine.check_telescope_inner_loop0
derive_terms_frame Kernel.nbe.Engine.check_telescope_inner
derive_terms_frame Kernel.nbe.Engine.check_telescope

namespace Layered.Stateful

/-! ### Step 1: Core evaluator terms-frame projections (`stateful-layer-frame.md` §0.1, §3.2) -/

/-- Core `Engine.eval` never mutates `en.t` (`evaluator_keeps_terms`). -/
theorem engine_eval_terms_frame {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32}
    {r : core.result.Result nbe.V nbe.Fail}
    (h : nbe.Engine.eval en envId e = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.eval.terms_kept _ _ _ _ h).2

theorem engine_conv_types_terms_frame {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.conv_types en x y = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.conv_types.terms_kept _ _ _ _ h).2

theorem engine_sort_level_terms_frame {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail}
    (h : nbe.Engine.sort_level en v = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.sort_level.terms_kept _ _ _ h).2

theorem engine_check_telescope_terms_frame {en en' : nbe.Engine} {ty : U32}
    {r : core.result.Result U32 nbe.Fail}
    (h : nbe.Engine.check_telescope en ty = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.check_telescope.terms_kept _ _ _ h).2

theorem engine_check_value_terms_frame {en en' : nbe.Engine} {val ty : U32}
    {r : core.result.Result Bool nbe.Fail}
    (h : nbe.Engine.check_value en val ty = .ok (r, en')) : en'.t = en.t := by
  exact (Kernel.nbe.Engine.check_value.terms_kept _ _ _ _ h).2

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
    {r : core.result.Result U32 nbe.Fail} (hp : EngineTermsPhysOK en)
    (h : nbe.Engine.quote en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) := by
  sorry

/-- Step 3 (full): `Engine.quote` preserves `EnginePhysOK`, `TermsPrefix`, and `FailurePhysOK` on `Err`.
Proof idea: mutual recursion over `quote` using `export_level_phys_frame`, `StoreStrIn`,
`StoreNamesOK.valNames`, and `terms_{node,constant,app}_phys_frame`. -/
theorem quote_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail} (hp : EnginePhysOK rows en)
    (h : nbe.Engine.quote en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) := by
  sorry

/-- Step 1 (name-blind half): core evaluator calls preserve `EngineTermsPhysOK` (`en'.t = en.t`,
`StoreStrIn`, and `FailureExprPhysOK` on `Err`) with zero `TermNamesIn`/`EnvOK`/`StoreInv` premises. -/
theorem engine_eval_terms_phys_frame {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (h : nbe.Engine.eval en envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t := by
  sorry

theorem engine_infer_terms_phys_frame {en en' : nbe.Engine}
    {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t := by
  sorry

theorem engine_whnf_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.whnf en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ en'.t = en.t := by
  sorry

/-- Step 1 (full): core evaluator calls preserve `EnginePhysOK` (`en'.t = en.t`, `StorePhysOK`, and
`FailurePhysOK` on `Err`) with zero `EnvOK`/`StoreInv` premises. -/
theorem engine_eval_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EnginePhysOK rows en) (he : e.val < termLen en.t.scope)
    (h : nbe.Engine.eval en envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t := by
  sorry

theorem engine_infer_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {ck : Bool} {envId : nbe.EnvId} {e : U32} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EnginePhysOK rows en) (he : e.val < termLen en.t.scope)
    (h : nbe.Engine.infer en ck envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t := by
  sorry

theorem engine_whnf_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result nbe.V nbe.Fail}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.whnf en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ en'.t = en.t := by
  sorry

/-- Step 4a (name-blind): `nbe.diagnostic.diagnostic_expr` (`exact_vars` + `quote` loop +
optional `export_level`/`instantiate_levels` + `subst_many`) preserves `EngineTermsPhysOK`,
`TermsPrefix`, output bound on `Ok`, and `FailureExprPhysOK` on `Err`. -/
theorem diagnostic_expr_terms_phys_frame {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (hp : EngineTermsPhysOK en) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < termLen en'.t.scope) := by
  sorry

/-- Step 4a (full): `nbe.diagnostic.diagnostic_expr` preserves `EnginePhysOK`, `TermsPrefix`,
output bound on `Ok`, and `FailurePhysOK` on `Err`. -/
theorem diagnostic_expr_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {envId : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (hp : EnginePhysOK rows en) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.diagnostic_expr en envId e = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < termLen en'.t.scope) := by
  sorry

/-- Step 4b (name-blind): `nbe.diagnostic.diagnostic_term` dispatches to `quote`,
`diagnostic_expr`, `Terms::app`, and `Terms::node(Proj)`, preserving `EngineTermsPhysOK`,
`TermsPrefix`, output bound on `Ok`, and `FailureExprPhysOK` on `Err`. -/
theorem diagnostic_term_terms_phys_frame {en en' : nbe.Engine}
    {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    (hp : EngineTermsPhysOK en) (hde : DiagExprSourceIn de en.t.scope)
    (h : nbe.diagnostic.diagnostic_term en de = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < termLen en'.t.scope) := by
  sorry

/-- Step 4b (full): `nbe.diagnostic.diagnostic_term` preserves `EnginePhysOK`, `TermsPrefix`,
output bound on `Ok`, and `FailurePhysOK` on `Err`. -/
theorem diagnostic_term_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {de : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    (hp : EnginePhysOK rows en)
    (hde : DiagExprSourceIn de en.t.scope ∧ DiagExprProjIn de en.env.names)
    (h : nbe.diagnostic.diagnostic_term en de = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ out, r = .Ok out → out.val < termLen en'.t.scope) := by
  sorry

/-- Step 4c (name-blind): `nbe.diagnostic.build_diagnostic` preserves `EngineTermsPhysOK` and
`TermsPrefix`, returning an `ErrorNoStorage` error on `Ok` and `FailureExprPhysOK` on `Err`. -/
theorem build_diagnostic_terms_phys_frame {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind}
    {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (hp : EngineTermsPhysOK en)
    (hkind : DiagKindExprPhysOK kind en.t.scope)
    (h : nbe.diagnostic.build_diagnostic en kind = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Ok err → ErrorNoStorage err) := by
  sorry

/-- Step 4c (full): `nbe.diagnostic.build_diagnostic` preserves `EnginePhysOK` and `TermsPrefix`,
returning an `ErrorNoStorage` error on `Ok` and `FailurePhysOK` on `Err`. -/
theorem build_diagnostic_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind}
    {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (hp : EnginePhysOK rows en)
    (hkind : DiagKindExprPhysOK kind en.t.scope ∧ DiagKindNamesOK kind en.env.names)
    (h : nbe.diagnostic.build_diagnostic en kind = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Ok err → ErrorNoStorage err) := by
  sorry

/-- Step 4d (name-blind): `nbe.diagnostic.exception` loops over `build_diagnostic` + binder
quoting, preserving `EngineTermsPhysOK` and `TermsPrefix` and returning an `ErrorNoStorage` error. -/
theorem exception_terms_phys_frame {en en' : nbe.Engine}
    {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (hp : EngineTermsPhysOK en) (hf : FailureExprPhysOK f en.t.scope)
    (h : nbe.diagnostic.exception en f = .ok (err, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧ ErrorNoStorage err := by
  sorry

/-- Step 4d (full): `nbe.diagnostic.exception` preserves `EnginePhysOK` and `TermsPrefix`,
returning an `ErrorNoStorage` error (discharging `error_attach_phys_ok`'s precondition). -/
theorem exception_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {f : nbe.Failure} {err : error_ast.Error error.Diagnostic}
    (hp : EnginePhysOK rows en) (hf : FailurePhysOK f en.t.scope en.env.names)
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
    {en en' : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  sorry

/-- Step 4 (full): `nbe.diagnostic.verdict` preserves `EnginePhysOK`, `TermsPrefix`, and establishes
`ErrorPhysOK` on `Err` from `FailurePhysOK`.
Proof idea: on `.Ok`, returns unchanged; on `.Err f`, runs `build_diagnostic`
(`terms_instantiate_levels_phys_frame`, `terms_subst_many_phys_frame`, `quote_phys_frame`) and
`error_attach_phys_ok`. -/
theorem diagnostic_verdict_phys_frame {T : Type} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {r : core.result.Result T nbe.Fail}
    {r' : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en)
    (h : nbe.diagnostic.verdict en r = .ok (r', en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r' = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-! ### Step 5: Public `Engine`, `Checker`, and `Error::import` physical frames
(name-blind `*_terms_phys_frame` and full `*_phys_frame` halves) -/

/-- Name-blind `Engine.check_decl_type`: preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem engine_check_decl_type_terms_phys_frame {en en' : nbe.Engine}
    {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (hty : ty.val < termLen en.t.scope)
    (h : nbe.Engine.check_decl_type en ty = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  sorry

/-- `Engine.check_decl_type` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_check_decl_type_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {ty : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (hty : ty.val < termLen en.t.scope)
    (h : nbe.Engine.check_decl_type en ty = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- Name-blind `Engine.check_decl_value`: preserves `EngineTermsPhysOK` and `TermsPrefix`. -/
theorem engine_check_decl_value_terms_phys_frame {en en' : nbe.Engine}
    {val ty : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en)
    (hval : val.val < termLen en.t.scope) (hty : ty.val < termLen en.t.scope)
    (h : nbe.Engine.check_decl_value en val ty = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t := by
  sorry

/-- `Engine.check_decl_value` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_check_decl_value_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {val ty : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en)
    (hval : val.val < termLen en.t.scope) (hty : ty.val < termLen en.t.scope)
    (h : nbe.Engine.check_decl_value en val ty = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err en'.env.names) := by
  sorry

/-- Name-blind `Engine.read_back`: preserves `EngineTermsPhysOK`, `TermsPrefix`, and output bound. -/
theorem engine_read_back_terms_phys_frame {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK en) (h : nbe.Engine.read_back en v = .ok (r, en')) :
    EngineTermsPhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) := by
  sorry

/-- `Engine.read_back` preserves `EnginePhysOK`, `TermsPrefix`, and `ErrorPhysOK` on `Err`. -/
theorem engine_read_back_phys_frame {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows en) (h : nbe.Engine.read_back en v = .ok (r, en')) :
    EnginePhysOK rows en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → e.val < termLen en'.t.scope) ∧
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
    (ht : TermsPhysOK t) (hst : StoreStrIn st t.scope)
    (hcall : check.Checker.with_safety t ev ctx st params u = .ok ck) :
    EngineTermsPhysOK ck.en ∧ ck.en.t = t ∧ ck.en.env = ev := by
  sorry

/-- Name-blind `Checker.bind`: uses only `abstract_range`/`abstract_free`/`Terms::node(Lam/Pi)`,
preserving `EngineTermsPhysOK`, `TermsPrefix`, and output bound with zero `TermNamesIn` premise
(covers `Nested.bind` inside `check_zero_rank_inner`). -/
theorem checker_bind_terms_phys_frame {ck ck' : check.Checker}
    {vars : Slice U32} {body res : U32} {lam : Bool}
    (hp : EngineTermsPhysOK ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < termLen ck.en.t.scope)
    (hbody : body.val < termLen ck.en.t.scope)
    (h : check.Checker.bind ck vars body lam = .ok (res, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    res.val < termLen ck'.en.t.scope := by
  sorry

/-- Name-blind `Checker.local`: pushes a local and allocates `Node::Free`, preserving
`EngineTermsPhysOK` and `TermsPrefix`. -/
theorem checker_local_terms_phys_frame {ck ck' : check.Checker}
    {ty res : U32} {val binder : Option U32}
    (hp : EngineTermsPhysOK ck.en)
    (hty : ty.val < termLen ck.en.t.scope)
    (hval : ∀ v, val = some v → v.val < termLen ck.en.t.scope)
    (h : check.Checker.local ck ty val binder = .ok (res, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    res.val < termLen ck'.en.t.scope := by
  sorry

/-- Name-blind `Checker.checked_local`: preserves `EngineTermsPhysOK` and `TermsPrefix` across
every `param_locals` iteration in `Nested::new_template` (zero `TermNamesIn` premise). -/
theorem checker_checked_local_terms_phys_frame {ck ck' : check.Checker}
    {ty : U32} {binder : Option U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (h : check.Checker.checked_local ck ty binder = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope) := by
  sorry

/-- Name-blind `Checker.pi`: preserves `EngineTermsPhysOK`, `TermsPrefix`, and output bounds
across `param_locals` (zero `TermNamesIn` premise). -/
theorem checker_pi_terms_phys_frame {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.pi ck e = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ a b c, r = .Ok (a, b, c) →
      a.val < termLen ck'.en.t.scope ∧
      b.val < termLen ck'.en.t.scope ∧
      c.val < termLen ck'.en.t.scope) := by
  sorry

/-- Name-blind `Checker.{infer, defeq, whnf}`: preserve `EngineTermsPhysOK` and `TermsPrefix`
on both `Ok` and `Err` outcomes with zero `TermNamesIn` premise. -/
theorem checker_infer_terms_phys_frame {ck ck' : check.Checker}
    {e : U32} {check1 : Bool} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.infer ck e check1 = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope) := by
  sorry

theorem checker_defeq_terms_phys_frame {ck ck' : check.Checker}
    {a b : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en)
    (ha : a.val < termLen ck.en.t.scope) (hb : b.val < termLen ck.en.t.scope)
    (h : check.Checker.defeq ck a b = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t := by
  sorry

theorem checker_whnf_terms_phys_frame {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.whnf ck e = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope) := by
  sorry

/-- Full `Checker.{infer, defeq, whnf}` preserve `EnginePhysOK`, `TermsPrefix`, and
`ErrorPhysOK` on both `Ok` and `Err` outcomes (enabling non-poisoning refused queries). -/
theorem checker_infer_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {check1 : Bool} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.infer ck e check1 = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope) ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  sorry

theorem checker_defeq_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {a b : U32} {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (ha : a.val < termLen ck.en.t.scope) (hb : b.val < termLen ck.en.t.scope)
    (h : check.Checker.defeq ck a b = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ err, r = .Err err → ErrorPhysOK err ck'.en.env.names) := by
  sorry

theorem checker_whnf_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (h : check.Checker.whnf ck e = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧
    (∀ res, r = .Ok res → res.val < termLen ck'.en.t.scope) ∧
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
    TermArenasEq t'.scope t.scope ∧
    arenaVals t'.u.levels = arenaVals t.u.levels := by
  sorry

/-! ### Step 7: `StorePhysOK` / `StoreStrIn` lifecycle and `Engine::new` establishment -/

section StoreLifecycle
open Leap.Refinement.Fixpoint Layered.Nbe Layered.Nbe.Physical

/-- `StorePhysOK` reads only the value slots and the level arena. -/
private theorem storePhysOK_congr {st st' : nbe.Store} {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hv : st'.vals = st.vals) (hu : st'.u = st.u) (h : StorePhysOK st sc names) :
    StorePhysOK st' sc names := by
  obtain ⟨h1, ⟨h2, h3⟩⟩ := h
  refine ⟨fun i slot e hi hs => h1 i slot e (by rw [← hv]; exact hi) hs,
    ⟨fun i u hu' => h2 i u (by rw [← hu]; exact hu'), fun i slot hi => h3 i slot (by rw [← hv]; exact hi)⟩⟩

/-- A store holding only the unused slot and `.Zero` levels satisfies `StorePhysOK`. -/
private theorem storePhysOK_fresh {st : nbe.Store} {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hv : st.vals.val = [{ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE }])
    (hl : ∀ i nd, arenaCell st.u.levels i = some nd → nd = .Zero) : StorePhysOK st sc names := by
  have hslot : ∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → slot.val = .Unused := by
    intro i slot h
    rw [hv] at h
    rcases i with _ | i
    · cases h; rfl
    · simp at h
  refine ⟨fun i slot e h hs => ?_, ⟨fun i u hu => ?_, fun i slot h => ?_⟩⟩
  · rw [hslot i slot h] at hs; cases hs
  · rw [hl i u hu]; trivial
  · simp only [hslot i slot h]

private theorem vec_push_val_ef {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- `Store::clear` leaves only the unused value slot and the default level arena. -/
private theorem store_clear_fresh {s s' : nbe.Store} (h : nbe.Store.clear s = .ok s') :
    s'.vals.val = [{ val := nbe.Val.Unused, whnf_or_domain := nbe.NONE, red := nbe.NONE }] ∧
    ∀ i nd, arenaCell s'.u.levels i = some nd → nd = .Zero := by
  unfold nbe.Store.clear at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨vals, hvals, h⟩ := bind_eq_ok h
  iterate 55 obtain ⟨_, _, h⟩ := bind_eq_ok h
  rcases s.last_scope with ⟨_, _, _, _⟩
  dsimp only at h
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hv0 : vals.val = [] := by
    unfold alloc.vec.Vec.clear at hvals
    cases Result.ok_injective hvals
    rfl
  refine ⟨?_, (universes_default_spec hu).2⟩
  rw [vec_push_val_ef hv, hv0]
  rfl

/-- `Store::default` satisfies `StorePhysOK` (hence `StoreStrIn` and `StoreNamesOK`) for any
term store and `names` arena. -/
theorem storePhysOK_default {st : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.Insts.CoreDefaultDefault.default = .ok st) :
    StorePhysOK st sc names := by
  exact storePhysOK_fresh (store_default_spec hcall).1.vals (store_default_levels_spec hcall).2

private theorem arenaLen_le_of_prefix_ef {α : Type} {a b : verified_arena.Arena α}
    (hwa : InMemoryArenaWF a) (hwb : InMemoryArenaWF b)
    (hp : a.base.values.val ++ a.tail.val <+: b.base.values.val ++ b.tail.val) :
    arenaLen a ≤ arenaLen b := by
  have := hp.length_le
  simp only [List.length_append] at this
  simp only [arenaLen, hwa.baseLen, hwb.baseLen]
  omega

/-- `StoreStrIn` is preserved when the term store grows (name-blind monotonicity). -/
theorem storeStrIn_mono {st : nbe.Store} {t₀ t : term.Terms}
    (hw₀ : TermStoreWF t₀.scope) (hw : TermStoreWF t.scope)
    (hs : StoreStrIn st t₀.scope) (ht : TermsPrefix t₀ t) :
    StoreStrIn st t.scope := by
  have hle : termLen t₀.scope ≤ termLen t.scope := arenaLen_le_of_prefix_ef hw₀.packed hw.packed ht.packed
  intro i slot e hi hv
  have := hs i slot e hi hv
  omega

/-- `StorePhysOK` is preserved when the term store and `names` grow. -/
theorem storePhysOK_mono {st : nbe.Store} {t₀ t : term.Terms} {e₀ e : env.Environment}
    (hw₀ : TermStoreWF t₀.scope) (hw : TermStoreWF t.scope)
    (hnw₀ : InMemoryArenaWF e₀.names) (hnw : InMemoryArenaWF e.names)
    (hs : StorePhysOK st t₀.scope e₀.names)
    (ht : TermsPrefix t₀ t) (hn : NamesPrefix e₀ e) :
    StorePhysOK st t.scope e.names := by
  have hle := arenaLen_le_of_prefix_ef hnw₀ hnw hn.1
  refine ⟨storeStrIn_mono hw₀ hw hs.strIn ht, ⟨fun i u hu => ?_, fun i slot hi => ?_⟩⟩
  · have h := hs.names.lvlNames i u hu
    cases u <;> simp only [UnivNamesIn] at h ⊢ <;> omega
  · have h := hs.names.valNames i slot hi
    generalize slot.val = v at h ⊢
    cases v
    all_goals first
      | trivial
      | (rename_i hd _
         cases hd <;> (try dsimp only at h ⊢) <;> first | trivial | omega)

/-- `Store::clear` resets all value and level arenas to empty/sentinel slots, establishing `StorePhysOK`. -/
theorem storePhysOK_clear {st st' : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.clear st = .ok st') :
    StorePhysOK st' sc names := by
  obtain ⟨hv, hl⟩ := store_clear_fresh hcall
  exact storePhysOK_fresh hv hl

/-- `Store::release_values` keeps only `native`/`signatures`/`generation`/`verdict_known`, establishing `StorePhysOK`. -/
theorem storePhysOK_release_values {st st' : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.release_values st = .ok st') :
    StorePhysOK st' sc names := by
  unfold nbe.Store.release_values at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  exact storePhysOK_congr (st := s1) rfl rfl (storePhysOK_default hs1)

/-- `Store::reset_keeping_verdicts` resets value/level arenas while preserving verdicts, establishing `StorePhysOK`. -/
theorem storePhysOK_reset_keeping_verdicts {st st' : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.reset_keeping_verdicts st = .ok st') :
    StorePhysOK st' sc names := by
  unfold nbe.Store.reset_keeping_verdicts at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  exact storePhysOK_congr (st := s1) rfl rfl (storePhysOK_default hs1)

/-- `Store::with_verdicts` builds a fresh store with empty value/level arenas, establishing `StorePhysOK`. -/
theorem storePhysOK_with_verdicts {known : nbe.Known}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {st : nbe.Store}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hcall : nbe.Store.with_verdicts known vs = .ok st) :
    StorePhysOK st sc names := by
  unfold nbe.Store.with_verdicts at hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  exact storePhysOK_congr (st := s1) rfl rfl (storePhysOK_default hs1)

/-- `Store::for_context` preserves `StorePhysOK` on both the generation-hit (reused values) and
generation-miss (fresh store keeping verdicts) branches. -/
theorem storePhysOK_for_context {st st' : nbe.Store} {ctx : synthetic.Context}
    {sc : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hs : StorePhysOK st sc names)
    (hcall : nbe.Store.for_context st ctx = .ok st') :
    StorePhysOK st' sc names := by
  obtain ⟨k, base, vs, -, hsame, hreset, -, -, rfl⟩ := store_for_context_spec hcall
  have hbase : StorePhysOK base sc names := by
    rcases hg : st.generation with _ | g
    · rw [hsame (.inl hg)]; exact hs
    · by_cases hgc : g = ctx.generation
      · rw [hsame (.inr (by rw [hg, hgc]))]; exact hs
      · obtain ⟨fresh, hf, rfl⟩ := hreset g hg hgc
        exact storePhysOK_congr (st := fresh) rfl rfl (storePhysOK_default hf)
  exact storePhysOK_congr (st := base) rfl rfl hbase

end StoreLifecycle

/-- Name-blind `Engine::new`: establishes `EngineTermsPhysOK` from `TermsPhysOK` and `StoreStrIn`
alone (zero `TermNamesIn` premise). -/
theorem engine_new_terms_phys_ok {t : term.Terms}
    {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {u p : Bool} {en : nbe.Engine}
    (ht : TermsPhysOK t) (hst : StoreStrIn st t.scope)
    (hfz : ∀ fz, frozen = some fz → ∃ t₀, TermsPrefix t₀ t ∧ term.Terms.frozen t₀ = .ok fz)
    (hcall : nbe.Engine.new t frozen ev ctx st params u p = .ok en) :
    EngineTermsPhysOK en := by
  sorry

/-- `Engine::new` establishes `EnginePhysOK` on both main-thread inputs (`base_len = 0`) and
worker forks (`base_len > 0`) whenever the input terms, environment, context, store, and
parameter names satisfy the physical bounds. -/
theorem engine_new_phys_ok {rows : U32 → Option env.Decl}
    {t : term.Terms} {frozen : Option term.Frozen}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {u p : Bool} {en : nbe.Engine}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
    (hst : StorePhysOK st t.scope ev.names)
    (hparams : ∀ x ∈ params.val, x.val < arenaLen ev.names)
    (hfz : ∀ fz, frozen = some fz → ∃ t₀, TermsPrefix t₀ t ∧ term.Terms.frozen t₀ = .ok fz)
    (hcall : nbe.Engine.new t frozen ev ctx st params u p = .ok en) :
    EnginePhysOK rows en := by
  sorry

end Layered.Stateful
