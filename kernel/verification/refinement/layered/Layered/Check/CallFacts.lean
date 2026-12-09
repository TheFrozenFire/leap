import Layered.Check.InputBuilders
import Layered.Check.HolderTransport
import Layered.Check.NativeFrame
import Layered.Check.FlushFrames
import Layered.Check.PackageContext
import Layered.Check.DeclareFrames
import Layered.Check.NdjsonDeps

/-!
# Facts of Single Kernel Calls

What one call of the kernel keeps, stated from the input before the call to the input after it, with only the
facts the call's proof reads. The M1 entry steps and the session theorem compose these per call.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `parse.Input.level` is the terms' `level` and changes only the terms. -/
theorem level_call {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
  unfold parse.Input.level at h
  cases lv with
  | Zero =>
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Param nm =>
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Succ _ | Max _ _ | IMax _ _ =>
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩

/-- `parse.Input.node` is the terms' `node` and changes only the terms. -/
theorem node_call {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
  unfold parse.Input.node at h
  cases nd with
  | Const _ _ | Proj _ _ _ =>
    simp only [bind_ok] at h
    iterate 3 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩

theorem level_frame {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) : inp' = { inp with t := inp'.t } :=
  (level_call h).2

theorem node_frame {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) : inp' = { inp with t := inp'.t } :=
  (node_call h).2

theorem level_env {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) : inp'.env = inp.env := by
  rw [level_frame h]

theorem node_env {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) : inp'.env = inp.env := by
  rw [node_frame h]

theorem level_baseFrame {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ TermArenasExtend inp.t.scope inp'.t.scope ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  obtain ⟨hl, hinp⟩ := level_call h
  obtain ⟨ht', -, -, -, hxL, -⟩ := terms_level_ok hok hlw hinst hl
  have hsc : inp'.t.scope = inp.t.scope := by rw [ht']
  have he : inp'.env = inp.env := by rw [hinp]
  refine ⟨by rw [hinp], by rw [hsc]; exact TermArenasExtend.refl _, hxL, ?_, ?_, ?_⟩ <;> rw [he]
  · exact IndexExtends.refl _
  · exact IndexExtends.refl _
  · exact fun _ d hd => ⟨d, hd, RowKept.refl d⟩

theorem node_baseFrame {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ TermArenasExtend inp.t.scope inp'.t.scope ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  sorry

/-- The base verdicts' holder is kept by a call that keeps the base verdicts, extends the term and name
arenas and keeps the rows. -/
theorem HolderOK.of_baseFrame {inp inp' : parse.Input}
    (h : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (hb : inp'.base_verdicts = inp.base_verdicts)
    (hxN : TermArenasExtend inp.t.scope inp'.t.scope) (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxK : IndexExtends inp.env.name_keys inp'.env.name_keys) (hxNm : IndexExtends inp.env.names inp'.env.names)
    (hRows : RowsKept inp.env inp'.env) : HolderOK inp'.t inp'.env inp'.base_verdicts.1 inp'.base_verdicts.2 := by
  rw [hb]
  exact HolderOK.grow h hxN hxL hxK hxNm hRows

/-! ### Interning a name -/

/-- Interning a string component keeps the rows and the name map's backing and extends the name arenas. -/
theorem str_name_callFrame {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
      ArenaExtends ev.names ev'.names ∧ RowsKept ev ev' := by
  sorry

/-- Interning a numeric component keeps the rows and the name map's backing and extends the name arenas. -/
theorem num_name_callFrame {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK ev) (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
      ArenaExtends ev.names ev'.names ∧ RowsKept ev ev' := by
  sorry

/-- An input whose environment changes only by extending the name arenas and keeping the rows keeps the base
verdicts' frame. -/
theorem env_input_baseFrame {inp : parse.Input} {ev' : env.Environment}
    (hxk : ArenaExtends inp.env.name_keys ev'.name_keys) (hxn : ArenaExtends inp.env.names ev'.names)
    (hrows : RowsKept inp.env ev') :
    ({ inp with env := ev' } : parse.Input).base_verdicts = inp.base_verdicts ∧
      TermArenasExtend inp.t.scope inp.t.scope ∧ ArenaExtends inp.t.u.levels inp.t.u.levels ∧
      IndexExtends inp.env.name_keys ev'.name_keys ∧ IndexExtends inp.env.names ev'.names ∧
      RowsKept inp.env ev' :=
  ⟨rfl, TermArenasExtend.refl _, ArenaExtends.refl _, IndexExtends.of_extends hxk, IndexExtends.of_extends hxn, hrows⟩

theorem str_name_env {inp inp' : parse.Input} {pre n : U32} {part : Str}
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    env.Environment.str_name inp.env pre part = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.str_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

theorem num_name_env {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    env.Environment.num_name inp.env pre part = Result.ok (n, inp'.env) ∧ inp' = { inp with env := inp'.env } := by
  unfold parse.Input.num_name at h
  obtain ⟨⟨i, e⟩, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨he, rfl⟩

theorem str_name_nameMapFlat {inp inp' : parse.Input} {pre n : U32} {part : Str} (hnt : NameTablesOK inp.env)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp'.env.name_map.flat = inp.env.name_map.flat :=
  (str_name_callFrame hnt (str_name_env h).1).1

theorem num_name_nameMapFlat {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK inp.env) (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp'.env.name_map.flat = inp.env.name_map.flat :=
  (num_name_callFrame hnt (num_name_env h).1).1

theorem str_name_baseFrame {inp inp' : parse.Input} {pre n : U32} {part : Str} (hnt : NameTablesOK inp.env)
    (h : parse.Input.str_name inp pre part = Result.ok (n, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ TermArenasExtend inp.t.scope inp'.t.scope ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  obtain ⟨hs, hinp⟩ := str_name_env h
  obtain ⟨-, hxk, hxn, hrows⟩ := str_name_callFrame hnt hs
  rw [hinp]
  exact env_input_baseFrame hxk hxn hrows

theorem num_name_baseFrame {inp inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK inp.env) (h : parse.Input.num_name inp pre part = Result.ok (n, inp')) :
    inp'.base_verdicts = inp.base_verdicts ∧ TermArenasExtend inp.t.scope inp'.t.scope ∧
      ArenaExtends inp.t.u.levels inp'.t.u.levels ∧ IndexExtends inp.env.name_keys inp'.env.name_keys ∧
      IndexExtends inp.env.names inp'.env.names ∧ RowsKept inp.env inp'.env := by
  obtain ⟨hs, hinp⟩ := num_name_env h
  obtain ⟨-, hxk, hxn, hrows⟩ := num_name_callFrame hnt hs
  rw [hinp]
  exact env_input_baseFrame hxk hxn hrows

/-! ### Flushing the queue -/

theorem flush_nameMapFlat {inp inp' : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp'.env.name_map.flat = inp.env.name_map.flat := by
  rw [(flush_ok h).2.2.2.2.1]

/-! ### The fresh input -/

/-- The queued jobs' readiness, as `flush_workers` reads it at the flushed input: every queued job's context resolves
the known names, and its type and value are closed terms of the store. -/
def JobsReady (inp : parse.Input) : Prop :=
  ∀ j ∈ inp.jobs.val, KnownResolutions inp.env j.context j.context.known ∧ TermClosed inp.t j.decl.ty ∧
    ∀ v ∈ j.value.toList, TermClosed inp.t v

/-- What the declaration entries read of an input beside `M1InputCoupled`: the cached context, closed
declarations, the unpacked name map, an empty base verdict map, the dependency marks closed over declared
constants, the literal support of the marked roots and the cached string flag spelled, and the queued jobs ready.

The base verdicts are written only by `Input::new`, with an empty map, and by `thaw`; the M1 and NDJSON streams
start at `Input.new` and never thaw, so the map stays empty. An input that came from `thaw` does not satisfy this
predicate.

The dependency marks hold of unfailed inputs only: a refused walk leaves marks whose descendants it never
checked, and the refused declaration fails the input until a rollback restores the marks. `M1InputCoupled`
requires `transaction_failed = false`. A spelled name stays spelled because the environment only grows and the
idle view of `M1InputCoupled` masks nothing.

A job is queued by a safe `install` (`parse.rs:1209`) with the context it has just captured, which is dead; a
rollback clears the queue (`transaction.rs:568`) and a flush drains it (`parse.rs:1996`). A dead context's
resolutions do not read the environment, and a closed term stays closed as the store grows. -/
def M1InputFacts (inp : parse.Input) : Prop :=
  CachedContextOK inp ∧ DeclsClosed inp.t inp.env ∧ inp.env.name_map.flat = none ∧
    inp.base_verdicts.2.contents.entries = [] ∧ DepClosed inp ∧ Layered.Session.LiteralAdmission inp ∧ JobsReady inp

theorem M1InputFacts.declsClosed {inp : parse.Input} (h : M1InputFacts inp) : DeclsClosed inp.t inp.env :=
  h.2.1

theorem M1InputFacts.jobs {inp : parse.Input} (h : M1InputFacts inp) :
    ∀ j ∈ inp.jobs.val, KnownResolutions inp.env j.context j.context.known ∧ TermClosed inp.t j.decl.ty ∧
      ∀ v ∈ j.value.toList, TermClosed inp.t v :=
  h.2.2.2.2.2.2

/-- An empty base verdict map has a holder at every term arena and environment. -/
theorem M1InputFacts.baseHolder {inp : parse.Input} (h : M1InputFacts inp) :
    HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2 := by
  intro _ _ m hm
  rw [h.2.2.2.1] at hm
  cases hm

private theorem map_default_flat {K V : Type} {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) : m.flat = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- `Environment::new` builds its name map unpacked. -/
theorem env_new_nameMapFlat {ev : env.Environment} (he : env.Environment.new = Result.ok ev) :
    ev.name_map.flat = none := by
  sorry

private theorem input_new_parts {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (hnew : parse.Input.new threads = Result.ok inp) :
    ∃ (ev : env.Environment) (c : synthetic.Context) (gen : U64) (names : Array (Option U32) 25#usize),
      env.Environment.new = Result.ok ev ∧ synthetic.Context.new gen names = Result.ok c ∧
      inp.env = ev ∧ inp.context = c ∧
      inp.base_verdicts.2.contents.entries = [] ∧ inp.recording_deps = false ∧ inp.string_package = false ∧
      (∀ u, memoFlag inp.dependencies u = false) ∧ inp.jobs.val = [] := by
  sorry

/-- `parse.Input.new` starts with the facts the declaration entries read. -/
theorem input_new_facts {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (hnew : parse.Input.new threads = Result.ok inp) : M1InputFacts inp := by
  sorry

/-! ### The base verdicts

Only `Input::new` and `thaw` write `base_verdicts`, so every call below returns them unchanged. -/

theorem finish_package_base {inp : parse.Input} {r} {p : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input}
    (h : parse.Input.finish_package inp r = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  unfold parse.Input.finish_package at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

theorem release_batch_base {inp out : parse.Input} {b : parse.Batch}
    (h : parse.Input.release_batch inp b = Result.ok out) : out.base_verdicts = inp.base_verdicts := by
  sorry

theorem pooled_store_base {inp : parse.Input} {p : nbe.Store × parse.Input}
    (h : parse.Input.pooled_store inp = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  unfold parse.Input.pooled_store at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)

private theorem join_abandoned_loop_base :
    ∀ iter (inp out : parse.Input), parse.Input.join_abandoned_loop iter inp = Result.ok out →
      out.base_verdicts = inp.base_verdicts := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter inp out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (have := ih _ _ _ h; clear_steps; simp_all only [])

theorem join_abandoned_base {inp out : parse.Input} {ds : alloc.vec.Vec parse.Dispatched}
    (h : parse.Input.join_abandoned inp ds = Result.ok out) : out.base_verdicts = inp.base_verdicts := by
  unfold parse.Input.join_abandoned at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact join_abandoned_loop_base iter inp out h

private theorem dispatch_loop_base {W T1 : Type} {i1 i2} :
    ∀ iter (inp : parse.Input) (work : T1) dispatched p,
      @parse.Input.dispatch_loop W T1 i1 i2 iter inp work dispatched = Result.ok p →
      p.2.base_verdicts = inp.base_verdicts := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter inp work dispatched p h
  unwind h using [pooled_store_base, join_abandoned_base]
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (have := ih _ _ _ _ _ h; clear_steps; simp_all only [])
    | (cases Result.ok_injective h; clear_steps; simp_all only [])

theorem dispatch_base {W T1 : Type} {i1 i2} {inp : parse.Input} {workers : Usize} {work : T1} {p}
    (h : @parse.Input.dispatch W T1 i1 i2 inp workers work = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  unfold parse.Input.dispatch at h
  exact dispatch_loop_base _ _ _ _ _ h

theorem dispatch_batch_base {inp : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool} {p}
    (h : parse.Input.dispatch_batch inp budgets useNsLex = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  sorry

theorem recheck_base {inp : parse.Input} {batch : parse.Batch} {seen : Slice Bool} {before : Usize} {p}
    (h : parse.Input.recheck inp batch seen before = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  sorry

theorem settle_batch_base {inp : parse.Input} {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch} {p}
    (h : parse.Input.settle_batch inp dispatched batch = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  sorry

theorem check_queued_base {inp : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool} {p}
    (h : parse.Input.check_queued_with_order inp budgets useNsLex = Result.ok p) :
    p.2.base_verdicts = inp.base_verdicts := by
  sorry

/-- A property kept by checking the queued jobs and by setting the failure flag is kept by `flush`. -/
theorem input_flush_preserves (P : parse.Input → Prop)
    (checkQueued : ∀ {a b budgets useNsLex verdict}, P a →
      parse.Input.check_queued_with_order a budgets useNsLex = Result.ok (verdict, b) → P b)
    (poison : ∀ {a}, P a → ∀ value, P { a with transaction_failed := value })
    {a out : parse.Input} {verdict : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hc : P a) (h : parse.Input.flush a = Result.ok (verdict, out)) : P out := by
  sorry

theorem flush_base {inp : parse.Input} {p}
    (h : parse.Input.flush inp = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  sorry

theorem InputOuterEq.base {a b : parse.Input} (h : InputOuterEq a b) : a.base_verdicts = b.base_verdicts := by
  sorry

theorem InputInstallCoreEq.base {a b : parse.Input} (h : InputInstallCoreEq a b) :
    a.base_verdicts = b.base_verdicts := by
  sorry

theorem check_dependencies_base {inp : parse.Input} {e : U32} {p}
    (h : parse.Input.check_dependencies inp e = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  obtain ⟨_, _⟩ := p
  exact (check_dependencies_install_core h).base

theorem check_uninterpreted_expr_base {inp : parse.Input} {root : U32} {params : Slice U32}
    {scope : Slice (U32 × Usize)} {rejects : Bool} {p}
    (h : parse.Input.check_uninterpreted_expr inp root params scope rejects = Result.ok p) :
    p.2.base_verdicts = inp.base_verdicts := by
  obtain ⟨_, _⟩ := p
  exact (check_uninterpreted_expr_install_core h).base

theorem check_universe_scope_base {inp : parse.Input} {root : U32} {params : Slice U32} {nm : U32} {p}
    (h : parse.Input.check_universe_scope inp root params nm = Result.ok p) :
    p.2.base_verdicts = inp.base_verdicts := by
  obtain ⟨_, _⟩ := p
  exact (check_universe_scope_install_core h).base

theorem refresh_context_base {inp out : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context inp force = Result.ok out) : out.base_verdicts = inp.base_verdicts := by
  sorry

theorem install_base {inp : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool} {r inp'}
    (h : parse.Input.install inp d value thm fp = Result.ok (r, inp')) : inp'.base_verdicts = inp.base_verdicts := by
  sorry

theorem display_name_base {inp : parse.Input} {n : U32} {p : U32 × parse.Input}
    (h : parse.views.Input.display_name inp n = Result.ok p) : p.2.base_verdicts = inp.base_verdicts := by
  obtain ⟨_, _⟩ := p
  exact (display_name_outer_tables h).1.1.base

private theorem register_installed_loop0_base (types : Slice U32) :
    ∀ (inp : parse.Input) installed i p,
      parse.views.Input.register_installed_loop0 types inp installed i = Result.ok p →
      p.1.base_verdicts = inp.base_verdicts := by
  partial_induct parse.views.Input.register_installed_loop0
  intro loop ih inp installed i p h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (have := ih _ _ _ _ h; clear_steps; simp_all only [])

private theorem register_installed_loop1_base (i1 : Usize) (first first1 : U32) (nested : Usize) :
    ∀ (inp : parse.Input) installed k p,
      parse.views.Input.register_installed_loop1 inp installed i1 first first1 nested k = Result.ok p →
      p.1.base_verdicts = inp.base_verdicts := by
  partial_induct parse.views.Input.register_installed_loop1
  intro loop ih inp installed k p h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (have := ih _ _ _ _ h; clear_steps; simp_all only [])

private theorem register_installed_loop2_base (installed : alloc.vec.Vec U32) :
    ∀ (inp : parse.Input) changed i out,
      parse.views.Input.register_installed_loop2 inp installed changed i = Result.ok out →
      out.1.base_verdicts = inp.base_verdicts := by
  sorry

private theorem register_installed_loop0_base' {types inp installed i p}
    (h : parse.views.Input.register_installed_loop0 types inp installed i = Result.ok p) :
    p.1.base_verdicts = inp.base_verdicts := by
  apply register_installed_loop0_base; exact h

private theorem register_installed_loop1_base' {inp installed i1 first first1 nested k p}
    (h : parse.views.Input.register_installed_loop1 inp installed i1 first first1 nested k = Result.ok p) :
    p.1.base_verdicts = inp.base_verdicts := by
  apply register_installed_loop1_base; exact h

private theorem register_installed_loop2_base' {inp installed changed i out}
    (h : parse.views.Input.register_installed_loop2 inp installed changed i = Result.ok out) :
    out.1.base_verdicts = inp.base_verdicts := by
  sorry

theorem register_installed_base {inp out : parse.Input} {names types : Slice U32}
    (h : parse.views.Input.register_installed inp names types = Result.ok out) :
    out.base_verdicts = inp.base_verdicts := by
  sorry

theorem declare_base {inp inp' : parse.Input} {d : declaration.Declaration}
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), inp')) : inp'.base_verdicts = inp.base_verdicts := by
  obtain ⟨checked, -, inner, registration⟩ := declare_success_calls h
  have hc : checked.base_verdicts = inp.base_verdicts := by
    rcases declare_inner_arms inner with ⟨-, rfl⟩ | ⟨-, arm⟩
    · rfl
    · cases d with
      | Axiom sig uns =>
        obtain ⟨_, -, hi⟩ := arm
        exact install_base hi
      | Definition sig val hints safety =>
        obtain ⟨-, _, -, hi⟩ := arm
        exact install_base hi
      | Theorem sig val =>
        obtain ⟨-, _, -, hi⟩ := arm
        exact install_base hi
      | Opaque sig val uns =>
        obtain ⟨-, _, -, hi⟩ := arm
        exact install_base hi
      | Inductive block =>
        obtain ⟨inp1, ha, hf⟩ := arm
        exact (finish_package_base hf).trans (inductive_add_typed_outer_eq ha).base
      | Quotient sig kind =>
        obtain ⟨_, _, _, inp1, -, -, -, hq, hf⟩ := arm
        exact (finish_package_base hf).trans (quotient_declare_outer_tables hq).1.1.base
      | MutualDefinitions defs safety =>
        exact (mutual_definition_block_outer_eq arm).1.base
  rcases registration with rfl | ⟨_, _, -, -, hreg⟩
  · exact hc
  · exact (register_installed_base hreg).trans hc

/-! ### The name map

Calls that intern no name keep the environment's name map as it is. -/

theorem put_nameMap {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = Result.ok ev') : ev'.name_map = ev.name_map := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back hdm m1).2.2.2.2.1
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back hdm m1).2.2.2.2.1

theorem insert_arc_nameMap {ev : env.Environment} {d : alloc.sync.Arc env.Decl} {p}
    (h : env.Environment.insert_arc ev d = Result.ok p) : p.2.name_map = ev.name_map := by
  sorry

theorem insert_nameMap {ev : env.Environment} {d : env.Decl} {p}
    (h : env.Environment.insert ev d = Result.ok p) : p.2.name_map = ev.name_map := by
  unfold env.Environment.insert at h
  simp only [lift, bind_ok] at h
  exact insert_arc_nameMap h

theorem snapshot_for_checking_nameMap {ev : env.Environment} {p}
    (h : env.Environment.snapshot_for_checking ev = Result.ok p) : p.2.name_map = ev.name_map := by
  unfold env.Environment.snapshot_for_checking at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

theorem retire_snapshot_nameMap {ev ev' : env.Environment} {lease : env.SnapshotLease}
    (h : env.Environment.retire_snapshot ev lease = Result.ok ev') : ev'.name_map = ev.name_map := by
  unfold env.Environment.retire_snapshot at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

theorem release_batch_nameMap {inp out : parse.Input} {b : parse.Batch}
    (h : parse.Input.release_batch inp b = Result.ok out) : out.env.name_map = inp.env.name_map := by
  sorry

theorem pooled_store_nameMap {inp : parse.Input} {p : nbe.Store × parse.Input}
    (h : parse.Input.pooled_store inp = Result.ok p) : p.2.env.name_map = inp.env.name_map := by
  unfold parse.Input.pooled_store at h
  unwind h
  all_goals (cases Result.ok_injective h; rfl)

private theorem join_abandoned_loop_nameMap :
    ∀ iter (inp out : parse.Input), parse.Input.join_abandoned_loop iter inp = Result.ok out →
      out.env.name_map = inp.env.name_map := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter inp out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (have := ih _ _ _ h; clear_steps; simp_all only [])

theorem join_abandoned_nameMap {inp out : parse.Input} {ds : alloc.vec.Vec parse.Dispatched}
    (h : parse.Input.join_abandoned inp ds = Result.ok out) : out.env.name_map = inp.env.name_map := by
  unfold parse.Input.join_abandoned at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact join_abandoned_loop_nameMap iter inp out h

private theorem dispatch_loop_nameMap {W T1 : Type} {i1 i2} :
    ∀ iter (inp : parse.Input) (work : T1) dispatched p,
      @parse.Input.dispatch_loop W T1 i1 i2 iter inp work dispatched = Result.ok p →
      p.2.env.name_map = inp.env.name_map := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter inp work dispatched p h
  unwind h using [pooled_store_nameMap, join_abandoned_nameMap]
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (have := ih _ _ _ _ _ h; clear_steps; simp_all only [])
    | (cases Result.ok_injective h; clear_steps; simp_all only [])

theorem dispatch_nameMap {W T1 : Type} {i1 i2} {inp : parse.Input} {workers : Usize} {work : T1} {p}
    (h : @parse.Input.dispatch W T1 i1 i2 inp workers work = Result.ok p) : p.2.env.name_map = inp.env.name_map := by
  unfold parse.Input.dispatch at h
  exact dispatch_loop_nameMap _ _ _ _ _ h

theorem dispatch_batch_nameMap {inp : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool} {p}
    (h : parse.Input.dispatch_batch inp budgets useNsLex = Result.ok p) : p.2.env.name_map = inp.env.name_map := by
  sorry

theorem recheck_nameMap {inp : parse.Input} {batch : parse.Batch} {seen : Slice Bool} {before : Usize} {p}
    (h : parse.Input.recheck inp batch seen before = Result.ok p) : p.2.env.name_map = inp.env.name_map := by
  sorry

theorem settle_batch_nameMap {inp : parse.Input} {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {p} (h : parse.Input.settle_batch inp dispatched batch = Result.ok p) : p.2.env.name_map = inp.env.name_map := by
  sorry

theorem check_queued_nameMap {inp : parse.Input} {budgets : Usize × Usize} {useNsLex : Bool} {p}
    (h : parse.Input.check_queued_with_order inp budgets useNsLex = Result.ok p) :
    p.2.env.name_map = inp.env.name_map := by
  sorry

theorem flush_nameMap {inp : parse.Input} {p}
    (h : parse.Input.flush inp = Result.ok p) : p.2.env.name_map = inp.env.name_map := by
  sorry

theorem refresh_context_nameMap {inp out : parse.Input} {force : Bool}
    (h : parse.views.Input.refresh_context inp force = Result.ok out) : out.env.name_map = inp.env.name_map := by
  sorry

theorem install_nameMap {inp : parse.Input} {d : env.Decl} {value : Option U32} {thm fp : Bool} {r inp'}
    (h : parse.Input.install inp d value thm fp = Result.ok (r, inp')) : inp'.env.name_map = inp.env.name_map := by
  sorry

end Layered.Check
