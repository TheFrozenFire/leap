import Layered.Sim.RepModel
import Layered.Terms.Store
import Layered.Check.InstantiationInvariant
import Layered.Check.NameTables

/-!
# Physical Part 1 invariants, handle denotation helpers, and term-store frame lemmas (Milestone 2, `stateful-layer-frame.md` §§1–2)

Imports `Layered.Sim.RepModel` for the single canonical `Denotes*` and `ArenasExtend` definitions.
Defines `TermsPhysOK`, `UnivNamesIn`, `NodeNamesIn`, `TermNamesIn`, `DeclNamesIn`, `EnvNamesIn`,
`DeclHandlesIn`, `EnvHandlesIn`, `Unleased`, `RepPhysFailed`, and `RepPhys`, together with:
- `InMemoryArenaWF` extractions and `ArenaExtends` bridge from `TermsPrefix`/`NamesPrefix`;
- denotation totality and rollback/rewind restriction lemmas (`Denotes*.total_of_wf`, `Denotes*.restrict`);
- name/handle-bound monotonicity across arena growth;
- the physical frame lemmas for every term-store mutator (`stateful-layer-frame.md` §2).

Re-pin note (`kernel/src` at `c34cd01426`): when the frozen extraction lands, `Storage` switches from
`nodes`/`meta` to packed arenas (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`,
`free_bounds`, `free_tail`, `free_tail_base`), `Environment` gains `compact_name_intern` (asserted
`none` in `RepPhysFailed`) and `saved_decls_undo` (asserted `0` in `Unleased`), and `Terms.rewind`
takes `TermsCheckpoint` (6 storage arena lengths + `levels`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Sim

namespace Layered.Stateful

/-! ### Physical Part 1 invariants (`stateful-layer-frame.md` §1.2) -/

/-- Full physical invariant of `term::Terms`, all caches included (`stateful-layer-fields.md` §3). -/
structure TermsPhysOK (t : term.Terms) : Prop where
  store : StoreOK t.u.levels t.scope
  levels : LevelArenaWF t.u.levels
  inst : InstOK t

/-- Every `Name` handle occurring in a universe level node is below `nLen`. -/
def UnivNamesIn (nLen : Nat) : level_ast.Univ → Prop
  | .Param p => p.val < nLen
  | _ => True

/-- Every `Name` handle occurring in an expression node is below `nLen`. -/
def NodeNamesIn (nLen : Nat) : expr_ast.Node → Prop
  | .Const n _ => n.val < nLen
  | .Proj n _ _ => n.val < nLen
  | _ => True

/-- Every `Name` handle stored anywhere inside `t.u.levels` or the nodes of `t.scope` is interned in `names`. -/
structure TermNamesIn (t : term.Terms) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  levels : ∀ i u, arenaCell t.u.levels i = some u → UnivNamesIn (arenaLen names) u
  nodes : ∀ i n, termCell t.scope i = some n → NodeNamesIn (arenaLen names) n

/-- The seven term arenas of two stores hold the same values. -/
structure TermArenasEq (a b : scope_backend.Storage) : Prop where
  packed : arenaVals a.packed = arenaVals b.packed
  extra : arenaVals a.extra = arenaVals b.extra
  level_args : arenaVals a.level_args = arenaVals b.level_args
  wide_masks : arenaVals a.wide_masks = arenaVals b.wide_masks
  nats : arenaVals a.nats = arenaVals b.nats
  strs : arenaVals a.strs = arenaVals b.strs
  free_bounds : arenaVals a.free_bounds = arenaVals b.free_bounds

/-- Every `Name` handle stored directly in a declaration row is below `nLen`. -/
def DeclNamesIn (nLen : Nat) (d : env.Decl) : Prop :=
  d.«name».val < nLen ∧
  (∀ p ∈ d.params.val, p.val < nLen) ∧
  match d.kind with
  | .Inductive _ _ ctors _ _ _ all _ _ =>
      (∀ c ∈ ctors.val, c.val < nLen) ∧ (∀ a ∈ all.val, a.val < nLen)
  | .Constructor parent _ _ => parent.val < nLen
  | .Recursor _ _ _ _ rules _ ind =>
      ind.val < nLen ∧ ∀ r ∈ rules.val, r.ctor.val < nLen
  | _ => True

/-- Every `Name` handle in every installed row of `rows` is below `nLen`. -/
def EnvNamesIn (rows : U32 → Option env.Decl) (nLen : Nat) : Prop :=
  ∀ n d, rows n = some d → DeclNamesIn nLen d

/-- Every expression and level handle stored directly in a declaration row is in range of `t`. -/
def DeclHandlesIn (t : term.Terms) (d : env.Decl) : Prop :=
  d.ty.val < termLen t.scope ∧
  match d.kind with
  | .Definition vh _ => vh.val < termLen t.scope
  | .Inductive _ _ _ _ _ _ _ res idx =>
      res.val < arenaLen t.u.levels ∧ idx.val < arenaLen t.u.levels
  | .Recursor _ _ _ _ rules _ _ =>
      ∀ r ∈ rules.val, r.rhs.val < termLen t.scope
  | _ => True

/-- Every installed row in `rows` (in both unpoisoned and failed states) has in-range expression
and level handles in `t`. -/
def EnvHandlesIn (t : term.Terms) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → DeclHandlesIn t d

/-- Every installed `.Quot str` row in `rows` carries a valid quotient tag (`"type"`, `"ctor"`,
`"lift"`, or `"ind"`), so `Meaning.readRow` / `DenotesRow` decodes every installed row on both
unpoisoned and failed inputs (Flag 2a-4). -/
def QuotKindValid (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d str, rows n = some d → d.kind = .Quot str → (quotKindOfStr? str).isSome

/-- No snapshot lease, save holder, or term-fork lease is active on `s`.
Holds at every quiescent session boundary. -/
def Unleased (s : parse.Input) : Prop :=
  s.env.decls_ledger.holders.val = [] ∧
  s.env.names_ledger.holders.val = [] ∧
  s.env.names.leases = 0#usize ∧
  s.env.name_keys.leases = 0#usize ∧
  s.t.scope.packed.leases = 0#usize ∧
  s.t.scope.extra.leases = 0#usize ∧
  s.t.scope.level_args.leases = 0#usize ∧
  s.t.scope.wide_masks.leases = 0#usize ∧
  s.t.scope.nats.leases = 0#usize ∧
  s.t.scope.strs.leases = 0#usize ∧
  s.t.scope.free_bounds.leases = 0#usize ∧
  s.t.scope.hints.heads.leases = 0#usize ∧
  s.t.scope.hints.previous.leases = 0#usize ∧
  s.t.u.levels.leases = 0#usize ∧
  s.t.u.map.leases = 0#usize ∧
  s.env.saved_decls_undo = 0#usize

/-- Part 1 (physical half) for a failed input (`RepFailed`, `stateful-layer-rep.md` §1).
No `EnvOK` and no semantic invariant on rows or caches; suffices for `rollback`, builders,
inspections (`get_decl`), and `Engine`/`Error::import` physical frames. -/
structure RepPhysFailed (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unpacked : InputUnpacked s
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  compactNone : s.env.compact_name_intern = none
  unleased : Unleased s

/-- Part 1 (physical half) for an unpoisoned input (`Rep`, `stateful-layer-rep.md` §1). -/
structure RepPhys (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  core : RepPhysFailed s rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE rows

/-! ### In-memory arena WF, prefix-to-cell bridge, and bound monotonicity -/

/-- `RepPhysFailed` yields `InMemoryArenaWF` on the seven term arenas, `u.levels`, `names` and
`name_keys`, needed to bridge `arenaVals` prefix (`TermsPrefix`/`NamesPrefix`) to cell preservation
via `arenaCell_eq_vals`. -/
theorem repPhysFailed_arenas_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) :
    InMemoryArenaWF s.t.scope.packed ∧ InMemoryArenaWF s.t.scope.extra ∧
    InMemoryArenaWF s.t.scope.level_args ∧ InMemoryArenaWF s.t.scope.wide_masks ∧
    InMemoryArenaWF s.t.scope.nats ∧ InMemoryArenaWF s.t.scope.strs ∧
    InMemoryArenaWF s.t.scope.free_bounds ∧
    InMemoryArenaWF s.t.u.levels ∧
    InMemoryArenaWF s.env.names ∧
    InMemoryArenaWF s.env.name_keys := by
  sorry

/-- Prefix on `arenaVals` plus `RepPhysFailed` (`InMemoryArenaWF`) on both sides yields the full
`ArenasExtend s₀ s` (`TermsPrefix`, `NamesPrefix`, and cell extension on every arena).
Proof idea: `arenaCell_eq_vals` (`EnvTransaction.lean:49`) on each arena. -/
theorem arenasExtend_of_prefix_wf {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hp : RepPhysFailed s rows)
    (ht : TermsPrefix s₀.t s.t) (hn : NamesPrefix s₀.env s.env) :
    ArenasExtend s₀ s := by
  sorry

/-- `TermNamesIn` is preserved when `names` grows (`NamesPrefix`). -/
theorem termNamesIn_mono_names {t : term.Terms} {e₀ e : env.Environment}
    (hn : TermNamesIn t e₀.names) (hpre : NamesPrefix e₀ e) :
    TermNamesIn t e.names := by
  sorry

/-- `EnvNamesIn` is preserved when `names` grows (`NamesPrefix`). -/
theorem envNamesIn_mono_names {rows : U32 → Option env.Decl} {e₀ e : env.Environment}
    (hn : EnvNamesIn rows (arenaLen e₀.names)) (hpre : NamesPrefix e₀ e) :
    EnvNamesIn rows (arenaLen e.names) := by
  sorry

/-- `EnvHandlesIn` is preserved when `t` grows (`TermsPrefix`). -/
theorem envHandlesIn_mono_terms {t₀ t : term.Terms} {rows : U32 → Option env.Decl}
    (hh : EnvHandlesIn t₀ rows) (hpre : TermsPrefix t₀ t) :
    EnvHandlesIn t rows := by
  sorry

/-! ### Denotation totality and rollback/rewind restriction (`stateful-layer-frame.md` §1.4) -/

/-- Every in-range name handle denotes a `Model.Name`.
Proof idea: strong induction on `n.val < arenaLen s.env.name_keys` via `NameKeysOK`. -/
theorem denotesName_total_of_wf {s : parse.Input} (hk : NameKeysOK s.env)
    {n : U32} (hn : n.val < arenaLen s.env.name_keys) :
    ∃ nm, DenotesName s n nm := by
  sorry

/-- Every in-range level handle denotes a `Model.ULevel`.
Proof idea: strong induction on `l.val < arenaLen s.t.u.levels` via `LevelArenaWF.earlier`,
`TermNamesIn.levels`, and `denotesName_total_of_wf`. -/
theorem denotesLevel_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {l : U32} (hl : l.val < arenaLen s.t.u.levels) :
    ∃ u, DenotesLevel s l u := by
  sorry

/-- Every in-range expression handle denotes a `Model.Term`.
Proof idea: obtain `RawTermDenotes` from `StoreOK.terms.decodes`; induct on `RawTermDenotes` using
`ArenasOK.levelsIn`, `TermNamesIn.nodes`, `denotesName_total_of_wf`, and `denotesLevel_total_of_wf`. -/
theorem denotesTerm_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {e : U32} (he : e.val < termLen s.t.scope) :
    ∃ t, DenotesTerm s e t := by
  sorry

/-- Every installed row in a physically well-formed input (even failed) denotes some `Model.Row`.
Proof idea: `DeclNamesIn`, `DeclHandlesIn`, `QuotKindValid`, and `denotes{Name,Level,Term}_total_of_wf`. -/
theorem denotesRow_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {h : U32} {raw : env.Decl}
    (hrow : rows h = some raw) :
    ∃ r, DenotesRow s raw r := by
  sorry

/-- Rollback/rewind reflection: any handle already in range at `s₀` denotes the same `Model.Name`,
`Model.ULevel`, or `Model.Term` in `s₀` as in any extension `s`.
Proof idea: `total_of_wf` at `s₀`, lifted along `ArenaExtends` (`arenaExtends_of_prefix_wf`),
unified by `Denotes*.functional`. -/
theorem denotesName_restrict {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {n : U32} (hn : n.val < arenaLen s₀.env.name_keys) {nm : Model.Name}
    (h : DenotesName s n nm) : DenotesName s₀ n nm := by
  sorry

theorem denotesLevel_restrict {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {l : U32} (hl : l.val < arenaLen s₀.t.u.levels) {u : Model.ULevel}
    (h : DenotesLevel s l u) : DenotesLevel s₀ l u := by
  sorry

theorem denotesTerm_restrict {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {e : U32} (he : e.val < termLen s₀.t.scope) {t : Model.Term}
    (h : DenotesTerm s e t) : DenotesTerm s₀ e t := by
  sorry

/-! ### Exhaustive term-store mutator physical frame lemmas (`stateful-layer-frame.md` §2) -/

/-- `Terms.level` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `UnivNamesIn`. -/
theorem terms_level_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {u : level_ast.Univ} {l : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hu : UnivNamesIn (arenaLen names) u)
    (hcall : term.Terms.level t u = .ok (l, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ l.val < arenaLen t'.u.levels := by
  sorry

/-- `Terms.node` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `NodeNamesIn`. -/
theorem terms_node_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {nd : expr_ast.Node} {e : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hnd : NodeNamesIn (arenaLen names) nd)
    (hcall : term.Terms.node t nd = .ok (e, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ e.val < termLen t'.scope := by
  sorry

/-- `Terms.constant` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `n < names.len`. -/
theorem terms_constant_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {n : U32} {us : Slice U32} {e : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (hname : n.val < arenaLen names)
    (hcall : term.Terms.constant t n us = .ok (e, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ e.val < termLen t'.scope := by
  sorry

/-- `Terms.app` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix`. -/
theorem terms_app_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {f a e : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.app t f a = .ok (e, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ e.val < termLen t'.scope := by
  sorry

/-- `Storage.free_variable` preserves `StoreOK`, `TermNamesIn`, and `arenaVals` prefix. -/
theorem storage_free_variable_phys_frame {t : term.Terms} {s' : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {v : U32} {oe : Option U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : scope_backend.Storage.free_variable t.scope v = .ok (oe, s')) :
    let t' := { t with scope := s' }
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧
    (∀ e, oe = some e → e.val < termLen t'.scope) := by
  sorry

/-- `scope_adapter.close` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix`. -/
theorem terms_close_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e var depth res : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (he : e.val < termLen t.scope)
    (hcall : term.scope_adapter.close t e var depth = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  sorry

/-- `Terms.abstract_range` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix`. -/
theorem terms_abstract_range_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e lo hi res : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (he : e.val < termLen t.scope)
    (hcall : term.Terms.abstract_range t e lo hi = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  sorry

/-- `Terms.subst_many` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `e` and all
`values` are in range (`stateful-layer-frame.md` §2 `set_arguments` bound). -/
theorem terms_subst_many_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e res : U32} {values : Slice U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (he : e.val < termLen t.scope)
    (hvals : ∀ v ∈ values.val, v.val < termLen t.scope)
    (hcall : term.Terms.subst_many t e values = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  sorry

/-- `Terms.instantiate_levels` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `e`
and all `us` are in range (`stateful-layer-frame.md` §2 `instance_levels` bound). -/
theorem terms_instantiate_levels_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e res : U32} {ps us : Slice U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (he : e.val < termLen t.scope)
    (hus : ∀ l ∈ us.val, l.val < arenaLen t.u.levels)
    (hcall : term.Terms.instantiate_levels t e ps us = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  sorry

/-- `Terms.freeze` preserves `TermsPhysOK`, `TermNamesIn`, and `arenaVals` identically. -/
theorem terms_freeze_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.freeze t = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t.scope ∧
    arenaVals t'.u.levels = arenaVals t.u.levels := by
  sorry

/-- `Terms.fork_leased` yields a worker fork with identical `arenaVals`, `TermsPhysOK`, and
`TermNamesIn` (including `base_len = termLen`), and keeps the owner's `arenaVals` unchanged. -/
theorem terms_fork_leased_phys_frame {t fork owner : term.Terms} {lease : term.TermsLease}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.fork_leased t = .ok ((fork, lease), owner)) :
    TermsPhysOK fork ∧ TermNamesIn fork names ∧
    TermArenasEq fork.scope t.scope ∧
    arenaVals fork.u.levels = arenaVals t.u.levels ∧
    TermArenasEq owner.scope t.scope ∧
    arenaVals owner.u.levels = arenaVals t.u.levels := by
  sorry

/-- `Terms.retire` touches only lease counts, preserving `TermsPhysOK`, `TermNamesIn`, and `arenaVals`. -/
theorem terms_retire_phys_frame {t t' : term.Terms} {lease : term.TermsLease}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.retire t lease = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t.scope ∧
    arenaVals t'.u.levels = arenaVals t.u.levels := by
  sorry

/-- `Terms.rewind` to checkpoint `cp` of an earlier prefix `t₀` restores `TermsPhysOK`,
`TermNamesIn`, and exact `arenaVals` of `t₀` (preserving `EnvHandlesIn t₀ rows` for any row table
valid at `t₀`, such as after `rollback` or `check_zero_rank`). -/
theorem terms_rewind_phys_frame {t₀ t t' : term.Terms} {cp : term.TermsCheckpoint}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht₀ : TermsPhysOK t₀) (hn₀ : TermNamesIn t₀ names)
    (ht : TermsPhysOK t) (hpre : TermsPrefix t₀ t)
    (hcp : term.Terms.checkpoint t₀ = .ok cp)
    (hcall : term.Terms.rewind t cp = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t₀.scope ∧
    arenaVals t'.u.levels = arenaVals t₀.u.levels := by
  sorry

end Layered.Stateful
