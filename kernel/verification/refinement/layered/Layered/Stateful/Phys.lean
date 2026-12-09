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

private theorem arenaCell_some_of_lt_ph {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hw : InMemoryArenaWF a) {i : Nat} (hi : i < arenaLen a) : ∃ x, arenaCell a i = some x := by
  rw [arenaCell_eq_append hw]
  have hlt : i < (a.base.values.val ++ a.tail.val).length := by
    simp only [arenaLen, hw.baseLen] at hi
    simpa [List.length_append] using hi
  exact ⟨_, List.getElem?_eq_getElem hlt⟩

private theorem arenaExtends_of_prefix_ph {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (hwa : InMemoryArenaWF a) (hwb : InMemoryArenaWF b)
    (hp : a.base.values.val ++ a.tail.val <+: b.base.values.val ++ b.tail.val) :
    ArenaExtends a b := by
  intro k v hv
  rw [arenaCell_eq_append hwa] at hv
  rw [arenaCell_eq_append hwb]
  have hlt : k < (a.base.values.val ++ a.tail.val).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getElem?_append_left hlt]; exact hv

private theorem arenaLen_le_of_prefix_ph {α : Type} {a b : verified_arena.Arena α}
    (hwa : InMemoryArenaWF a) (hwb : InMemoryArenaWF b)
    (hp : a.base.values.val ++ a.tail.val <+: b.base.values.val ++ b.tail.val) :
    arenaLen a ≤ arenaLen b := by
  have := hp.length_le
  simp only [List.length_append] at this
  simp only [arenaLen, hwa.baseLen, hwb.baseLen]
  omega

private theorem forall₂_of_forall_ph {α β : Type} {R : α → β → Prop} :
    ∀ (l : List α), (∀ x ∈ l, ∃ y, R x y) → ∃ ys, List.Forall₂ R l ys
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := forall₂_of_forall_ph xs (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, .cons hy hys⟩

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
  have hs := hp.terms.store.terms.store
  exact ⟨hs.packed, hs.extra, hs.level_args, hs.wide_masks, hs.nats, hs.strs, hs.free_bounds,
    hp.terms.levels.mem, hp.keys.tables.1, hp.keys.tables.2.1⟩

/-- Prefix on `arenaVals` plus `RepPhysFailed` (`InMemoryArenaWF`) on both sides yields the full
`ArenasExtend s₀ s` (`TermsPrefix`, `NamesPrefix`, and cell extension on every arena).
Proof idea: `arenaCell_eq_vals` (`EnvTransaction.lean:49`) on each arena. -/
theorem arenasExtend_of_prefix_wf {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hp : RepPhysFailed s rows)
    (ht : TermsPrefix s₀.t s.t) (hn : NamesPrefix s₀.env s.env) :
    ArenasExtend s₀ s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := repPhysFailed_arenas_wf hp₀
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := repPhysFailed_arenas_wf hp
  exact ⟨ht, hn,
    ⟨arenaExtends_of_prefix_ph a1 b1 ht.packed, arenaExtends_of_prefix_ph a2 b2 ht.extra,
      arenaExtends_of_prefix_ph a3 b3 ht.level_args, arenaExtends_of_prefix_ph a4 b4 ht.wide_masks,
      arenaExtends_of_prefix_ph a5 b5 ht.nats, arenaExtends_of_prefix_ph a6 b6 ht.strs⟩,
    arenaExtends_of_prefix_ph a8 b8 ht.levels, arenaExtends_of_prefix_ph a9 b9 hn.1,
    arenaExtends_of_prefix_ph a10 b10 hn.2⟩

/-- `TermNamesIn` is preserved when `names` grows (`NamesPrefix`). -/
theorem termNamesIn_mono_names {t : term.Terms} {e₀ e : env.Environment}
    (hw₀ : InMemoryArenaWF e₀.names) (hw : InMemoryArenaWF e.names)
    (hn : TermNamesIn t e₀.names) (hpre : NamesPrefix e₀ e) :
    TermNamesIn t e.names := by
  have hle := arenaLen_le_of_prefix_ph hw₀ hw hpre.1
  refine ⟨fun i u hu => ?_, fun i n hc => ?_⟩
  · have h := hn.levels i u hu
    cases u <;> simp only [UnivNamesIn] at h ⊢ <;> omega
  · have h := hn.nodes i n hc
    cases n <;> simp only [NodeNamesIn] at h ⊢ <;> omega

/-- `EnvNamesIn` is preserved when `names` grows (`NamesPrefix`). -/
theorem envNamesIn_mono_names {rows : U32 → Option env.Decl} {e₀ e : env.Environment}
    (hw₀ : InMemoryArenaWF e₀.names) (hw : InMemoryArenaWF e.names)
    (hn : EnvNamesIn rows (arenaLen e₀.names)) (hpre : NamesPrefix e₀ e) :
    EnvNamesIn rows (arenaLen e.names) := by
  have hle := arenaLen_le_of_prefix_ph hw₀ hw hpre.1
  intro n d hd
  obtain ⟨h1, h2, h3⟩ := hn n d hd
  refine ⟨by omega, fun p hp => by have := h2 p hp; omega, ?_⟩
  revert h3
  cases d.kind with
  | Inductive _ _ ctors _ _ _ all _ _ =>
    exact fun h => ⟨fun c hc => by have := h.1 c hc; omega, fun a ha => by have := h.2 a ha; omega⟩
  | Constructor parent _ _ => exact fun h => by simp only at h ⊢; omega
  | Recursor _ _ _ _ rules _ ind =>
    exact fun h => ⟨by have := h.1; omega, fun r hr => by have := h.2 r hr; omega⟩
  | _ => exact fun _ => trivial

/-- `EnvHandlesIn` is preserved when `t` grows (`TermsPrefix`). -/
theorem envHandlesIn_mono_terms {t₀ t : term.Terms} {rows : U32 → Option env.Decl}
    (hs₀ : TermStoreWF t₀.scope) (hs : TermStoreWF t.scope)
    (hl₀ : InMemoryArenaWF t₀.u.levels) (hl : InMemoryArenaWF t.u.levels)
    (hh : EnvHandlesIn t₀ rows) (hpre : TermsPrefix t₀ t) :
    EnvHandlesIn t rows := by
  have hle : termLen t₀.scope ≤ termLen t.scope := arenaLen_le_of_prefix_ph hs₀.packed hs.packed hpre.packed
  have hlel := arenaLen_le_of_prefix_ph hl₀ hl hpre.levels
  intro n d hd
  obtain ⟨h1, h2⟩ := hh n d hd
  refine ⟨by omega, ?_⟩
  revert h2
  cases d.kind with
  | Definition vh _ => exact fun h => by simp only at h ⊢; omega
  | Inductive _ _ _ _ _ _ _ res idx => exact fun h => ⟨by have := h.1; omega, by have := h.2; omega⟩
  | Recursor _ _ _ _ rules _ _ => exact fun h r hr => by have := h r hr; omega
  | _ => exact fun _ => trivial

/-! ### Denotation totality and rollback/rewind restriction (`stateful-layer-frame.md` §1.4) -/

/-- Every in-range name handle denotes a `Model.Name`.
Proof idea: strong induction on `n.val < arenaLen s.env.name_keys` via `NameKeysOK`. -/
theorem denotesName_total_of_wf {s : parse.Input} (hk : NameKeysOK s.env)
    {n : U32} (hn : n.val < arenaLen s.env.name_keys) :
    ∃ nm, DenotesName s n nm := by
  have hw := hk.tables.2.1
  suffices h : ∀ m (n : U32), n.val = m → m < arenaLen s.env.name_keys → ∃ nm, DenotesName s n nm from
    h _ n rfl hn
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hm hlt
    subst hm
    obtain ⟨k, hkc⟩ := arenaCell_some_of_lt_ph hw hlt
    cases k with
    | Root => exact ⟨_, NameKeyDenotes.root hkc⟩
    | Str p str =>
      have hp := hk.strParent _ _ _ hkc
      obtain ⟨txt, htxt⟩ := hk.utf8 _ _ _ hkc
      obtain ⟨nm, hnm⟩ := ih p.val hp p rfl (by omega)
      exact ⟨_, NameKeyDenotes.str hkc htxt hnm⟩
    | Num p k =>
      have hp := hk.numParent _ _ _ hkc
      obtain ⟨nm, hnm⟩ := ih p.val hp p rfl (by omega)
      exact ⟨_, NameKeyDenotes.num hkc hnm⟩

/-- Every in-range level handle denotes a `Model.ULevel`.
Proof idea: strong induction on `l.val < arenaLen s.t.u.levels` via `LevelArenaWF.earlier`,
`TermNamesIn.levels`, and `denotesName_total_of_wf`. -/
theorem denotesLevel_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {l : U32} (hl : l.val < arenaLen s.t.u.levels) :
    ∃ u, DenotesLevel s l u := by
  have hw := hp.terms.levels
  suffices h : ∀ m (l : U32), l.val = m → m < arenaLen s.t.u.levels → ∃ u, DenotesLevel s l u from
    h _ l rfl hl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro l hm hlt
    subst hm
    obtain ⟨u, huc⟩ := arenaCell_some_of_lt_ph hw.mem hlt
    have hearly := hw.earlier _ _ huc
    cases u with
    | Zero => exact ⟨_, .zero huc⟩
    | Param p =>
      have hpn : p.val < arenaLen s.env.names := hp.termNames.levels _ _ huc
      obtain ⟨nm, hnm⟩ := denotesName_total_of_wf hp.keys (n := p) (by rw [← hp.keys.tables.2.2.1]; exact hpn)
      exact ⟨_, .param huc hnm⟩
    | Succ a =>
      have ha : a.val < l.val := hearly
      obtain ⟨ua, hua⟩ := ih a.val ha a rfl (by omega)
      exact ⟨_, .succ huc hua⟩
    | Max a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hearly
      obtain ⟨ua, hua⟩ := ih a.val ha a rfl (by omega)
      obtain ⟨ub, hub⟩ := ih b.val hb b rfl (by omega)
      exact ⟨_, .max huc hua hub⟩
    | IMax a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hearly
      obtain ⟨ua, hua⟩ := ih a.val ha a rfl (by omega)
      obtain ⟨ub, hub⟩ := ih b.val hb b rfl (by omega)
      exact ⟨_, .imax huc hua hub⟩

/-- Every in-range expression handle denotes a `Model.Term`.
Proof idea: obtain `RawTermDenotes` from `StoreOK.terms.decodes`; induct on `RawTermDenotes` using
`ArenasOK.levelsIn`, `TermNamesIn.nodes`, `denotesName_total_of_wf`, and `denotesLevel_total_of_wf`. -/
theorem denotesTerm_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {e : U32} (he : e.val < termLen s.t.scope) :
    ∃ t, DenotesTerm s e t := by
  have hst := hp.terms.store.terms
  have hnameK : ∀ n : U32, n.val < arenaLen s.env.names → ∃ nm, DenotesName s n nm := fun n hn =>
    denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hn)
  obtain ⟨raw, hraw⟩ := hst.decodes e he
  clear he
  induction hraw with
  | bound hc => exact ⟨_, .bound hc⟩
  | free hc => exact ⟨_, .free hc⟩
  | sort hc =>
    have hl := hst.levelsIn _ _ hc
    obtain ⟨u, hu⟩ := denotesLevel_total_of_wf hp hl
    exact ⟨_, .sort hc hu⟩
  | const hc =>
    have hl := hst.levelsIn _ _ hc
    obtain ⟨nm, hnm⟩ := hnameK _ (hp.termNames.nodes _ _ hc)
    obtain ⟨ls, hls⟩ := forall₂_of_forall_ph _ (fun x hx => denotesLevel_total_of_wf hp (hl x hx))
    exact ⟨_, .const hc hnm hls⟩
  | app hc _ _ ih1 ih2 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2
    exact ⟨_, .app hc h1 h2⟩
  | lam hc _ _ ih1 ih2 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2
    exact ⟨_, .lam hc h1 h2⟩
  | pi hc _ _ ih1 ih2 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2
    exact ⟨_, .pi hc h1 h2⟩
  | letE hc _ _ _ ih1 ih2 ih3 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2; obtain ⟨t3, h3⟩ := ih3
    exact ⟨_, .letE hc h1 h2 h3⟩
  | proj hc _ ih =>
    obtain ⟨nm, hnm⟩ := hnameK _ (hp.termNames.nodes _ _ hc)
    obtain ⟨t1, h1⟩ := ih
    exact ⟨_, .proj hc hnm h1⟩
  | natLit hc => exact ⟨_, .natLit hc⟩
  | strLit hc => exact ⟨_, .strLit hc⟩

/-- Every installed row in a physically well-formed input (even failed) denotes some `Model.Row`.
Proof idea: `DeclNamesIn`, `DeclHandlesIn`, `QuotKindValid`, and `denotes{Name,Level,Term}_total_of_wf`. -/
theorem denotesRow_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {h : U32} {raw : env.Decl}
    (hrow : rows h = some raw) :
    ∃ r, DenotesRow s raw r := by
  have hnameK : ∀ n : U32, n.val < arenaLen s.env.names → ∃ nm, DenotesName s n nm := fun n hn =>
    denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hn)
  have hnames := hp.envNames h raw hrow
  have hhand := hp.envHandles h raw hrow
  obtain ⟨hnm, hps, hkn⟩ := hnames
  obtain ⟨hty, hkh⟩ := hhand
  obtain ⟨nm, dnm⟩ := hnameK _ hnm
  obtain ⟨ps, dps⟩ := forall₂_of_forall_ph _ (fun x hx => hnameK x (hps x hx))
  obtain ⟨ty, dty⟩ := denotesTerm_total_of_wf hp hty
  have hkind : ∃ k, DenotesKind s raw.kind k := by
    revert hkn hkh
    cases hk : raw.kind with
    | Axiom => intro _ _; exact ⟨.axiom, trivial⟩
    | Opaque => intro _ _; exact ⟨.opaque, trivial⟩
    | Definition vh hints =>
      intro _ hv
      obtain ⟨v, dv⟩ := denotesTerm_total_of_wf hp hv
      exact ⟨.definition v (hintsOfRaw hints), dv, rfl⟩
    | Inductive np ni ctors rec refl nst all res idx =>
      intro hn hh
      obtain ⟨cs, dcs⟩ := forall₂_of_forall_ph _ (fun x hx => hnameK x (hn.1 x hx))
      obtain ⟨als, das⟩ := forall₂_of_forall_ph _ (fun x hx => hnameK x (hn.2 x hx))
      obtain ⟨ur, dur⟩ := denotesLevel_total_of_wf hp hh.1
      obtain ⟨ui, dui⟩ := denotesLevel_total_of_wf hp hh.2
      exact ⟨.former np.val ni.val cs rec refl nst.val als ur ui,
        rfl, rfl, dcs, rfl, rfl, rfl, das, dur, dui⟩
    | Constructor ind np nf =>
      intro hn _
      obtain ⟨ni, dni⟩ := hnameK _ hn
      exact ⟨.ctor ni np.val nf.val, dni, rfl, rfl⟩
    | Recursor np ni nm' nmin rules kf ind =>
      intro hn hh
      obtain ⟨ni', dni⟩ := hnameK _ hn.1
      obtain ⟨rs, drs⟩ := forall₂_of_forall_ph (R := DenotesRule s) _ (fun r hr => by
        obtain ⟨c, dc⟩ := hnameK _ (hn.2 r hr)
        obtain ⟨t, dt⟩ := denotesTerm_total_of_wf hp (hh r hr)
        exact ⟨⟨c, r.nfields.val, t⟩, dc, rfl, dt⟩)
      exact ⟨.recursor np.val ni.val nm'.val nmin.val rs kf ni', rfl, rfl, rfl, rfl, drs, rfl, dni⟩
    | Quot str =>
      intro _ _
      obtain ⟨qk, hqk⟩ := Option.isSome_iff_exists.mp (hp.quotValid h raw str hrow hk)
      exact ⟨.quotient qk nm nm, hqk⟩
  obtain ⟨k, dk⟩ := hkind
  exact ⟨⟨nm, ps, ty, k, raw.unsafe_, raw.«partial»⟩, dnm, dps, dty, dk, rfl, rfl⟩

/-- Rollback/rewind reflection: any handle already in range at `s₀` denotes the same `Model.Name`,
`Model.ULevel`, or `Model.Term` in `s₀` as in any extension `s`.
Proof idea: `total_of_wf` at `s₀`, lifted along `ArenaExtends` (`arenaExtends_of_prefix_wf`),
unified by `Denotes*.functional`. -/
theorem denotesName_restrict {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {n : U32} (hn : n.val < arenaLen s₀.env.name_keys) {nm : Model.Name}
    (h : DenotesName s n nm) : DenotesName s₀ n nm := by
  obtain ⟨nm₀, h₀⟩ := denotesName_total_of_wf hp₀.keys hn
  rw [DenotesName.functional h (DenotesName.mono hext h₀)]
  exact h₀

theorem denotesLevel_restrict {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {l : U32} (hl : l.val < arenaLen s₀.t.u.levels) {u : Model.ULevel}
    (h : DenotesLevel s l u) : DenotesLevel s₀ l u := by
  obtain ⟨u₀, h₀⟩ := denotesLevel_total_of_wf hp₀ hl
  rw [DenotesLevel.functional h (DenotesLevel.mono hext h₀)]
  exact h₀

theorem denotesTerm_restrict {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {e : U32} (he : e.val < termLen s₀.t.scope) {t : Model.Term}
    (h : DenotesTerm s e t) : DenotesTerm s₀ e t := by
  obtain ⟨t₀, h₀⟩ := denotesTerm_total_of_wf hp₀ he
  rw [DenotesTerm.functional h (DenotesTerm.mono hext h₀)]
  exact h₀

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

/-- `Terms.freeze` preserves `TermsPhysOK`, `TermNamesIn`, and the node and level arenas' values, and
flushes the free tail. -/
theorem terms_freeze_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.freeze t = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t.scope ∧
    arenaVals t'.u.levels = arenaVals t.u.levels ∧ t'.scope.free_tail.val = [] := by
  sorry

/-- `Terms.fork_leased` of a store with an empty free tail yields a worker fork and an owner that both
keep `TermsPhysOK`, `TermNamesIn` (the fork with `base_len = termLen`) and the arenas' values; the fork
starts with an empty free tail and the owner keeps its own. -/
theorem terms_fork_leased_phys_frame {t fork owner : term.Terms} {lease : term.TermsLease}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (htail : t.scope.free_tail.val = [])
    (hcall : term.Terms.fork_leased t = .ok ((fork, lease), owner)) :
    TermsPhysOK fork ∧ TermNamesIn fork names ∧
    TermArenasEq fork.scope t.scope ∧
    arenaVals fork.u.levels = arenaVals t.u.levels ∧ fork.scope.free_tail.val = [] ∧
    TermsPhysOK owner ∧ TermNamesIn owner names ∧
    TermArenasEq owner.scope t.scope ∧
    arenaVals owner.u.levels = arenaVals t.u.levels ∧ owner.scope.free_tail = t.scope.free_tail := by
  sorry

/-- `Terms.retire` touches only lease counts, preserving `TermsPhysOK`, `TermNamesIn`, and `arenaVals`. -/
theorem terms_retire_phys_frame {t t' : term.Terms} {lease : term.TermsLease}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.retire t lease = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t.scope ∧
    arenaVals t'.u.levels = arenaVals t.u.levels ∧ t'.scope.free_tail = t.scope.free_tail := by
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
