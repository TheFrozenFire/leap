# Stateful layer: part 1 (physical half) and the pure physical `Engine` frame lemma

This file is the second half of the Milestone 2 paper plan of the [stateful layer plan](stateful-layer-plan.md) (paired with [stateful-layer-rep.md](stateful-layer-rep.md), which gives parts 2 to 4 of `Rep` and `RepFailed`). It contains:
1. **Findings at the top (§0):** the three Rust-verified facts at `f7b82d7bdb` that determine the exact minimal premises of the pure physical `Engine` frame lemma (where Rust checks handles itself and where a purely syntactic range invariant is required).
2. **Part 1, physical half (§1):** exact Lean text (not yet compiled) of `RepPhys`, `RepPhysFailed`, `TermsPhysOK`, `TermNamesIn`, `EnvNamesIn`, handle-to-tree denotation (`StructLevel`, `StructExpr`, `DenotesName`, `DenotesLevel`, `DenotesTerm`), the agreed interface `ArenasExtend` and `Denotes.mono` / `Denotes.restrict`, and the growth/rewind lemmas.
3. **Exhaustive term-store operation inventory (§2):** every term-store mutator called by `nbe::Engine`, `nbe::diagnostic`, `check::Checker`, and `error::Error::import`, with the exact Rust lines that check its arguments and its named Lean frame lemma.
4. **Paper proof of the pure physical `Engine` & `Checker` frame lemma (§3):** down to named lemmas, for **every outcome** (including panic-free `Err` runs and non-poisoning refused queries), with **no** premise on `EnvOK`, `StoreInv`, or `Context` resolution semantics.
5. **Worker forks (§4):** the same lemma on a worker's fork (`base_len > 0`) and its exact role in Milestone 4 (`Error::attach` → `Error::import`).

Existing Lean definitions and theorems are cited with their file and line on proof trunk `4a07cef17c` under `kernel/verification/refinement/`. Rust references are to `kernel/src` at `f7b82d7bdb`.

---

## 0. Findings (where handle checks stop, and the exact minimal premises)

1. **Finding F1 — Core evaluation already preserves `out.t = en.t` unconditionally; all `Engine` term-store writes live in `export_level`, `quote`/`read_back`, and `diagnostic::verdict` (the `Err` path).**
   - Every function in the core NbE evaluator mutual fixpoint (`Proof.Core.functions`: `eval`, `whnf`, `infer`, `conv`, `apply`, `project`, `iota`, `unfold`, `value_type`, `is_prop_type`, `conv_types`, `sort_level`, `check_telescope`, `check_value`, etc.) never mutates `en.t`: `Layered/Nbe/Physical/EngineTermsFrame.lean:672-707` already proves `output.t = input.t` with **zero premises**.
   - The only term-store mutators in `nbe.rs` (outside `#[cfg(test)]`) are `Engine::export_level` (`nbe.rs:2377-2386`, calling `self.t.level`) and `Engine::quote` / `Engine::read_back` (`nbe.rs:5521-5589, 5783-5786`, calling `export_level`, `t.node`, `t.constant`, `t.app`).
   - **Critical for the `Err` path:** every public/crate `Engine` entry point (`check_decl_type` `:5594`, `check_decl_value` `:5666`, `eval_term` `:5732`, `infer_term` `:5738`, `level_of_sort` `:5758`, `is_sort_zero` `:5764`, `weak_head` `:5771`, `types_agree` `:5777`, `read_back` `:5783`) ends with `diagnostic::verdict(self, r)` (`nbe/diagnostic.rs:336-352`). On `Err` (when `wanted` is `None`), `verdict` calls `exception` → `build_diagnostic` → `diagnostic_term` / `diagnostic_expr` (`nbe/diagnostic.rs:130-334`) and `engine.quote`, which additionally call `engine.t.instantiate_levels` (`:163`) and `engine.t.subst_many` (`:165`). By contrast, `error.attach(&engine.t, engine.env)` (`nbe/diagnostic.rs:349`, `error.rs:240-298, 347`) takes `&Terms` immutably and writes only into a fresh private `Terms::new()`, so `attach` leaves `engine.t` untouched.

2. **Finding F2 — `StoreOK ∧ LevelArenaWF ∧ InstOK` needs one 1-line syntactic store premise (`StoreStrIn`), not `StoreInv`.**
   - `Storage::construct` (`scope_backend.rs:438-480`) checks `children_before(&node, self.nodes.len())` (`:442`), `levels_before(&node, levels.len())` (`:475`), and indexes `self.meta[*e]` (`:369`, panicking on out-of-bounds). `verified_level_store::intern` (`verified_level_store.rs:26-61`) checks `fits(node, length)` (`:37`). Therefore `t.node`, `t.level`, `t.constant`, `t.app`, `t.apps`, `t.free_variable`, `t.abstract_free`, and `t.abstract_range` can never corrupt `StoreOK ∧ LevelArenaWF ∧ InstOK` on a bad handle: a bad handle returns `None`/panics (`Result.fail`) before mutation.
   - **Unchecked boundary 1 (`Val::Str(e)` → `subst_many`):** `Engine::quote` returns `Ok(e)` directly on `Val::Str(e)` (`nbe.rs:5529`) without checking `e < en.t.nodes.len()`. In `diagnostic_expr` (`nbe/diagnostic.rs:143, 149, 165`), quoted values are pushed into `values` and passed to `engine.t.subst_many(e, &values)`. `Storage::set_arguments` (`scope_backend.rs:328-334`) writes `self.values = values` **without** checking that every element of `values` is `< self.nodes.len()`. An out-of-range `Val::Str(e)` could therefore break `StoreOK.values` (`ValuesOK`, `Layered/Terms/Store.lean:85-86`) even if `subst_many` never indexes that slot.
     - **Minimal syntactic premise:** `StoreStrIn en.s en.t.scope.nodes` (`∀ v e, en.s.vals[v] = Val::Str(e) → e.val < arenaLen en.t.scope.nodes`). This holds trivially for `Store::default()`, requires zero `StoreInv`, and is preserved by every `Engine` method because `Val::Str(e)` is constructed only at `nbe.rs:2554` when evaluating `Node::Str(_)` at an existing cell `e < t.nodes.len()`.
   - **Unchecked boundary 2 (`Terms::instantiate_levels`):** `Terms::instantiate_levels(e, &params, &levels)` (`term.rs:331-397`) stores `levels` into `self.instance_levels` (`:391`) without checking unused elements of `levels`, while `InstOK` (`Layered/Check/InstantiationInvariant.lean:63-65`) requires `List.Forall₂ (LvlEval (arenaCell t.u.levels)) t.instance_levels.val vals`. In `diagnostic_expr` (`nbe/diagnostic.rs:160-163`), every element of `levels` is first returned by `engine.export_level(*level)`, which guarantees `l.val < arenaLen t.u.levels` and hence `LvlEval` under `LevelArenaWF` — so `diagnostic_expr` needs no extra premise. Direct callers of `instantiate_levels` (in `inductive.rs` and `quotient.rs`) pass handles already in `t.u.levels`, matching `instantiate_levels_ok` (`Layered/Check/Instantiate.lean:1080-1088`).
   - **Unchecked boundary 3 (`Checker` locals):** `Checker::bind` (`check.rs:289-316`) and `Checker::telescope` (`:331-338`) pass `self.en.locals[i].0` and `values` into `abstract_range`/`node`/`subst_many`, so `EnginePhysOK` includes `LocalsIn en.locals en.t.scope.nodes` (every local's type and optional value handle is `< arenaLen en.t.scope.nodes`).

3. **Finding F3 — `TermNamesIn` is unchecked by internal builders (`t.node`, `t.level`), so preserving it requires a purely syntactic name-range invariant (`StoreNamesIn`, `EnvNamesIn`, `ContextNamesIn`, `ParamsNamesIn`), with zero `EnvOK`/`StoreInv` premises.**
   - Only the public builders `Input::level` (`parse.rs:474-476`) and `Input::node` (`:481-483`) assert `(name as usize) < self.name_count()`. Internal calls to `t.level` (`Univ::Param(p)`), `t.node` (`Node::Const(n, _)`, `Node::Proj(n, _, _)`), and `t.constant` do **not** check `name < env.names.len()`.
   - Every `Name` inserted into `en.t` by `Engine`, `nbe::diagnostic`, or `Checker` comes from one of four sources:
     1. `Engine::export_level` (`nbe.rs:2380`): `Univ::Param(p)` from `en.s.u.levels[l]`.
     2. `Engine::quote` (`nbe.rs:5561, 5568`): `Node::Proj(n, i, se)` and `Node::Const(n, &levels)` from `Head::Proj` / `Head::Const` in `en.s.vals`.
     3. `diagnostic_term` (`nbe/diagnostic.rs:179`): `Node::Proj(name, index, value)` from `DiagnosticExpr::Projection(_, name, _)`, which originated from a `Node::Proj` in `en.t.nodes`.
     4. `Checker::named_const` (`check.rs:471-475`): `n` from `synthetic::require(env, context, name)` → `env.get(n)?`, hence a key of `env.decls`.
   - `subst_many`, `abstract_free`, `abstract_range`, and `instantiate_levels` only copy `Name` handles already present in `t.nodes` and `t.u.levels`.
   - Therefore, preserving `TermNamesIn` across every `Engine` and `Checker` call requires **only** the pure syntactic name-bounds `StoreNamesIn`, `EnvNamesIn`, `ContextNamesIn`, and `ParamsNamesIn` (each a few lines of `n.val < arenaLen ev.names`), which hold trivially on `Store::default()`, on `Rep`, and on `RepFailed`.

---

## 1. Part 1, physical half (exact Lean text)

### 1.1 Existing trunk predicates reused verbatim (`4a07cef17c`)

| Predicate | Trunk location (`kernel/verification/refinement/`) | What it states |
|---|---|---|
| `arenaLen`, `arenaCell`, `strToUTF8?`, `NameKeyDenotes` | `src/LeapRefinement/Decode.lean:28-65` | Arena length/lookup through `Arena.try_get`, exact UTF-8 decoding, structural `NameKey` decoding into `Lean.Name`. |
| `InMemoryArenaWF`, `ArenaExtends`, `RawTerm`, `RawTermDenotes` | `src/LeapRefinement/Terms/Arena.lean:37-51, 483-532` | In-memory arena well-formedness (`flat = none`), cell-preserving extension, raw syntax tree decoding. |
| `LevelArenaWF` | `src/LeapRefinement/Levels/Store.lean:24-27` | `InMemoryArenaWF L ∧ LevelArenaEarlier L ∧ arenaCell L 0 = some .Zero`. |
| `ArenasOK`, `TermStoreOK` | `layered/Layered/Terms/Meta.lean:22-47` | Parallel `nodes`/`meta`, every node decodes, exact `Meta`, non-polymorphic ⇒ closed levels, all node level handles `< arenaLen L`. |
| `FreeNamesOK`, `AbstractOK`, `SubstOK`, `BlockOK`, `ValuesOK`, `StoreOK` | `layered/Layered/Terms/Store.lean:53-95` | Full `scope_backend::Storage` invariant: `TermStoreOK` plus all five caches (`free_names`, `abstract_cache`, `subst_cache`, `block_cache`, `values`). |
| `InstOK` | `layered/Layered/Check/InstantiationInvariant.lean:63-65` | `Terms.instantiated` memo agrees with `instance_params` / `instance_levels` (every `l ∈ instance_levels` satisfies `LvlEval`). |
| `NameTablesOK` | `layered/Layered/Check/InternName.lean:88-95` | Parallel `names`/`name_keys`, root `""`/`.Root` at `0`, `name_map` sound, `name_intern` inverse of `name_keys`, display texts exact. |
| `NameKeysOK` | `layered/Layered/Session/Core.lean:21-28` | `NameTablesOK`, strict parent ordering `p.val < i`, valid UTF-8 on every `.Str`, fixed spellings mapped in `name_map`. |
| `EnvRows`, `TermClosed`, `EnvOK` | `layered/Layered/Check/EnvInvariant.lean:65-100` | `decls` lookup agrees with `rows` and optional `checking_cache`; `EnvOK` adds closedness, inductive result levels, constructor field bounds, reserved-name safety. |
| `InputUnpacked` | `layered/Layered/Check/InputShape.lean:19-28` | `flat = none` on all nine trimmed arenas/maps (`nodes`, `meta`, `levels`, `map`, `names`, `name_keys`, `name_map`, `name_intern`, `decls`). |
| `TermsPrefix`, `NamesPrefix` | `layered/Layered/Session/Reach.lean:137-139`, `layered/Layered/Check/EnvTransaction.lean:140-141` | List-prefix (`<+:`) of `arenaVals` for `(nodes, meta, levels)` and `(names, name_keys)`. |

### 1.2 New Milestone 2 definitions: `TermsPhysOK`, `TermNamesIn`, `EnvNamesIn`, `RepPhys`, `RepPhysFailed`

```lean
/-- Full physical invariant of `term::Terms`, all caches included (field table §3). -/
structure TermsPhysOK (t : term.Terms) : Prop where
  store  : StoreOK t.u.levels t.scope       -- Layered/Terms/Store.lean:89
  levels : LevelArenaWF t.u.levels          -- LeapRefinement/Levels/Store.lean:24
  inst   : InstOK t                         -- Layered/Check/InstantiationInvariant.lean:63

/-- Every `Name` handle occurring in a universe level node is below `nLen`. -/
def UnivNamesIn (nLen : Nat) : level_ast.Univ → Prop
  | .Param p => p.val < nLen
  | _        => True

/-- Every `Name` handle occurring in an expression node is below `nLen`. -/
def NodeNamesIn (nLen : Nat) : expr_ast.Node → Prop
  | .Const n _  => n.val < nLen
  | .Proj n _ _ => n.val < nLen
  | _           => True

/-- Every `Name` handle stored anywhere inside `t.u.levels` or `t.scope.nodes` is interned in `names`. -/
structure TermNamesIn (t : term.Terms) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  levels : ∀ i u, arenaCell t.u.levels i = some u → UnivNamesIn (arenaLen names) u
  nodes  : ∀ i n, arenaCell t.scope.nodes i = some n → NodeNamesIn (arenaLen names) n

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

/-- Every `Name` handle in every installed row of `ev.decls` is interned in `ev.names`. -/
def EnvNamesIn (ev : env.Environment) : Prop :=
  ∀ n d, lookupDeclInMap ev.decls n = Result.ok (some d) → DeclNamesIn (arenaLen ev.names) d

/-- No snapshot lease, save holder, or term-fork lease is active on `s` (field table §§2–3).
Holds after every quiescent call; after a deferred declare (`Dc`), holds under `[S1]`. -/
def Unleased (s : parse.Input) : Prop :=
  s.env.decls_ledger.holders.val = [] ∧
  s.env.names_ledger.holders.val = [] ∧
  s.env.names.leases = 0#usize ∧
  s.env.name_keys.leases = 0#usize ∧
  s.t.scope.nodes.leases = 0#usize ∧
  s.t.scope.«meta».leases = 0#usize ∧
  s.t.scope.hints.heads.leases = 0#usize ∧
  s.t.scope.hints.previous.leases = 0#usize ∧
  s.t.u.levels.leases = 0#usize ∧
  s.t.u.map.leases = 0#usize

/-- Part 1 (physical half) for a failed input (`RepFailed`, stateful-layer-rep.md §1).
No `EnvOK` and no semantic invariant on rows or caches; suffices for `rollback`, builders,
inspections, and `Engine`/`Error::import` physical frames. -/
structure RepPhysFailed (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  rows       : EnvRows s.env rows                 -- Check/EnvInvariant.lean:65
  keys       : NameKeysOK s.env                   -- Session/Core.lean:21
  terms      : TermsPhysOK s.t
  termNames  : TermNamesIn s.t s.env.names
  envNames   : EnvNamesIn s.env
  unpacked   : InputUnpacked s                    -- Check/InputShape.lean:19
  freshBase  : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  unleased   : Unleased s                         -- [S1]; without S1, omitted while batch in flight

/-- Part 1 (physical half) for an unpoisoned input (`Rep`, stateful-layer-rep.md §1). -/
structure RepPhys (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  core         : RepPhysFailed s rows
  partialShape : PartialShape s.env               -- Check/EnvInvariant.lean:154
  live         : EnvOK s.t s.env synthetic.Context.LIVE rows  -- Check/EnvInvariant.lean:89
```

*Note on `stateful-layer-rep.md`:* `RepPhys` and `RepPhysFailed` match the 2-argument interface `RepPhys s g.rows` and `RepPhysFailed s g.rows` used in `stateful-layer-rep.md:25,33,49`. `ViewsIdle s g.marks.length` takes the mark count `g.marks.length` and sits alongside `RepMarks` / `Rep` / `RepFailed` (see our cross-check note on `stateful-layer-rep.md`). In `JobOK.closed`, keeping `TermClosed s.t e` (`Check/EnvInvariant.lean:80`) is right because `Layered/Nbe` consumes `TermClosed` directly, and under `RepPhysFailed` it implies `∃ tm, DenotesTerm s e tm ∧ tm.freeBound = 0` by `DenotesTerm.total_of_wf` below.

### 1.3 Handle-to-tree denotation (`DenotesName`, `DenotesLevel`, `DenotesTerm`) and the `ArenasExtend` / `Denotes.mono` interface

These structural trees are completely handle-free and independent of `K`'s declaration/row types:

```lean
/-- Handle-free structural universe level tree (parameter names resolved to `Lean.Name`). -/
inductive StructLevel where
  | zero
  | param (name : Lean.Name)
  | succ  (a : StructLevel)
  | max   (a b : StructLevel)
  | imax  (a b : StructLevel)
  deriving DecidableEq

/-- Handle-free structural expression tree (names resolved to `Lean.Name`, levels to `StructLevel`). -/
inductive StructExpr where
  | bound  (idx : Nat)
  | free   (fv : Nat)
  | sort   (l : StructLevel)
  | const  (name : Lean.Name) (us : List StructLevel)
  | app    (f a : StructExpr)
  | lam    (ty body : StructExpr)
  | pi     (ty body : StructExpr)
  | letE   (ty val body : StructExpr)
  | proj   (structName : Lean.Name) (fieldIdx : Nat) (s : StructExpr)
  | natLit (n : Nat)
  | strLit (s : String)
  deriving DecidableEq

/-- Handle `n` denotes `nm : Lean.Name` in `s.env.name_keys`. -/
def DenotesName (s : parse.Input) (n : U32) (nm : Lean.Name) : Prop :=
  NameKeyDenotes (arenaCell s.env.name_keys) n nm           -- LeapRefinement/Decode.lean:57

/-- Handle `l` denotes `u : StructLevel` in `s.t.u.levels` and `s.env.name_keys`. -/
inductive DenotesLevel (s : parse.Input) : U32 → StructLevel → Prop where
  | zero  {l} : arenaCell s.t.u.levels l.val = some .Zero → DenotesLevel s l .zero
  | param {l p nm} : arenaCell s.t.u.levels l.val = some (.Param p) → DenotesName s p nm →
      DenotesLevel s l (.param nm)
  | succ  {l a u} : arenaCell s.t.u.levels l.val = some (.Succ a) → DenotesLevel s a u →
      DenotesLevel s l (.succ u)
  | max   {l a b u v} : arenaCell s.t.u.levels l.val = some (.Max a b) →
      DenotesLevel s a u → DenotesLevel s b v → DenotesLevel s l (.max u v)
  | imax  {l a b u v} : arenaCell s.t.u.levels l.val = some (.IMax a b) →
      DenotesLevel s a u → DenotesLevel s b v → DenotesLevel s l (.imax u v)

/-- Handle `e` denotes `tm : StructExpr` in `s.t.scope.nodes`, `s.t.u.levels`, and `s.env.name_keys`. -/
inductive DenotesTerm (s : parse.Input) : U32 → StructExpr → Prop where
  | bound  {e i} : arenaCell s.t.scope.nodes e.val = some (.Bound i) → DenotesTerm s e (.bound i.val)
  | free   {e v} : arenaCell s.t.scope.nodes e.val = some (.Free v) → DenotesTerm s e (.free v.val)
  | sort   {e l u} : arenaCell s.t.scope.nodes e.val = some (.«Sort» l) → DenotesLevel s l u →
      DenotesTerm s e (.sort u)
  | const  {e n us nm ls} : arenaCell s.t.scope.nodes e.val = some (.Const n us) →
      DenotesName s n nm → List.Forall₂ (DenotesLevel s) (UniverseArgs.toList us) ls →
      DenotesTerm s e (.const nm ls)
  | app    {e f a tf ta} : arenaCell s.t.scope.nodes e.val = some (.App f a) →
      DenotesTerm s f tf → DenotesTerm s a ta → DenotesTerm s e (.app tf ta)
  | lam    {e t b tt tb} : arenaCell s.t.scope.nodes e.val = some (.Lam t b) →
      DenotesTerm s t tt → DenotesTerm s b tb → DenotesTerm s e (.lam tt tb)
  | pi     {e t b tt tb} : arenaCell s.t.scope.nodes e.val = some (.Pi t b) →
      DenotesTerm s t tt → DenotesTerm s b tb → DenotesTerm s e (.pi tt tb)
  | letE   {e t v b tt tv tb} : arenaCell s.t.scope.nodes e.val = some (.Let t v b) →
      DenotesTerm s t tt → DenotesTerm s v tv → DenotesTerm s b tb → DenotesTerm s e (.letE tt tv tb)
  | proj   {e n i a nm ta} : arenaCell s.t.scope.nodes e.val = some (.Proj n i a) →
      DenotesName s n nm → DenotesTerm s a ta → DenotesTerm s e (.proj nm i.val ta)
  | natLit {e n} : arenaCell s.t.scope.nodes e.val = some (.Nat n) → DenotesTerm s e (.natLit n.val)
  | strLit {e str} : arenaCell s.t.scope.nodes e.val = some (.Str str) → DenotesTerm s e (.strLit str)

/-- Agreed interface with `stateful-layer-rep.md`: the term and name arenas of `s₀` are prefixes of `s`'s. -/
def ArenasExtend (s₀ s : parse.Input) : Prop :=
  TermsPrefix s₀.t s.t ∧ NamesPrefix s₀.env s.env
```

### 1.4 Named denotation, growth, and rewind lemmas (paper proofs)

1. **`ArenasExtend.refl`, `ArenasExtend.trans`, `ArenasExtend.cells`:**
   - Reflexivity and transitivity follow immediately from `List.IsPrefix.refl` / `List.IsPrefix.trans` on `arenaVals`.
   - Under `InMemoryArenaWF` on `s₀` and `s`, `arenaVals a <+: arenaVals b` gives `ArenaExtends a b` (`∀ i x, arenaCell a i = some x → arenaCell b i = some x`) for each of the five arenas (`nodes`, `meta`, `u.levels`, `names`, `name_keys`), using `arenaCell_eq_arenaVals_get?`.
2. **`DenotesName.functional`, `DenotesLevel.functional`, `DenotesTerm.functional`:**
   - Structural induction on the first derivation; each constructor's `arenaCell` equation fixes the node tag and child handles uniquely (same pattern as `RawTermDenotes.functional`, `LeapRefinement/Terms/Arena.lean:533`).
3. **`DenotesName.inj` (distinct interned handles denote distinct `Lean.Name`s):**
   - Given `NameKeysOK s.env`, `DenotesName s n₁ nm`, and `DenotesName s n₂ nm`, induction on `nm`: at `.anonymous`, `NameTablesOK` gives `internGet s.env .Root = ok (some n₁)` and `ok (some n₂)`, so `n₁ = n₂`; at `.str p str` / `.num p k`, IH gives `p₁ = p₂`, exact UTF-8 roundtrip (`strToUTF8?` injective on `Str`) gives the same `NameKey`, and `NameTablesOK` (`intern_name` invertibility, `Check/InternName.lean:92-93`) forces `n₁ = n₂`.
4. **`DenotesName.total_of_wf`, `DenotesLevel.total_of_wf`, `DenotesTerm.total_of_wf`:**
   - `DenotesName.total_of_wf`: strong induction on `n.val < arenaLen s.env.name_keys` using `NameKeysOK.{strParent, numParent, utf8}` (`Session/Core.lean:23-25`).
   - `DenotesLevel.total_of_wf`: strong induction on `l.val < arenaLen s.t.u.levels` using `LevelArenaWF.earlier`, `TermNamesIn.levels`, and `DenotesName.total_of_wf`.
   - `DenotesTerm.total_of_wf`: from `StoreOK.terms.decodes` (`Layered/Terms/Meta.lean:29`), obtain `RawTermDenotes (arenaCell s.t.scope.nodes) e raw`; structural induction on `RawTermDenotes` using `ArenasOK.levelsIn` (`:35`), `TermNamesIn.nodes`, `DenotesName.total_of_wf`, and `DenotesLevel.total_of_wf`.
5. **`Denotes.mono` (agreed interface with `stateful-layer-rep.md`):**
   - Comprises `DenotesName.mono`, `DenotesLevel.mono`, `DenotesTerm.mono`: assuming `ArenasExtend s₀ s` and `InMemoryArenaWF` on `s₀`/`s`, every `DenotesName`/`DenotesLevel`/`DenotesTerm` derivation at `s₀` lifts verbatim to `s` by structural induction using `ArenasExtend.cells`.
6. **`Denotes.restrict` (rollback/rewind reflection):**
   - Assuming `ArenasExtend s₀ s`, `RepPhysFailed s₀ rows₀`, and `RepPhysFailed s rows`:
     - For `n.val < arenaLen s₀.env.name_keys`, `DenotesName s n nm → DenotesName s₀ n nm` by `denotes_restrict` (`Session/Names.lean:37-43`).
     - For `l.val < arenaLen s₀.t.u.levels`, `DenotesLevel s l u → DenotesLevel s₀ l u` by `DenotesLevel.total_of_wf` at `s₀`, lifted to `s` by `DenotesLevel.mono`, and unified by `DenotesLevel.functional`!
     - For `e.val < arenaLen s₀.t.scope.nodes`, `DenotesTerm s e tm → DenotesTerm s₀ e tm` by the same 3-line argument (`DenotesTerm.total_of_wf` at `s₀` → `DenotesTerm.mono` → `DenotesTerm.functional`).
7. **Growth & rewind lemmas for `RepPhysFailed`:**
   - `TermsPhysOK.of_new` (`term.rs:136-138`): empty `Storage`, `[Zero]` in `Universes`, empty `instantiated` / `instance_params` / `instance_levels`.
   - `TermsPhysOK.of_freeze` (`term.rs:167-170`): `freeze` moves tail into base without changing `arenaVals` or `arenaCell`, preserving `StoreOK`, `LevelArenaWF`, `InstOK`, `TermNamesIn`, and `InputUnpacked`.
   - `TermsPhysOK.of_rewind` (`term.rs:174-184`, `parse/transaction.rs:572-573`): wraps `terms_rewind_restores` (`Layered/Check/Transaction.lean:190-201`), which from `StoreOK`/`LevelArenaWF` on `t₀` and `t` plus `TermsPrefix t₀ t` restores `StoreOK`, `LevelArenaWF`, `InstOK` (emptied `instantiated`), and `arenaVals` equality with `t₀`; `TermNamesIn` at `t'` follows immediately from `TermNamesIn` at `t₀` because `arenaVals` match and `env.rollback_transaction` restores `arenaLen ev'.names = arenaLen ev₀.names` (`env.rs:262-266`).
   - `NameKeysOK.of_intern` (`Session/Names.lean:52`) and `NameKeysOK.of_rollback` (wrapping `env_rollback_transaction` in `Layered/Check/EnvTransaction.lean`): preserve `NameKeysOK`, `EnvNamesIn`, and `NamesPrefix` on growth and exact `arenaVals` on rollback.
   - `Builders.phys_frame` (`parse.rs:465-485`): `str_name`/`num_name` preserve `RepPhysFailed`, `RepPhys`, and `ArenasExtend` (`TermNamesIn` and `EnvNamesIn` are monotone in `arenaLen names`); `level` (`parse.rs:473-478`) asserts `name < name_count()` on `Univ::Param` before calling `t.level`, giving `TermNamesIn.levels`; `node` (`parse.rs:480-485`) asserts `name < name_count()` on `Node::Const`/`Node::Proj` before calling `t.node`, giving `TermNamesIn.nodes`.

---

## 2. Exhaustive inventory of term-store operations called by `Engine`, `Checker`, and `Error::import`

Every mutating call to `term::Terms` reachable from `nbe.rs`, `nbe/diagnostic.rs`, `check.rs`, `parse/query.rs`, `builtins.rs`, `native.rs`, and `error.rs` at `f7b82d7bdb`:

| Operation | Call sites (`f7b82d7bdb`) | Arguments checked by Rust before mutation | Arguments **not** checked by Rust | Named Lean frame lemma (preserves `TermsPhysOK ∧ TermNamesIn ∧ TermsPrefix`) |
|---|---|---|---|---|
| `Terms::level` (`term.rs:230, 444`) | `Engine::export_level` (`nbe.rs:2385`), `Importer::level` (`error.rs:486`), `builtins.rs` | `Succ`/`Max`/`IMax` children checked by `verified_level_store::fits` (`verified_level_store.rs:23, 37`). | `Univ::Param(p)`: `p < env.names.len()` not checked. | `terms_level_phys_frame`: wraps `universes_level_spec` (`LeapRefinement/Levels/Store.lean`), `InstOK` monotone under level extension, plus `UnivNamesIn nLen node → TermNamesIn`. |
| `Terms::succ` / `max` / `imax` / `param_levels` / `subst_level` (`term.rs:233-245, 398, 449-483`) | `builtins.rs:189`, `inductive.rs`, `quotient.rs` | `fits` inside `intern` (`verified_level_store.rs:37`); `make_max`/`make_imax` index `source[a]`, `source[b]` (OOB panics). | `param_levels(ps)`: `p ∈ ps` not checked against `env.names.len()`. | `terms_level_ops_phys_frame`: wraps `make_max_spec`, `make_imax_spec`, `subst_level_spec` (`LeapRefinement/Levels/Store.lean`), plus `∀ p ∈ ps, p.val < nLen` for `param_levels`. |
| `Terms::node` (`term.rs:186`, `scope_backend.rs:438-480`) | `Engine::quote` (`nbe.rs:5526-5561`), `diagnostic_expr` (`nbe/diagnostic.rs:147`), `diagnostic_term` (`:179`), `Checker::local` (`check.rs:253`), `Checker::bind` (`:297, 311`), `Importer::expr` (`error.rs:520`) | `Expr` children checked by `children_before` (`scope_backend.rs:442`) and `meta[*e]` (`:369`); `Level` children checked by `levels_before` (`:475`). `Node::Free(v)` routes to `free_variable` (`:439-440`). | `Node::Const(n, _)` and `Node::Proj(n, _, _)`: `n < env.names.len()` not checked. | `terms_node_phys_frame`: wraps `terms_node_store_ok` (`Layered/Terms/Abstract.lean:18`), `InstOK` monotone under node extension (keeps `u` and `instantiated`), plus `NodeNamesIn nLen node → TermNamesIn`. |
| `Terms::constant` (`term.rs:261`) | `Engine::quote` (`nbe.rs:5568`), `Checker::named_const` (`check.rs:474`) | Calls `Terms::node(Node::Const(n, us))`: `us` levels checked by `levels_before` (`scope_backend.rs:475`). | `n < env.names.len()` not checked. | `terms_constant_phys_frame`: wraps `constant_store_ok` (`Layered/Terms/StoreBuilders.lean:73`) + `n.val < nLen → TermNamesIn`. |
| `Terms::app`, `Terms::apps` (`term.rs:250-258`) | `Engine::quote` (`nbe.rs:5575`), `diagnostic_term` (`nbe/diagnostic.rs:175`), `builtins.rs`, `inductive.rs` | Calls `Terms::node(Node::App(..))`: `f`, `a` checked by `children_before`. | None (no new `Name` handles). | `terms_app_phys_frame`, `terms_apps_phys_frame`: wrap `app_store_ok`, `apps_store_ok` (`Layered/Terms/StoreBuilders.lean:17, 61`); `TermNamesIn` preserved unconditionally. |
| `Terms::abstract_free` (`term.rs:281-283`) | `Checker::bind` (`check.rs:309`) | Indexes `self.meta[e]` (`term.rs:281`), then `Storage::close` (`scope_backend.rs:349`) calls `Storage::node` on existing subterms. | None (copies existing `Name` handles from `t.nodes`). | `terms_abstract_free_phys_frame`: wraps `abstract_free_ok` (`Layered/Terms/Abstract.lean:47`); `TermNamesIn` preserved unconditionally because `close` never invents `Const`/`Proj` names. |
| `Terms::abstract_range` (`term.rs:287-330`) | `Checker::bind` (`check.rs:289, 293`) | Indexes `t.meta[e]` and `t.nodes[e]` (`:295, 301`); builds via `t.node`. | None (copies existing `Name` handles from `t.nodes`). | `terms_abstract_range_phys_frame`: wraps `abstract_range_ok` (`Layered/Terms/AbstractRange.lean:391`); `TermNamesIn` preserved unconditionally. |
| `Terms::subst_at`, `Terms::subst_many` (`term.rs:272-277`, `scope_backend.rs:328-348`) | `diagnostic_expr` (`nbe/diagnostic.rs:165`), `Checker::telescope` (`check.rs:331, 338`), `parse/query.rs:115, 122-123, 132` | Indexes `meta[e]` (`scope_backend.rs:339`); `subst_at` / `single` checks via `Storage::node`. | **`values` in `subst_many`:** `set_arguments` (`:328-334`) copies `values` into `self.values` **without** checking that every `v ∈ values` is `< nodes.len()`. | `terms_subst_many_phys_frame`: wraps `terms_subst_many_ok` (`Layered/Terms/Substitute.lean:290`), taking `∀ v ∈ values, v.val < arenaLen t.scope.nodes` (gives `ValuesOK` and `List.Forall₂ RawTermDenotes` via `StoreOK.terms.decodes`); `TermNamesIn` preserved unconditionally. |
| `Terms::instantiate_levels` (`term.rs:331-397`) | `diagnostic_expr` (`nbe/diagnostic.rs:163`), `inductive.rs`, `quotient.rs:278` | Indexes `self.meta[e]` (`:380`), `self.nodes[e]` (`:345`); checks `ps.len() == us.len()` in `subst_level` (`:480`). | **`us` in `instantiate_levels`:** stored into `self.instance_levels` (`:391`) without checking unused slots. | `terms_instantiate_levels_phys_frame`: wraps `instantiate_levels_ok` (`Layered/Check/Instantiate.lean:1080`), taking `∀ l ∈ us, l.val < arenaLen t.u.levels` (under `LevelArenaWF`, yields `vals` with `List.Forall₂ LvlEval`); `TermNamesIn` preserved unconditionally (copies existing `Name`s from `t.nodes` and `t.u.levels`). |

Notice that **every single term-store operation above already has its `StoreOK`/`LevelArenaWF`/`InstOK` preservation theorem proved on trunk `4a07cef17c`**. The only new lemmas needed at the `Terms` layer in Milestone 2 are the short `TermNamesIn` corollaries for each row above (~150–250 lines total).

---

## 3. Paper proof of the pure physical `Engine` and `Checker` frame lemma

### 3.1 Exact Lean statement (zero `EnvOK`, zero `StoreInv`, zero `Context` resolution semantics)

```lean
/-- Purely syntactic bounds on `nbe::Store`: every `Val::Str(e)` holds an in-range node handle,
and every `Name` handle inside `s.u.levels`, `s.vals`, and `s.neus` is interned in `names`.
No semantic `StoreInv` and no `EnvOK`. -/
structure StorePhysOK (s : nbe.Store) (nodes : verified_arena.Arena expr_ast.Node)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  strIn    : ∀ i slot e, s.vals.val[i]? = some slot → slot.val = .Str e → e.val < arenaLen nodes
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ i slot, s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True
  -- (`neus` stores only indices into `vals` and `Head`s already pushed via `vals`, so `valNames`
  -- covers neutral heads; `substs.params` are only read for parameter matching in `instantiate_levels`
  -- and never written into `Univ::Param`.)

/-- Every resolved `Option Name` inside a `synthetic::Context` is interned in `names`. -/
def ContextNamesIn (ctx : synthetic.Context)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ o ∈ ctx.names.val, ∀ n, o = some n → n.val < arenaLen names) ∧
  (∀ n, ctx.known.nat = some n → n.val < arenaLen names) ∧
  -- ... and likewise for the other 13 `Option U32` fields of `ctx.known` (`nbe.rs:810-825`).

/-- Every local declaration registered on `Engine.locals` holds in-range expression handles. -/
def LocalsIn (locals : alloc.vec.Vec (U32 × Option U32))
    (nodes : verified_arena.Arena expr_ast.Node) : Prop :=
  ∀ p ∈ locals.val, p.1.val < arenaLen nodes ∧ ∀ v, p.2 = some v → v.val < arenaLen nodes

/-- Pure physical invariant of an `nbe::Engine`.
Takes NO premise on `EnvOK`, `StoreInv`, `CachedContextOK`, or `World`. -/
structure EnginePhysOK (en : nbe.Engine) : Prop where
  terms    : TermsPhysOK en.t
  tNames   : TermNamesIn en.t en.env.names
  store    : StorePhysOK en.s en.t.scope.nodes en.env.names
  envNames : EnvNamesIn en.env
  ctxNames : ContextNamesIn en.context en.env.names
  params   : ∀ p ∈ en.params.val, p.val < arenaLen en.env.names
  locals   : LocalsIn en.locals en.t.scope.nodes
  frozen   : en.nodes.val <+: arenaVals en.t.scope.nodes ∧
             en.«meta».val <+: arenaVals en.t.scope.«meta»

/-- Every `Name` inside a `PendingDiagnostic` is interned in `names`, and every `Source`/`Mismatch`
expression handle is `< arenaLen nodes`. -/
def FailurePhysOK (f : nbe.Failure) (nodes : verified_arena.Arena expr_ast.Node)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match f with
  | .Error _ => True
  | .Diagnostic pd =>
      match pd.kind with
      | .Mismatch m => m.e.val < arenaLen nodes ∧ m.a.val < arenaLen nodes
      | .FunExpected de _ | .TypeExpected de | .InvalidProj de _ | .AppTypeMismatch de _ _ =>
          match de with
          | .Source _ e => e.val < arenaLen nodes
          | .Projection _ n _ => n.val < arenaLen names
          | _ => True
      | .LetTypeMismatch binder _ _ => binder.val < arenaLen nodes
      | .ExprTypeMismatch _ _ => True
```

**Main theorem (`engine_phys_frame`, stated for every `Engine` entry point and every outcome `r`):**

```lean
/-- For every `op` among `check_decl_type`, `check_decl_value`, `eval_term`, `infer_term`,
`level_of_sort`, `is_sort_zero`, `weak_head`, `types_agree`, `read_back`, and for EVERY
panic-free outcome `r` (`Ok _` OR `Err _`): -/
theorem engine_phys_frame {en en' : nbe.Engine} {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    (h : op en args = ok (r, en')) (hok : EnginePhysOK en) (hargs : ArgsIn en args) :
    EnginePhysOK en' ∧ TermsPrefix en.t en'.t ∧
    (∀ e, r = .Ok e → OutHandleIn en' e)
```
where `ArgsIn en args` says only that any `Expr` argument (`ty`, `value`, `e`) has `e.val < arenaLen en.t.scope.nodes` (nothing about `V` handles, `EnvOK`, or `StoreInv`), and `OutHandleIn` says that `read_back` returning `Ok e` gives `e.val < arenaLen en'.t.scope.nodes` and `export_level` returning `l` gives `l.val < arenaLen en'.t.u.levels`.

**Corollary for `Checker` (`checker_phys_frame`):** for every method of `check::Checker` (`new`, `with_safety`, `continuing`, `local`, `bind`, `telescope`, `infer_sort`, `ensure_sort`, `pi`, `is_prop`, `infer`, `whnf`, `reduce`, `certify`, `defeq`, `named_const`, `into_parts`) and every outcome (`Ok` or `Err`), `EnginePhysOK ck.en` is preserved together with `TermsPrefix ck.en.t ck'.en.t` (and `OutHandleIn` on `Ok`).

### 3.2 Proof structure (five sequential steps, down to named lemmas)

#### Step 1 — Core evaluator (`Proof.Core.functions`): `t` unchanged, `StorePhysOK` & `FailurePhysOK` preserved
- **`evaluator_keeps_terms`** (`Layered/Nbe/Physical/EngineTermsFrame.lean:672`, *already proved on trunk `4a07cef17c`*): for every function in `Proof.Core.functions`, `out.t = en.t` unconditionally on both `Ok` and `Err`. Hence `TermsPhysOK`, `TermNamesIn`, `TermsPrefix`, `LocalsIn`, and `frozen` are preserved trivially with zero premises.
- **`storePhysOK_of_default` & `storePhysOK_of_resets`:** `Store::default()` has `vals = [Unused]` and `u.levels = [Zero]`, so `StorePhysOK` holds trivially; `clear`, `release_values`, `reset_keeping_verdicts`, `with_verdicts`, and `for_context` either keep `vals`/`u.levels` or reset them to default, preserving `StorePhysOK`.
- **`evaluator_storePhysOK`:** by `Proof.Core.induct` (same mutual fixpoint induction as `EngineTermsFrame.lean:673`), every `Proof.Core` step preserves `StorePhysOK en.s en.t.scope.nodes en.env.names` and produces `FailurePhysOK` on `Err`:
  - `Val::Str(e)` is pushed only at `nbe.rs:2554` when evaluating `Node::Str(_)` at `e`, where `e` was just indexed in `en.view().node(e)`, so `e.val < arenaLen en.t.scope.nodes`.
  - `s.u.levels` is written only by `import_level` (`nbe.rs:2361-2368`, copying `Univ::Param(p)` from `en.t.u.levels`, in range by `TermNamesIn.levels`) and by `s.u.succ`/`max`/`imax`/`subst_level` (which copy `Univ::Param` from `s.u.levels`, in range by `StorePhysOK.lvlNames`).
  - `Head::Const(n, ..)` is pushed only via `en.constant(n, ..)` (`nbe.rs:1705, 2655, 3824`), where `n` comes from either `Node::Const(n, _)` in `en.t.nodes` (`TermNamesIn.nodes`), a row of `en.env.decls` (`EnvNamesIn`, e.g., constructor/recursor/inductive names), `en.known` (`ContextNamesIn`), or `synthetic::require` → `en.env.decls` (`EnvNamesIn`).
  - `Head::Proj(n, ..)` is pushed only via `en.neutral_proj` (`nbe.rs:1777`), where `n` comes from `Node::Proj(n, ..)` in `en.t.nodes` (`TermNamesIn.nodes`) or an existing `Head::Proj` (`StorePhysOK.valNames`).
  - `Failure::Diagnostic` payloads (`DiagnosticExpr::Source(_, e)`, `DiagnosticExpr::Projection(_, n, _)`, `Mismatch`, `LetTypeMismatch`) store only `Expr` handles read from `en.t.nodes` / input args (in range) and `Name` handles read from `Node::Proj` in `en.t.nodes` (`TermNamesIn.nodes`), giving `FailurePhysOK`.

#### Step 2 — `Engine::export_level` (`nbe.rs:2377-2386`)
- **`export_level_phys_frame`** (extends `export_level_frame`, `Layered/Check/Checker.lean:65`): by `partial_induct nbe.Engine.export_level`:
  - Each case reads `u = self.s.u.levels[l]`:
    - `Zero`: calls `terms_level_phys_frame` with `UnivNamesIn _ .Zero = True`.
    - `Param p`: `StorePhysOK.lvlNames` gives `p.val < arenaLen self.env.names`; `terms_level_phys_frame` preserves `TermsPhysOK`, `TermNamesIn`, `TermsPrefix` and returns `l' < arenaLen out.t.u.levels`.
    - `Succ a`, `Max a b`, `IMax a b`: recursive calls preserve `EnginePhysOK` and `TermsPrefix` (note: `StorePhysOK`, `LocalsIn`, and `frozen` are monotone under `TermsPrefix` because `en.t.scope.nodes` is untouched and `en.t.u.levels` only grows!); then `terms_level_phys_frame` interns the compound level.

#### Step 3 — `Engine::quote` and `Engine::quote_body` (`nbe.rs:5521-5589`)
- **`quote_phys_frame`** (by `partial_induct` on the `Proof.Quote` mutual block `{quote, quote.closure, quote_body, quote_loop}`):
  - `Val::Unused`: returns `Err` with `en` unchanged.
  - `Val::Sort(l)`: `export_level_phys_frame` + `terms_node_phys_frame` (`NodeNamesIn _ (.Sort _) = True`).
  - `Val::Nat(i)`: `terms_node_phys_frame` (`NodeNamesIn _ (.Nat _) = True`).
  - `Val::Str(e)`: returns `Ok e` with `en` unchanged; **`StorePhysOK.strIn` gives `e.val < arenaLen en.t.scope.nodes`** (Finding F2!).
  - `Val::Lam` / `Pi` / `LamType`: `lam_domain` (`Proof.Core`, Step 1: `t` unchanged, `StorePhysOK` kept) → `quote(dom)` (IH) → `fresh` (`Proof.Core`, Step 1) → `quote_body` (calls `apply`/`instantiate` in `Proof.Core` + `quote`, IH) → on `Err`, `binder_failure` only pushes to `PendingDiagnostic.binders` (never mutates `t`, preserves `FailurePhysOK`); on `Ok`, `terms_node_phys_frame` for `Lam`/`Pi` (no new names).
  - `Val::Neutral(h, sp)`:
    - `Head::Var`: `terms_node_phys_frame` for `Bound`.
    - `Head::Local`: `terms_node_phys_frame` for `Free`.
    - `Head::Proj(n, i, s)`: IH on `s` + `terms_node_phys_frame` for `Proj(n, i, se)`, using **`StorePhysOK.valNames`** for `n.val < arenaLen en.env.names` (Finding F3!).
    - `Head::Const(n, l, _)`: loop of `export_level_phys_frame` + `terms_constant_phys_frame`, using **`StorePhysOK.valNames`** for `n.val < arenaLen en.env.names` (Finding F3!).
    - Spine loop (`nbe.rs:5571-5576`): each iteration runs IH on `a` (preserving `EnginePhysOK` and returning `a' < arenaLen t.scope.nodes`) then `terms_app_phys_frame` (no new names).
  - Concludes: on **both** `Ok e` and `Err f`, `EnginePhysOK en' ∧ TermsPrefix en.t en'.t`; on `Ok e`, `e.val < arenaLen en'.t.scope.nodes`; on `Err f`, `FailurePhysOK f en'.t.scope.nodes en'.env.names`.

#### Step 4 — `nbe::diagnostic` (`nbe/diagnostic.rs:130-353`)
- **`diagnostic_expr_phys_frame`** (`nbe/diagnostic.rs:130-166`, assuming `EnginePhysOK en` and `e.val < arenaLen en.t.scope.nodes`):
  1. `exact_vars(e)` (`:132`): reads `en.t`, mutates only `en.s.exact_vars`, leaves `en.t`, `s.vals`, `s.u.levels` unchanged.
  2. Loop (`:139-150`): each iteration calls either `quote(value)` (Step 3: preserves `EnginePhysOK ∧ TermsPrefix`, returns `term < arenaLen t.scope.nodes`) or `t.node(Sort 0)` (`terms_node_phys_frame`, returns `< arenaLen t.scope.nodes`). Thus every `v ∈ values` satisfies `v.val < arenaLen t.scope.nodes`!
  3. Optional universe substitution (`:152-164`): exports each level via `export_level_phys_frame` (each resulting `l < arenaLen t.u.levels`), then calls `terms_instantiate_levels_phys_frame` (Step 2 + §2: preserves `TermsPhysOK`, `TermNamesIn`, `TermsPrefix`, returns `e' < arenaLen t.scope.nodes`).
  4. `engine.t.subst_many(e', &values)` (`:165`): all elements of `values` are `< arenaLen t.scope.nodes`, so `terms_subst_many_phys_frame` (§2) preserves `StoreOK` (including `ValuesOK` and `BlockOK`!), `LevelArenaWF`, `InstOK`, `TermNamesIn`, and `TermsPrefix`.
- **`diagnostic_term_phys_frame`** (`:168-182`): dispatches to `quote_phys_frame`, `diagnostic_expr_phys_frame`, `terms_app_phys_frame`, and `terms_node_phys_frame` (on `Projection(_, name, _)`, `FailurePhysOK` gives `name.val < arenaLen en.env.names`).
- **`build_diagnostic_phys_frame`** (`:184-282`): every arm calls only `quote_phys_frame`, `diagnostic_term_phys_frame`, `diagnostic_expr_phys_frame`, `ty_value` (Step 1), and `Node::App` projection (`:192-197`, reading `en.t.nodes` — children of an in-range node are in range by `StoreOK.terms.decodes`).
- **`exception_phys_frame`** (`:285-334`): by `partial_induct` on the outer `loop`:
  - `Failure::Error`: returns immediately (`en` unchanged).
  - `Failure::Diagnostic`: `restore_diagnostic_state` writes only `d`, `depth`, `eager`, `probe`, `aborted` (never `t`, `s`, `env`, `locals`); `build_diagnostic_phys_frame` + inner `pending.binders` loop calling `quote_phys_frame` on each `domain` preserves `EnginePhysOK ∧ TermsPrefix ∧ FailurePhysOK` on every iteration and exit.
- **`verdict_phys_frame`** (`:336-352`):
  - `Ok value` → `en` unchanged.
  - `Err failure` with `engine.wanted().is_some()` → `en` unchanged.
  - Otherwise → `exception_phys_frame` followed by `error.attach(&engine.t, engine.env)` (`error.rs:240-298, 347`, which takes `&Terms` immutably and does not modify `engine.t`).
  - Concludes `EnginePhysOK en' ∧ TermsPrefix en.t en'.t` on **every** outcome.

#### Step 5 — Top-level `Engine`, `Checker`, and `Error::import` corollaries
- **`engine_phys_frame`:** every entry point (`check_decl_type`, `check_decl_value`, `eval_term`, `infer_term`, `level_of_sort`, `is_sort_zero`, `weak_head`, `types_agree`, `read_back`) composes Step 1 (or Step 3 for `read_back`) with Step 4 (`verdict_phys_frame`).
- **`checker_phys_frame`:** every `Checker` method composes `engine_phys_frame`, `export_level_phys_frame` (`infer_sort`, `check.rs:352`), and the §2 lemmas for `local` (`t.node(Free)`, updating `LocalsIn`), `bind` (`abstract_range`, `abstract_free`, `t.node(Lam/Pi)`), `telescope` (`subst_many` with `values` all `< arenaLen nodes`), and `named_const` (`synthetic::require` → `env.get(n)?` gives `n.val < arenaLen env.names` by `EnvNamesIn`, then `terms_constant_phys_frame`).
- **Immediate Milestone 3 payoffs:**
  1. *Non-poisoning refused `query` (`parse/query.rs:55-79`):* after `flush()` succeeds, `Checker::new` starts from `Store::with_verdicts` (which has default `vals`/`u.levels`, so `StorePhysOK` holds trivially!), `answer` runs `checker_phys_frame` + `terms_subst_many_phys_frame` + `terms_abstract_range_phys_frame`, `native::authorized` builds a fresh default-store `Engine` and calls `engine_phys_frame`, and `ck.into_parts()` returns `t'` satisfying `TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧ TermsPrefix s.t t'` on **both `Ok` and `Err`** — preserving full `Rep s' k` (including all term-store caches) after a refused query without rewinding!
  2. *Poisoning refused `declare(Inductive)` / `declare(Quotient)` / Finding C:* on `Err`, `ck.into_parts()` yields `TermsPhysOK t' ∧ TermNamesIn t' s.env.names ∧ TermsPrefix s.t t'` directly, discharging `RepFailed` without any `Err`-path checker frame, `EnvOK`, or `StoreInv`.
- **`error_import_phys_frame`** (`error.rs:366-386`, called at `parse.rs:1844` on a failing batch): `Importer::level` (`error.rs:461-490`) and `Importer::expr` (`:491-525`) traverse `storage.terms` (post-order) and call only `target.u.level` (`terms_level_phys_frame`) and `target.node` (`terms_node_phys_frame`). Given `TermNamesIn storage.terms s.env.names` (captured by `Error::attach` from a worker whose fork satisfied `EnginePhysOK` — see §4), `Error::import` preserves `TermsPhysOK s.t ∧ TermNamesIn s.t s.env.names ∧ TermsPrefix`.

---

## 4. Worker forks (`Terms::fork_leased` and `base_len > 0`)

**Does `engine_phys_frame` hold on a worker's fork (`base_len > 0`)?** **Yes, verbatim.**
- In `Terms::fork_leased` (`term.rs:140-151`) and `Storage::fork_leased` (`scope_backend.rs:503-519`), the fork shares the frozen base of `nodes`, `meta`, `hints`, and `u.{levels, map}`, clears `subst_cache`/`abstract_cache`/`block_cache`/`values`/`instantiated`/`instance_params`/`instance_levels`, forks `free_names`, and sets `base_len := self.nodes.len()`.
- None of `StoreOK`, `LevelArenaWF`, `InstOK`, `TermNamesIn`, or any §2 frame lemma depends on `base_len = 0`: `Storage::node` (`scope_backend.rs:451-455`) uses `base_len` only to choose `include_base` in `find_hinted`, and every hint hit is still validated by `matches_hint` (`verified_node_eq::same`, `:403-408`). Likewise, `EnginePhysOK.frozen` (`en.nodes <+: arenaVals en.t.scope.nodes`) holds immediately on a worker's `Engine::new` because `Terms::freeze` precedes `fork_leased` (`parse.rs:1992, 2076`).
- **Exact role of worker forks in Milestone 4:**
  - On an **accepted** batch, every worker's private `Terms` fork is dropped before `t.retire(lease)` (`parse.rs:1814`), so `Input.t` is untouched (only frozen and unleased).
  - On a **refused** batch, the failing worker calls `Error::attach(&engine.t, engine.env)` (`nbe/diagnostic.rs:349`) on its private fork, and `settle_batch` imports that error's `storage.terms` into `Input.t` via `err.import(&mut self.t)` (`parse.rs:1844`). Running `engine_phys_frame` on the worker's fork gives `TermsPhysOK ∧ TermNamesIn` at `Error::attach`, which gives `TermNamesIn storage.terms env.names`, which feeds `error_import_phys_frame` (§3.2 Step 5) to establish `RepPhysFailed` on `Input.t` after `err.import`.
