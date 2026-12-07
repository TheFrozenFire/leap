# Stateful layer: the field table

This is the table of milestone 2 of the [stateful layer plan](stateful-layer-plan.md): every field of the kernel's input state against every entry point in scope. It is the test that the simulation relation `Rep` is complete: a field without a row, or a cell without a source line, means the relation is not yet fixed. Rust references are to `kernel/src` at `f7b82d7bdb`. A cell was filled by finding every write to the field (assignments, mutating method calls, `&mut` borrows, `mem::take`) and reading the enclosing function; cells marked `?` are not yet read and are listed at the end of their section.

## Conventions

**Entry points (columns).**

| Column | Entry point | Rust |
|---|---|---|
| New | a fresh input | `Input::new`, `parse.rs:387-429` |
| Bld | the builders | `str_name`, `num_name`, `level`, `node`, `parse.rs:465-485` |
| Ins | inspections and view-naming queries | `get_decl`, `get_level`, `get_node`, `name_key`, `name_text`, `name_count`, `term_counts`, `count`; `display_name`, `declaration_name`, `visible_constant`, `declared`, `parse/views.rs` |
| Dc | declare of a safe constant, deferred | `declare` → `declaration` → `install`, `declaration.rs:223-245`, `parse.rs:1121-1215` |
| Df | declare checked at once without the engine's package store: a flagged constant, mutual definitions | `install` with `uninterpreted`, `parse.rs:1190-1196`; `mutual_definitions`, `:1220-1245` |
| Dq | declare of a quotient member | `quotient::declare` under `finish_package`, `declaration.rs:296-300`, `quotient.rs` |
| Di | declare of an inductive block | `inductive::add_typed` under `finish_package`, `declaration.rs:292-295`, `inductive.rs:678-764` |
| Id | declare that finds an identical redeclaration | `identical_redeclaration`, `declaration.rs:258`, `declaration/identical.rs` |
| Fl | flush | `parse.rs:1960-1964`: `submit`, `finish`, `clique_complete` |
| Qu | a query | `whnf_under`, `infer_under`, `is_def_eq_under`, `parse/query.rs:29-78`; flushes first (`:56`) |
| Cp | checkpoint | `parse/transaction.rs:495-520`; flushes first |
| Cm | commit | `parse/transaction.rs:533-557`; flushes first |
| Rb | rollback | `parse/transaction.rs:565-596` |
| Rl | releases | `release_checking_memory`, `parse.rs:1879-1890`; `take_large_checking_release`, `:1873-1875` |

The export reader (`read`, `read_and_check`, `parse.rs:541-552`), the trusted reader and the module entry points are not columns. Fields that only they write are marked so; they join the table with import.

**Cells.** `–` the call does not write the field. `grows` an append that keeps every earlier element. `restored` set to the value at the mark. `cleared` emptied or invalidated. `set: …` any other write, with the clause of `Rep` it falls under. A trailing `r` means the call reads the field, which is what makes its clause necessary at entry. Where a refused call differs, the value after a slash is what `RepFailed` needs. `[S1]` to `[S5]` mark a cell that changes if that simplification of the plan's section 2 lands, with the value after the arrow.

## 1. `parse::Input` (`parse.rs:219-292`, 46 fields)

### 1.1 Logical content

| Field | New | Bld | Ins | Dc | Df | Dq | Di | Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `t` | set: empty arenas with the root cells | grows (`level`, `node`) | r | grows r | grows r | grows r | grows r | r | grows (a failing job's error imports terms, `parse.rs:1844`) r | grows r | set: frozen, same cells | – | restored: rewound to the mark's counts, caches released | – | `parse.rs:477,484`; `quotient.rs:222,233`; `inductive.rs` `mem::take(&mut input.t)` at every checker construction and `into_parts` at every return; `parse/transaction.rs:502,572-573` |
| `env` | set: no rows, root name | grows (`str_name`, `num_name`: names only) | r | grows: one row r | grows: one row per member r | grows: one row r | grows: the block's rows; auxiliary rows saved and restored on the nested route r / debris rows | r | – r | – r | set: journals opened | set: journals committed | restored: rows and name tables to the mark | – | `parse.rs:1193,1208,1241`; `quotient.rs:69`; `inductive.rs:3095,3157-3200`; `env.rs:231,245,252,655-672,717-721` |
| `count` | set: 0 | – | r | set: +1 | set: +1 per row | set: +1 | set: +1 | – | – | – | – r | – | restored | – | `parse.rs:994,1194,1213,1242`; `parse/transaction.rs:588` |
| `views` | set: no module | – | r; `declaration_name` may mint a copy inside a view | r; registers the names inside a module | same | same | same | r | – | – | set: journals opened | set: journals committed | restored | – | `declaration.rs:242`; `parse/views.rs`; `parse/transaction.rs:507,548,590` |
| `clique` | set: none | – | – | – | – | – | – | – | r (`clique_complete`) | – | – | – | cleared | – | reader only: `parse.rs:1071,1105`; `parse/transaction.rs:592` |
| `string_package` | set: false | – | – | set: true once the canonical String package is found, by the literal check r | same | – | same | – | – | set: true, by the same check on the query's terms (`parse/query.rs:58-63`) r | – r | cleared when the commit closes a module | restored | – | `parse.rs:1737,1761`; `parse/transaction.rs:589` |
| `root`, `root_view` | set at construction | – | r | r | r | r | r | – | – | – | – | r | – | – | `parse.rs:357`; `parse/views.rs:636` (entering a root view, not a column) |

With no module open, `views` is idle and the `views` cells of the declare columns are `–`; that is the clause `ViewsIdle` of `Rep` for the session milestones.

### 1.2 Reader index maps

| Field | New | Bld..Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|
| `names`, `levels`, `exprs` | set: empty | – | set: journal opened | set: journal committed | restored | – | reader only for entries: `parse.rs:847,874,918,923,557-559`; `parse/transaction.rs:504-506,544-546,576-578` |

No entry point in scope reads these maps. Their clause in `Rep` is that they are empty with as many open journals as there are marks, until the export reader is in scope.

### 1.3 Job machinery

| Field | New | Bld | Ins | Dc | Df, Dq, Di, Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `threads` | set | – | – | – | – | r | r | r | r | – | – | none after construction |
| `jobs` | set: empty | – | – | grows: one job with the context captured before the row is inserted; `[S1]` cleared when it reaches `BATCH` → no such case | – | cleared: taken by `submit_jobs` r | cleared (flush) | cleared (flush) | cleared (flush) | cleared | r | `parse.rs:1209,1996`; `parse/transaction.rs:568` |
| `defer_submit`, `recording_deps` | set: false | – | – | r | – | – | – | – | – | – | – | reader only: `parse.rs:580-581,603-604` |
| `dep_graph` | set: empty | – | – | – (written only when `recording_deps`) | – | cleared: taken by `submit_jobs` | same | same | same | – | – | `parse.rs:606,1997`; reader for entries |
| `pending`, `pending_batch` | set: empty, none | – | – | `[S1]` set: a batch in flight when the queue reaches `BATCH` → – | – | set by `submit_jobs`, cleared by `settle_batch` before return r | same (flush) | same | same | cleared: the batch is joined first (`finish`, `:567`) r | r | `parse.rs:1806,1811,2062-2063` |
| `large_checking_release` | set: false | – | – | `[S1]` may be set when a batch settles → – | – | set: or-ed with the workers' flag | same | same | same | set: same, by the join | cleared: taken (`take_large_checking_release`) | `parse.rs:1816,1867,1874,2127` |
| `stores` | set: empty | – | – | `[S1]` grows when a batch settles → – | – | set: stores popped for the workers and pushed back at settle; clause `StorePoolEntryOK` `[S4]` two branches → one r | same (flush); then r: the verdicts of pooled stores under an equal key seed the query's own store, which is dropped at return (`parse.rs:1900-1913`, `parse/query.rs:64-78`) | same | same | cleared | set: values released, verdicts kept (`release_checking_memory`) | `parse.rs:1818,1860,1894,2129`; `parse/transaction.rs:600` |

### 1.4 Caches of the logical content

| Field | New | Bld | Ins | Dc | Df | Dq | Di | Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `checks` | set: empty store | – | – | – | – | set: reset at exit keeping the verdict map (`finish_package`); the member's own check runs on a default store at the live context and does not use this field (`quotient.rs:222-234`) | set: values across the block's stages, reset at exit keeping the verdict map; clause: verdict receipts `[S3]` → the field holds verdicts only r / anything | – | – | – | – | – | cleared: a default store | – | `parse.rs:992,1937,1954`; `inductive.rs:1909,3099` and every `into_parts`; `parse/transaction.rs:601,609` |
| `base_verdicts` | set: empty, or the frozen base's at thaw | – | – | – | – | – | r (`package_store`) | – | r (`pooled_store`) | r (`pooled_verdicts`) | – | – | – r | – | none after construction |
| `context`, `generations` | set: a context of generation 0 | – | – | set by a capture when the spellings changed: new context, `generations + 1`; clause: the context resolves the spellings as the rows do `[S2]` → set eagerly at the seven invalidation sites r | same r | – (a quotient member is checked at the live context, `quotient.rs:222-234`) | same, once per stage r | – | r (each job carries its own context) | – (a query runs at the live context and captures nothing, `parse/query.rs:67`) | – | – | – (the next capture renews it, see `context_reset`) | – | `parse/views.rs:813-814` |
| `context_source` | set | – | – | set by a capture `[S2]` → field removed r | same | – | same | – | – | – | – | – | – | – | `parse/views.rs:816` |
| `context_reset` | set: false | – | – | cleared by a capture `[S2]` → field removed r | same | – | same | – | – | – | – | – | set: true | – | `parse/views.rs:606,817`; `parse/transaction.rs:602,610` |
| `dependencies`, `dependency_undo` | set: empty | – | – | grows: marks for the nodes of the type and value found declared; the undo list records each mark set inside a transaction; clause: a mark is the declared-ness of a node's constants r | same r | – (a quotient member is tested for closedness only, `quotient.rs:45`) | same, at the final validation of every installed row (`inductive.rs:988-991`) r | – | – | grows only through the string-literal check (`parse.rs:1756`) r | – r (lengths saved) | cleared with `string_package` when the commit closes a module; the undo list is cleared when the outermost transaction closes | restored: marks set since the mark undone, then truncated | – | `parse.rs:1583-1608,1729-1730,1735`; `parse/transaction.rs:553,579-585` |
| `dep_todo` | set: empty | – | – | scratch: empty at exit | same | – | same | – | – | scratch, as for `dependencies` | – | – | – | – | `parse.rs:1539,1543,1570,1574` |
| `level_param_ids`, `param_mask_table`, `param_mask_ids`, `param_todo`, `param_marked` | set: empty | – | – | scratch of the universe-scope check: reset or emptied at each use | same | – | – (a block does not run the universe-scope check: no call in `inductive.rs`) | – | – | – | – | – | – | – | `parse.rs:1260,1275-1276,1286-1334` |
| `level_masks`, `expr_param_ok` | set: empty | – | – | grows: memo of the universe-scope check for the current parameter list, reset when the list changes r | same r | – | – | – | – | – | – | – | cleared | – | `parse.rs:1300,1304,1315,1340`; `parse/transaction.rs:586-587` |
| `fingerprints` | set: empty | – | – | grows: the fingerprint of a theorem's value; clause: an entry is the fingerprint of the value it is stored for r | – | – | – | grows r | – | – | – | – | cleared | – | `declaration/identical.rs:346` and the inserts of `fingerprint_of` |

### 1.5 Transaction bookkeeping

| Field | New | Bld, Ins | Dc..Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|
| `transaction` | set: none | – | – | – | – | set: the new mark's identity; the old value is the mark's parent | set: the parent | set: the parent | – | `parse/transaction.rs:508,551,593` |
| `transaction_failed` | set: false | – | r / set: true | r / set: true; held true while workers are joined and restored (`parse.rs:1798-1800`, `1985-1987`, `2114-2116`) | r / set: true | r / set: true | r; set: false / set: true | set: false | r | `parse/transaction.rs:488,555,594` |

`dependency_undo` is in 1.4 with the marks it undoes.

### 1.6 What section 1 still owes

- A query builds its own store from `base_verdicts` and the pooled stores' verdicts and runs at the live context (`parse/query.rs:64-67`). Verdicts it establishes are dropped with that store. So a query's clause on the caches is a read of the verdict receipts and nothing else.
- The `Ins` column for `declaration_name` inside a view, which writes `views` (`parse/views.rs:694-760`); it is idle for the session milestones.
- The `r` marks were checked in a second pass against every function of `parse.rs`, `parse/views.rs`, `parse/query.rs`, `declaration.rs`, `declaration/identical.rs`, `inductive.rs` and `quotient.rs` that names a field. Reads made through a method of a contained type (`self.env.…`, `self.t.…`, `self.views.…`) are in the rows of that type, in sections 2 to 5.
- A quotient member captures no context and uses neither `checks` nor `base_verdicts`: both of its checks run on a default store at the live context (`quotient.rs:222-234`). So for a quotient member, as for a query, the cache clauses are not needed at entry.
- Sections 2 to 6 (the fields of `Environment`, `Terms` and its stores, `nbe::Store`, `ModuleViews`, and the job types) are the second reviewer's.
