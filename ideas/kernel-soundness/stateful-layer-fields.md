# Stateful layer: the field table

This is the table of milestone 2 of the [stateful layer plan](stateful-layer-plan.md): every field of the kernel's input state against every entry point in scope. It is the test that the simulation relation `Rep` is complete: a field without a row, or a cell without a source line, means the relation is not yet fixed. Rust references are to `kernel/src` at `f7b82d7bdb`. A cell was filled by finding every write to the field (assignments, mutating method calls, `&mut` borrows, `mem::take`) and reading the enclosing function.

**Status: co-signed by Fable and Astra** (against `kernel/src` at `f7b82d7bdb`, no `?` cells remaining).
- *Authorship & cross-check:* Fable wrote §§1, 7, 8 and cross-checked §§2–6; Astra wrote §§2–6 and cross-checked §§1, 7, 8.
- *Depth of cross-check:* every struct's field count was measured against its definition (46 + 149 + 9 = 204 fields across 17 structs) and every lifecycle/entry-point function each row rests on was read (`Input::new`, builders, inspections, `declare`/`install`/`mutual_definitions`, `identical_redeclaration`, `quotient`, `inductive`, `query`, `flush`/`submit_jobs`/`settle_batch`/`recheck`, `checkpoint`/`commit`/`rollback`, `release_checking_memory`, `Environment`, `Terms`/`Storage`/`Universes`, `nbe::Store` resets and worker post-job handling, `ModuleViews`/`OwnerMap`, `Checkpoint`/`CHECKPOINTS`). Individual line numbers in the `Write sites` column of §§2–6 were not all independently re-derived line by line during cross-check.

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
| `t` | set: empty `nodes`, `[Zero]` level | grows (`level`, `node`) | r | `[S1]` frozen on batch submit / grows on batch error import (`parse.rs:1844`) → – r (`[S5]` grows on reserved names via `builtins::validate`) | grows r | grows r | grows r | r | grows (a failing job's error imports terms, `parse.rs:1844`) r | grows r | set: frozen, same cells | – | restored: rewound to the mark's counts, caches released | – (decoded pages trimmed by `trim_decoded_pages`, `parse/pages.rs:43-46`; no-op under `InputUnpacked`) | `parse.rs:477,484,1844,1889`; `quotient.rs:222,233`; `inductive.rs` `mem::take(&mut input.t)` at every checker construction and `into_parts` at every return; `parse/transaction.rs:502,572-573` |
| `env` | set: no rows, root name | grows (`str_name`, `num_name`: names only) r (`level`, `node` check `name_count`, `parse.rs:475,482`) | r | grows: one row r | grows: one row per member r | grows: one row; `prerequisite` may intern `Quot`/`Quot.mk`/`Eq` into name tables even on `Err` (`quotient.rs:51-59,246`) r | grows: the block's rows; auxiliary rows saved and restored on the nested route r / debris rows | r | – r | – r | set: journals opened | set: journals committed | restored: rows and name tables to the mark | – (decoded pages trimmed by `trim_pass`, `env.rs:293-299`; no-op under `InputUnpacked`) | `parse.rs:1193,1208,1241,1889`; `quotient.rs:69,246`; `inductive.rs:3095,3157-3200`; `env.rs:231,245,252,655-672,717-721` |
| `count` | set: 0 | – | r | set: +1 | set: +1 per row | set: +1 | set: +1 | – | – | – | – r | – | restored | – | `parse.rs:994,1194,1213,1242`; `parse/transaction.rs:588` |
| `views` | set: no module | – | r; `declaration_name` may mint a copy inside a view | r; registers the names inside a module | same | same | same | r | – | r (`check_string_literals` → `spelling`, `parse.rs:1741,1757`) | set: journals opened | set: journals committed | restored | – | `declaration.rs:242`; `parse/views.rs`; `parse/transaction.rs:507,548,590` |
| `clique` | set: none | – | – | – | – | – | – | – | r (`clique_complete`) | r (flush) | r (flush) | r (flush) | cleared | – | reader only: `parse.rs:1071,1105`; `parse/transaction.rs:592` |
| `string_package` | set: false | – | – | set: true once the canonical String package is found, by the literal check r | same | – | same | – | – | set: true, by the same check on the query's terms (`parse/query.rs:58-63`) r | – r | cleared when the commit closes a module | restored | – | `parse.rs:1737,1761`; `parse/transaction.rs:589` |
| `root`, `root_view` | set at construction | – | r | r | r | r | r | r (`declare` checks `is_root`, `declaration.rs:228`) | – | – | – | r | – | – | `parse.rs:357,426-427`; `parse/views.rs:636` (entering a root view, not a column) |

With no module open, `views` is idle and the `views` cells of the declare columns are `–`; that is the clause `ViewsIdle` of `Rep` for the session milestones.

### 1.2 Reader index maps

| Field | New | Bld..Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|
| `names`, `levels`, `exprs` | `names`, `levels`: `{(Small(0) ↦ 0)}`; `exprs`: empty (`parse.rs:391-393`) | – | set: journal opened | set: journal committed | restored | – | reader only for entries: `parse.rs:391-393,847,874,918,923,557-559`; `parse/transaction.rs:504-506,544-546,576-578` |

No entry point in scope reads these maps. Their clause in `Rep` is that they stay at their initial values with as many open journals as there are marks, until the export reader is in scope.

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
| `base_verdicts` | set: empty, or the frozen base's at thaw | – | – | – | – | – | r (`package_store`) | – | r (`pooled_store`) | r (`pooled_verdicts`) | – | – | – | – | none after construction |
| `context`, `generations` | set: a context of generation 0 | – | – | set by a capture when the spellings changed: new context, `generations + 1`; clause: the context resolves the spellings as the rows do `[S2]` → set eagerly at the seven invalidation sites r | same r | – (a quotient member is checked at the live context, `quotient.rs:222-234`) | same, once per stage r | – | r (each job carries its own context) | – (a query runs at the live context and captures nothing, `parse/query.rs:67`) | – | – | – (the next capture renews it, see `context_reset`) | – | `parse/views.rs:813-814` |
| `context_source` | set | – | – | set by a capture `[S2]` → field removed r | same | – | same | – | – | – | – | – | – | – | `parse/views.rs:816` |
| `context_reset` | set: true (`parse.rs:408`) | – | – | cleared by a capture `[S2]` → field removed r | same | – | same | – | – | – | – | – | set: true | – | `parse.rs:408`; `parse/views.rs:606,817`; `parse/transaction.rs:602,610` |
| `dependencies`, `dependency_undo` | set: empty | – | – | grows: marks for the nodes of the type and value found declared; the undo list records each mark set inside a transaction; clause: a mark is the declared-ness of a node's constants r | – (`check_uninterpreted_expr` uses local `seen`/`todo`, `parse.rs:1145-1156,1235-1236,1389-1456`) | – (a quotient member is tested for closedness only, `quotient.rs:45`) | same, at the final validation of every installed row (`inductive.rs:988-991`) r | – | – | – (`check_string_literals` uses local `seen`/`todo` and `literal_dependencies`, `parse.rs:1739-1790`) | – r (lengths saved) | cleared with `string_package` when the commit closes a module; the undo list is cleared when the outermost transaction closes | restored: marks set since the mark undone, then truncated | – | `parse.rs:1583-1608,1729-1730,1735`; `parse/transaction.rs:553,579-585` |
| `dep_todo` | set: empty | – | – | scratch: empty at exit | – | – | same | – | – | – | – | – | – | – | `parse.rs:1539,1543,1570,1574` |
| `level_param_ids`, `param_mask_table`, `param_mask_ids` | `empty`, `vec![0]`, `empty` (`parse.rs:412,414-415`) | – | – | grows (up to 63 bits / 256 masks, persistent across calls); clause: `level_param_ids` injective into `0..63`, `param_mask_table[0] = 0`, `param_mask_ids` inverse of `param_mask_table[1..]` r | – (`check_uninterpreted_expr` uses `t.u.level_allowed`, `parse.rs:1397,1423`) | – | – (a block does not run the universe-scope check: no call in `inductive.rs`) | – | – | – | – | – | – (survive rollback; sound because `level_masks` and `expr_param_ok` are cleared) | – | `parse.rs:412,414-415,1260,1275-1276` |
| `param_todo`, `param_marked` | set: empty | – | – | scratch of `params_within_fast`: cleared at entry (`:1286-1287`), never read across calls | – | – | – | – | – | – | – | – | – | – | `parse.rs:1286-1334` |
| `level_masks`, `expr_param_ok` | set: empty | – | – | grows: memo of level bitmasks and expression mask IDs across parameter lists (`expr_param_ok` rolls back `param_marked` on failure or overflow, `:1338-1341`) r | – | – | – | – | – | – | – | – | cleared | – | `parse.rs:1300,1304,1315,1340`; `parse/transaction.rs:586-587` |
| `fingerprints` | set: empty | – | – | grows: the fingerprint of a theorem's value (`typed_theorem`, `parse.rs:1185`); clause: an entry is the fingerprint of the value it is stored for r | – | – | – | – (`identical_redeclaration` takes `&self` and uses a fresh local `Fingerprints::default()`, `declaration/identical.rs:353,409`) | – | – | – | – | cleared | – | `declaration/identical.rs:115-117,346` |

### 1.5 Transaction bookkeeping

| Field | New | Bld, Ins | Dc..Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|
| `transaction` | set: none | – | `Dc`, `Di`: r (`is_some()` in `check_dependencies`, `parse.rs:1580,1730`); `Df`, `Dq`, `Id`: – | – | – | set: the new mark's identity; the old value is the mark's parent r | set: the parent r (`owns_checkpoint`) | set: the parent r (`owns_checkpoint`) | – | `parse/transaction.rs:508,551,593` |
| `transaction_failed` | set: false | – | r / set: true | r / set: true; held true while workers are joined and restored (`parse.rs:1798-1800`, `1985-1987`, `2114-2116`) | r / set: true on initial `flush()?` error (`parse/query.rs:56`); post-flush query `Err` (`check_string_literals` `:58-62`, `answer` `:69`) leaves it `false` | r / set: true on initial `flush()?` error (`:496`); post-flush `Err` (`:501,503`) leaves it `false` | r; set: false (`:555`) / set: true on `flush()?` error (`:539`); pre-flush `Err` (`:534,536`) neither reads nor sets it | set: false | r (never sets `true` on `Err`, `parse.rs:1880-1883`) | `parse/transaction.rs:488,555,594` |

`dependency_undo` is in 1.4 with the marks it undoes.

### 1.6 What section 1 still owes

- A query builds its own store from `base_verdicts` and the pooled stores' verdicts and runs at the live context (`parse/query.rs:64-67`). Verdicts it establishes are dropped with that store. So a query's clause on the caches is a read of the verdict receipts and nothing else.
- The `Ins` column for `declaration_name` inside a view, which writes `views` (`parse/views.rs:694-760`); it is idle for the session milestones.
- The `r` marks were checked in a second pass against every function of `parse.rs`, `parse/views.rs`, `parse/query.rs`, `declaration.rs`, `declaration/identical.rs`, `inductive.rs` and `quotient.rs` that names a field. Reads made through a method of a contained type (`self.env.…`, `self.t.…`, `self.views.…`) are in the rows of that type, in sections 2 to 5.
- A quotient member captures no context and uses neither `checks` nor `base_verdicts`: both of its checks run on a default store at the live context (`quotient.rs:222-234`). So for a quotient member, as for a query, the cache clauses are not needed at entry.
- A flagged constant or mutual definition (`Df`) runs `check_uninterpreted_expr` (`parse.rs:1145-1156,1235-1236,1375-1457`), which touches neither the dependency marks nor the universe-scope memos; it still runs `string_literal_support` (`:1452`), so it can set `string_package`.

## 2. `env::Environment` (`env.rs:137-154`, 11 fields), `CheckingCache` (`:114-117`, 2 fields) and `MapLedger` (`:159-162`, 2 fields)

Target of `Input.env` (§1.1). `MapLedger` (`label`, `holders`, `env.rs:159-162`) tracks copy-on-write labels and active snapshot/save holders for `decls` and `name_map`. `CheckingCache` (`dense_decls`, `decl_meta`, `env.rs:114-117`) is built only on checking snapshots (`env.rs:357,384-410`), never on `Input.env` itself.

| Field | New | Bld | Ins | Dc | Df | Dq | Di | Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `synthetic_installs` | set: 0 | – | – | set: +1 when `synthetic::is_spelling` (`Input.env` grows) r (`context`) | same r | set: +1 for `Quot` and `Quot.mk`, which are spellings (`synthetic.rs:29-33`, `env.rs:666-668`); none for `Quot.lift` and `Quot.ind` | set: +1 per spelling row and +1 on `restore_decls` (`Input.env` grows) r | – | – r (copied to snapshot, `env.rs:363`) | – (flush) | – | – | – (not reset; `context_reset` forces re-capture) | – | `env.rs:328,666-668,721` |
| `decls` | set: empty | – | r | grows: one row via `decls_mut` (`Input.env` grows; COW if `[S1]` batch holds snapshot) r | grows: one row per member (`Input.env` grows) r | grows: one row (`Input.env` grows) r | grows: block's rows; nested route saves/restores via `save_decls`/`restore_decls` (`Input.env` grows) r / debris rows | r | – r (`Arc::clone` into snapshot, `env.rs:358`) | – r (flush, then reads) | set: journal opened (`Input.env` set: journals opened) | set: journal committed (`Input.env` set: journals committed) | restored: journal rolled back (`Input.env` restored) | – (decoded pages trimmed by `trim_pass`, `env.rs:298`; no-op under `InputUnpacked`) | `env.rs:240,247,256,298,655-678,700-704,712-731`; module only: `replace_view_declaration` (`:692-697`) |
| `names`, `name_keys` | set: `[""]`, `[Root]` (`env.rs:329-330`) | grows (`str_name`, `num_name` → `intern_name`, `Input.env` grows) r | r | r | r | grows: `prerequisite` may intern `Quot`/`Quot.mk`/`Eq` even on `Err` (`quotient.rs:51-59,246`) r | grows: recursor and nested auxiliary names (`inductive.rs:957-962,3145-3190`) r | r | set: frozen and leased during batch, retired before return (`env.rs:355-361,436-437`) r | same (flush) r | set: frozen, length saved (`env.rs:237,243`, `Input.env` set: journals opened) r | – | restored: frozen and truncated to `checkpoint.names` (`env.rs:262-266`, `Input.env` restored) | – (decoded pages trimmed, `env.rs:294-295`; no-op under `InputUnpacked`) | `env.rs:237,262-266,294-295,329-330,355-361,436-437,509-510` |
| `name_map` | set: `{"" ↦ 0}` (`env.rs:332`) | grows: first structural name per display string (`Input.env` grows) r | r | r | r | grows when `prerequisite` interns a new display string r | grows when block interns a new display string r | r | – r (`Arc::clone` into snapshot, `env.rs:359`) | – r | set: journal opened (`Input.env` set: journals opened) | set: journal committed (`Input.env` set: journals committed) | restored: journal rolled back (`Input.env` restored) | – (decoded pages trimmed, `env.rs:296`; no-op under `InputUnpacked`) | `env.rs:241,249,259,296,332,514-516,706-710` |
| `name_intern` | set: `{Root ↦ 0}` (`env.rs:331`) | grows (`Input.env` grows) r | – | – | – | grows via `intern_name` r | grows via `intern_name` r | – | – | – | set: journal opened (`Input.env` set: journals opened) | set: journal committed (`Input.env` set: journals committed) | restored: journal rolled back (`Input.env` restored) | – (decoded pages trimmed, `env.rs:297`; no-op under `InputUnpacked`) | `env.rs:242,250,260,297,331,472,508`; CLI one-shot only: `drop_intern_for_checking` (`:689-691`, `parse.rs:566`) |
| `checking_cache` (`CheckingCache`: `dense_decls`, `decl_meta`) | set: none | cleared (`None` on `intern_name`, `env.rs:511`) | – | cleared (`None`, `:665,701`) | same | same | same (`:665,701,719`) | – | – on `Input.env` (populated only on the transient worker snapshot by `checking_tables`, `:357,369,384-410`) | same (flush) | cleared (`None`, `:232`) | – | cleared (`None`, `:253`) | – | `env.rs:232,253,357,369,511,665,693,701,707,719` |
| `decls_ledger` (`MapLedger`: `label`, `holders`) | set: label 0, holders empty | – | – | `label` bumped on insert (`decls_mut`, `:702`); `[S1]` `holders` holds batch snapshot while in flight → always empty | `label` bumped per insert | `label` bumped on insert | `label` bumped on inserts; nested route adds/releases one hold via `save_decls`/`restore_decls`/`discard_decls` (`:713,723-724,730`), empty at exit | – | `holders` transiently holds snapshot (`:378`), released by `retire_snapshot` (`:438`) before return | same (flush) | – r (requires `!held()`, `:233`) | – r (asserts `!held()`, `:246`) | `label` bumped (`:255`) r (asserts `!held()`, `:254`) | – | `env.rs:181-197,233,246,254-255,378,438,695,702,713,723-724,730` |
| `names_ledger` (`MapLedger`: `label`, `holders`) | set: label 1, holders empty (`env.rs:332`) | `label` bumped on new display string (`name_map_mut`, `:708`) | – | `[S1]` `holders` holds batch snapshot while in flight → always empty | – | `label` bumped if `prerequisite` adds display string | `label` bumped on new display string | – | `holders` transiently holds snapshot (`:379`), released by `retire_snapshot` (`:439`) before return | same (flush) | – r (requires `!held()`, `:233`) | – r (asserts `!held()`, `:248`) | `label` bumped (`:258`) r (asserts `!held()`, `:257`) | – | `env.rs:181-197,233,248,257-258,379,439,708` |
| `last_label` | set: 1 (`env.rs:332`) | grows (`+1` per `name_map_mut`) | – | grows (`+1` per `decls_mut`) | same | grows (names and row) | grows (names and rows) | – | – r (copied to snapshot, `:372`) | – | – | – | grows (`+2`, `:255,258`) | – | `env.rs:255,258,695,702,708,791-795` |
| `written` | set: none | – | – | – | – | – | – | – | – | – | – | – | – | – | reader only: `env.rs:674-676,680-686`; `parse.rs:684-686` |

Three clauses of `Rep` on `Environment` are constant across every quiescent session boundary: `checking_cache = None` (`CheckingCache` lives only on transient worker snapshots), `written = None` (NDJSON reader only), and both `decls_ledger.holders` and `names_ledger.holders` are empty (and `names`/`name_keys` unleased). With `[S1]` this holds after `Dc` too; without `[S1]`, `Dc` may leave a live batch holding one snapshot lease until `Fl`/`Qu`/`Cp`/`Cm`/`Rb`.

## 3. `term::Terms` (`term.rs:76-82`, 5 fields), `scope_backend::Storage` (`scope_backend.rs:137-147`, 9 fields), `TermHints` (`:153-157`, 3 fields) and `term::Universes` (`term.rs:404-407`, 2 fields)

Target of `Input.t` (§1.1). `Terms` derefs to `scope: Storage` (`term.rs:83-93`).

### 3.1 `term::Terms` (`term.rs:76-82`)

| Field | New | Bld | Ins | Dc | Df | Dq | Di | Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `scope` | set: empty storage | grows (`node`) | r | `[S1]` frozen on batch submit / grows on batch error import → – r (`[S5]` grows on reserved names) | grows r | grows r | grows r | r | grows on error import (`parse.rs:1844`); frozen and leased during batch, retired before return r | grows r | set: frozen (`term.rs:168`, `Input.t` set: frozen) | – | restored: rewound to `checkpoint.terms.0` (`term.rs:175,183`, `Input.t` restored) | – (decoded pages trimmed; no-op under `InputUnpacked`) | see §3.2 |
| `u` | set: `[Zero]` (`term.rs:409-415`) | grows (`level`) | r | `[S1]` frozen on batch submit / grows on batch error import → – r (`[S5]` grows on reserved names) | grows r | grows r | grows r | r | grows on error import; frozen and leased during batch, retired before return r | grows r | set: frozen (`term.rs:169`, `Input.t` set: frozen) | – | restored: rewound to `checkpoint.terms.1` (`term.rs:176`, `Input.t` restored) | – (decoded pages trimmed; no-op under `InputUnpacked`) | see §3.3 |
| `instantiated`, `instance_params`, `instance_levels` | set: empty | – | – | – | – | set: memo of `instantiate_levels`, reset on param/level change (`quotient.rs:278`) r | same (`inductive.rs:473`, etc.) r | – | – (worker forks start empty, `term.rs:146-148`) | same (`parse/query.rs` via checker) r | – | – | cleared (`term.rs:180-182`, `Input.t` restored) | – | `term.rs:146-148,180-182,364,385-395` |

### 3.2 `scope_backend::Storage` (`scope_backend.rs:137-147`) and `TermHints` (`:153-157`)

| Field | New | Bld | Ins | Dc | Df | Dq | Di | Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `nodes`, `meta` | set: empty arenas | grows (`node` → `construct`, `scope_backend.rs:470-471`) r | r (`get_node`, `term_counts`) | – r (reads `meta` for closedness; a safe constant is validated on the worker, so nothing is built here; `[S1]` grows on a batch's error import → –; `[S5]` grows when the name is reserved, by `builtins::validate`) | grows (`builtins::validate`, `parse.rs:1192,1238`) r | grows (`quotient.rs:222,233,263-264`) r | grows (recursors, types, checker) r | r | grows on error import (`parse.rs:1844`); frozen and leased during batch (`parse.rs:1992,2076`), retired before return (`:1814,2084,2125`) r | grows (local substitution, checker, readback) r | set: frozen (`scope_backend.rs:497-498`, `nodes.len()` saved in `Checkpoint.terms.0`) | – | restored: frozen then truncated/drained to `checkpoint.terms.0` (`scope_backend.rs:546,554-559`) | – (decoded pages trimmed, `parse/pages.rs:43-44`; no-op under `InputUnpacked`) | `scope_backend.rs:361-362,470-471,497-498,504-505,522-523,546,554-559` |
| `hints.packed` | set: none | – | – | – | – | – | – | – | – | – | – | – | – | – | snapshot thaw only (`TermHints::from_packed`, `scope_backend.rs:160`); read by `find_hint` (`:428`); immutable after construction |
| `hints.heads`, `hints.previous` | set: empty interners | grows on new node (`hints.insert`, `:164-169`) r | – | – (or grows if node added) r | grows on new nodes r | same r | same r | – | grows on error import; frozen and leased during batch, retired before return r | grows on new nodes r | set: frozen (`:499-500`) | – | restored: popped in reverse order of drained nodes (`:173-183,561-567`) or `clear_local` (`:549-550`) | – | `scope_backend.rs:164-183,193-202,499-500,549-550,561-567`; CLI one-shot only: `clear_hints` (`term.rs:218-220`, `parse.rs:565`) |
| `free_names` | set: empty cache | grows if `Node::Free` constructed (`scope_backend.rs:352-364,440`) r | – | – | – | grows (checker locals, `quotient.rs:265`) r | same r | – | – (worker forks call `free_names.fork()`, `:511`) | grows (query locals) r | – | – | restored: `retain_below(length)` (`:551,560`) | – | `scope_backend.rs:363,551,560` |
| `subst_cache`, `abstract_cache`, `block_cache` | set: empty caches | – | – | – | – | set: memo of `single`/`close`/`many` (`:280-297,332`) r | same r | – | – (worker forks start empty, `:512-514`) | same (`parse/query.rs:115,122-123,132`) r | – | – | cleared: `release()` (`:541-543`) | – | `scope_backend.rs:280-297,332,541-543` |
| `values` | set: empty | – | – | – | – | set: active `many` argument slice (`set_arguments`, `:328-334`) r | same r | – | – (worker forks start empty, `:515`) | same r | – | – | cleared (`:544`) | – | `scope_backend.rs:333,544` |
| `base_len` | set: 0 (`:322`) | – | – | – | – | – | – | – | – (worker forks get `self.nodes.len()`, `:516`) | – | – | – | – r (`:545`) | – | `scope_backend.rs:322,516,537` (constant 0 on a fresh `Input.t`; non-zero only on worker forks or thawed bases) |

### 3.3 `term::Universes` (`term.rs:404-407`)

| Field | New | Bld | Ins | Dc | Df | Dq | Di | Id | Fl | Qu | Cp | Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `levels` | set: `[Zero]` (`term.rs:414`) | grows (`level`, `term.rs:445`) r | r (`get_level`, `term_counts`) | r (`level_allowed`, `check_universe_scope`) | r (`level_allowed`) | grows (`quotient.rs:171-173,220`) r | grows (`param_levels`, `max`, `imax`, `subst_level`) r | r | grows on error import; frozen and leased during batch, retired before return r | grows r | set: frozen (`term.rs:435`, `levels.len()` saved in `Checkpoint.terms.1`) | – | restored: rewound to `checkpoint.terms.1` (`term.rs:440`) | – (decoded pages trimmed, `parse/pages.rs:45`; no-op under `InputUnpacked`) | `term.rs:414,426,431,435,440,445,460,464,481`; `verified_level_store.rs` |
| `map` | set: `{Zero ↦ 0}` (`term.rs:414`) | grows (`term.rs:445`) r | – | – | – | grows r | grows r | – | grows on error import; frozen and leased during batch, retired before return r | grows r | set: frozen (`term.rs:436`) | – | restored: entries removed with drained levels (`term.rs:440`) | – (decoded pages trimmed, `parse/pages.rs:46`; no-op under `InputUnpacked`) | `term.rs:414,427,432,436,440,445,460,464,481`; `verified_level_store.rs` |

On a fresh session input, `hints.packed = None` and `base_len = 0` are constant; every arena and interner is unleased at every quiescent boundary (under `[S1]` after `Dc` too); and the seven memo fields (`instantiated`, `instance_params`, `instance_levels`, `free_names`, `subst_cache`, `abstract_cache`, `block_cache`, `values`) are derived caches of `nodes`/`meta`/`u.levels` that `Rb` clears or retains below the mark.

## 4. `nbe::Store` (`nbe.rs:367-458`, 57 fields) and `nbe::Known` (`:810-825`, 14 fields)

Target of two `Input` fields — `Input.stores[i]` (§1.3, worker pool) and `Input.checks` (§1.4, package store) — plus two ephemeral stores dropped before return: a query's own store (`parse/query.rs:64-78`, seeded from `base_verdicts` and `Input.stores`) and a quotient check's default stores (`quotient.rs:225,236`). All 57 fields of `Store` fall into five lifecycle groups:

1. **Value, evaluation, and conversion tables (53 fields):** `u`, `level_eqs`, `imported`, `vals`, `spines`, `spine_args`, `envs`, `frame_values`, `frame_ids`, `exact_vars`, `sparse_envs`, `sparse_keys`, `complete_envs`, `sparse_bytes`, `lists`, `list1`, `list2`, `list_ids`, `nats`, `nat_ids`, `substs`, `locals`, `neus`, `heads`, `vars`, `insts`, `sorts`, `prop_val`, `extended`, `subst_ids`, `local_ids`, `context`, `literals`, `subst_levels`, `subst_lists`, `eval`, `consts`, `const_infer`, `const_lists`, `const_subst_lists`, `const_types`, `unfolded`, `rules`, `infer`, `types`, `checked`, `props`, `closed`, `equal`, `unequal`, `incongruent`, `scopes`, `last_scope` (`nbe.rs:370-451`). Every one of these 53 fields is cleared together by `clear` (`nbe.rs:575-647`), `release_values` (`:652-660`), `reset_keeping_verdicts` (`:664-666`), and `for_context` on generation mismatch (`:709-711`).
2. **`signatures`** (`FxHashMap<Name, Signature>`, `nbe.rs:453`): kept by `clear` (`:586`) and `release_values` (`:655`), cleared by `reset_keeping_verdicts` (`:665`) and `for_context` mismatch (`:710`).
3. **`native`** (`FxHashMap<Name, bool>`, `nbe.rs:452`): kept by `clear`, `release_values`, `reset_keeping_verdicts`, and `for_context` when `verdict_known == ctx.known()`; cleared by `keep_verdicts_for` on key mismatch (`:678-683`) and by `Rb` (`clear_checking_stores`, `parse/transaction.rs:600-601`).
4. **`verdict_known`** (`Known`, `nbe.rs:457`; 14 `Option<Name>` fields: `nat`, `nat_zero`, `nat_succ`, `string`, `string_of_list`, `char_`, `char_of_nat`, `list`, `list_nil`, `list_cons`, `bool_true`, `bool_false`, `eager_reduce`, `and`, `:810-825`): updated by `keep_verdicts_for` (`:681`), seeded from `base_verdicts.0` by `pooled_store` (`parse.rs:1896`), reset to `Known::NONE` on `Rb`.
5. **`generation`** (`Option<u64>`, `nbe.rs:455`): kept by `clear` (`:587`) and `release_values` (`:656`); reset to `None` by `reset_keeping_verdicts` (`:665`) and `with_verdicts` (`:670`); set to `Some(ctx.generation)` by `for_context` (`:713`).

### 4.1 Worker pool entries (`Input.stores[i]`, §1.3)

| Field group | New | Bld, Ins, Df, Dq, Di, Id | Dc | Fl | Qu | Cp, Cm | Rb | Rl | Write sites |
|---|---|---|---|---|---|---|---|---|---|
| 53 value/eval/conv tables | (pool empty) | – | `[S1]` set on settle → – | set: populated by a worker for jobs of `generation`; reset on a `generation` mismatch (`for_context`, `nbe.rs:709-711`); after an accepted job that grew the store past its budget or left terms above the worker's base, emptied by `clear` or, when more than twice the budget, by `release_values` (`parse.rs:2664-2671`), both of which keep the other four fields; clause `StorePoolEntryOK` `[S4]` two branches → one r / after a refused job the worker returns a default store, all 57 fields reset (`parse.rs:2658-2661`) | same (flush); query reads only `native`/`verdict_known`, not these 53 | same (flush) | cleared (`stores.clear()`, `parse/transaction.rs:600`) | cleared: `release_values` (`parse.rs:1886`, `nbe.rs:652-660`) | `nbe.rs:575-647,652-660,709-711` and `nbe` evaluation/conversion methods |
| `signatures` | (pool empty) | – | `[S1]` set on settle → – | grows: relevance signatures by declaration name, reset on `generation` mismatch (`for_context`, `:710`) r | same (flush) | same (flush) | cleared (`stores.clear()`) | – (kept by `release_values`, `nbe.rs:655`) | `nbe.rs:655,710` and `nbe::signature` |
| `native` | (pool empty) | – | `[S1]` set on settle → – | set: seeded from `base_verdicts` when new (`parse.rs:1896`), cleared on `verdict_known` mismatch (`keep_verdicts_for`, `:680`), grows with checked native verdicts; clause: verdict receipts r | same (flush); then r (`pooled_verdicts`, `parse.rs:1906-1911`) | same (flush) | cleared (`stores.clear()`) | – (kept by `release_values`, `nbe.rs:654`) | `nbe.rs:654,670,680,690`; `native.rs` |
| `verdict_known` | (pool empty) | – | `[S1]` set on settle → – | set: `context.known()` via `keep_verdicts_for` (`:681,712`) r | same (flush); then r (`pooled_verdicts`, `parse.rs:1907`) | same (flush) | cleared (`stores.clear()`) | – (kept by `release_values`, `nbe.rs:657`) | `nbe.rs:657,670,681` |
| `generation` | (pool empty) | – | `[S1]` set on settle → – | set: `Some(context.generation)` (`for_context`, `:713`); `[S4]` `is_some_and` at `:709` → `!= Some` r | same (flush) | same (flush) | cleared (`stores.clear()`) | – (kept by `release_values`, `nbe.rs:656`) | `nbe.rs:656,713` |

### 4.2 Package store (`Input.checks`, §1.4)

| Field group | New | Bld, Ins, Dc, Df, Id, Fl, Qu, Cp, Cm, Rl | Dq | Di | Rb | Write sites |
|---|---|---|---|---|---|---|
| 53 value/eval/conv tables | set: default (empty + `init`) | – | cleared: `reset_keeping_verdicts` at exit of `finish_package` (`parse.rs:992`; already default) | set across block stages via `package_store`, cleared at exit by `reset_keeping_verdicts` (`parse.rs:992`) `[S3]` → removed from `Input.checks` / anything | cleared: `Store::default()` (`parse/transaction.rs:601`) | `parse.rs:992,1937,1951,1954`; `nbe.rs:664-666`; `parse/transaction.rs:601,609` |
| `signatures` | set: empty | – | cleared (`reset_keeping_verdicts`) | set across stages, cleared at exit (`reset_keeping_verdicts`) `[S3]` → removed | cleared | `parse.rs:992,1937`; `nbe.rs:665` |
| `native` | set: empty | – | – (kept by `reset_keeping_verdicts`; quotient check uses a fresh default store) | set: seeded from `base_verdicts` (`parse.rs:1938-1942`), cleared on key mismatch (`keep_verdicts_for`), grows in `record_package_verdicts` (`:1949-1955`), kept at exit; clause: verdict receipts r | cleared | `parse.rs:992,1937-1942,1953-1954`; `nbe.rs:665,680` |
| `verdict_known` | set: `Known::NONE` | – | – (kept by `reset_keeping_verdicts`) | set: `context.known()` via `package_store` → `for_context` → `keep_verdicts_for` (`:1937,1951`), kept at exit r | set: `Known::NONE` | `parse.rs:992,1937,1951`; `nbe.rs:665,681` |
| `generation` | set: `None` | – | set: `None` (`reset_keeping_verdicts`) | set: `Some(context.generation)` during stages, reset to `None` at exit (`reset_keeping_verdicts`, `parse.rs:992`) `[S3]` → removed | set: `None` | `parse.rs:992,1937`; `nbe.rs:665,713` |

## 5. `views::ModuleViews` (`parse/views.rs:31-71`, 23 fields) and `storage::packed::OwnerMap` (`storage/packed.rs:81-86`, 4 fields)

Target of `Input.views` (§1.1). Under `ViewsIdle` (the session milestones, where no module is ever entered), every field below stays at its default/empty value except the checkpoint depth of the six journaled maps; module-mode writes are noted in parentheses and deferred to milestone 6.

### 5.1 `views::ModuleViews` (`parse/views.rs:31-71`, 23 fields)

| Field group | New | Bld, Fl, Qu, Rl | Ins | Dc, Df, Dq, Di | Id | Cp | Cm | Rb | Write sites |
|---|---|---|---|---|---|---|---|---|---|
| Journaled maps (6): `modules`, `ordinals_by_name`, `artifacts`, `owners` (§5.2), `copies`, `copy_of` | set: empty | – | r (`copy_of` read by `display_name`, `parse/views.rs:828`; `owners` read by `visible` in `declared`, `:824`) | – under `ViewsIdle` (in module: `owners`/`copies`/`copy_of` grow on `register_installed`, `declaration.rs:242`) r (`owners` in `visible`) | r (`owners`) | set: journals opened (`parse/views.rs:118-123`, `Input.views` set: journals opened) | set: journals committed (`:135-140`, `Input.views` set: journals committed) | restored: journals rolled back (`:150-155`, `Input.views` restored) | `parse/views.rs:118-123,135-140,150-155` (module entries: `:181-245,350-460`) |
| Mark-saved sequences & counters (9): `names`, `parents`, `closures`, `identities`, `repeated`, `base`, `current`, `next_row`, `installed_blocks` | set: empty / `0` / `None` | – | r (`current` read by `declaration_name`, `parse/views.rs:709`; `closures` read by `visible`) | – under `ViewsIdle` (in module: `next_row`, `installed_blocks`, `repeated` grow) r (`current` in `in_module`, `context`, `visible`) | r (`current`) | – r (lengths/values saved in `ViewsMark`, `:124-131`) | – under `ViewsIdle` (on module close: `current = None`, `next_row = 0`, `installed_blocks.clear()`, `:141-145`) r (`current`) | restored: truncated/reset to `ViewsMark` (`:156-164`, `Input.views` restored) | `parse/views.rs:124-131,141-145,156-164` (module entries: `:181-245,350-460`) |
| View-local & partial-mask state (5): `direct_imports`, `partial_definitions`, `local`, `minted`, `generation` | set: empty / `0` | – | r (`local` read by `visible_constant`, `:685`, `declared`, `:823`; `minted` read by `display_name`, `:828`; in a view `declaration_name` may write `minted`, `local`, `generation`, `:751-753`) | – under `ViewsIdle` r (`local` in `spelling`, `:801`; `generation` in `context`, `:806`) | r (`local`) | – | – under `ViewsIdle` (on module close: `direct_imports` cleared, `clear_view` resets `local`/`minted` and bumps `generation` if non-empty, `:144-146,174-180`; `restore_partial_definitions` drains `partial_definitions`, `parse/transaction.rs:541`) | restored: `direct_imports` and `partial_definitions` cleared when `current.is_none()`, `clear_view` resets `local`/`minted` (`:165-180`; no-op under `ViewsIdle`) | `parse/views.rs:144-146,165-180,751-753` (module entries: `:246-349,540-635`) |
| Reader / import-only (3): `native_modules`, `native_indices`, `read_copy_component` | set: empty / `false` | – | – | – | – | – | – | – | import/export reader only (never read or written by any entry point in scope) |

### 5.2 `storage::packed::OwnerMap` (`storage/packed.rs:81-86`, 4 fields)

Target of `Input.views.owners` (§5.1).

| Field | New | Bld..Id, Fl, Qu, Rl | Cp | Cm | Rb | Write sites |
|---|---|---|---|---|---|---|
| `base` | set: `None` | – r (if `Some`, read by `lookup_entry`, `storage/packed.rs:116`) | – | – | – | snapshot load only (`OwnerMap::from_mapped`, `storage/packed.rs:89-104`); constant `None` on fresh session inputs |
| `local` | set: empty | – under `ViewsIdle` (in module: grows via `insert`, `:135-148`) r (`:113`) | – | – | restored: undo entries replayed (`:174-184`; no-op when empty) | `storage/packed.rs:137,144,178,181` |
| `len` | set: `0` | – under `ViewsIdle` (in module: `+1` when `base.is_some()` and key new, `:141-143`) | – r (saved in `undo.checkpoints`, `:151,156`) | – | restored: `old_len` (`:185`) | `storage/packed.rs:142,185` |
| `undo` (`Option<OwnerUndo>`: `entries`, `checkpoints`) | set: `None` | – under `ViewsIdle` (in module: `entries` grows on `insert` inside transaction, `:145-147`) | set: checkpoint `(entries.len(), len)` pushed (`begin`, `:150-157`) | set: checkpoint popped, `None` when outermost (`commit`, `:159-167`) | restored: checkpoint popped, `entries` drained, `None` when outermost (`rollback`, `:169-189`) | `storage/packed.rs:145-147,150-189` |

Under `ViewsIdle`, `Rep` on `ModuleViews` and `OwnerMap` collapses to: all 23 fields of `ModuleViews` are at their default empty/`0`/`None`/`false` values except the journal depth of the six journaled maps (`modules`, `ordinals_by_name`, `artifacts`, `owners.undo`, `copies`, `copy_of`), each equal to the number of open marks (`marks.length`).

## 6. Job, batch, and context types (`parse.rs:2151-2165,2420-2428`; `synthetic.rs:64-69`)

Targets of `Input.jobs`, `Input.pending`, `Input.pending_batch` (§1.3) and `Input.context` (§1.4). All four structs are immutable once constructed and dropped whole when their enclosing `Input` field is cleared or replaced.

| Type & fields | Created at | Read by | Dropped / cleared at | `[S1]` / `[S2]` effect |
|---|---|---|---|---|
| `parse::Job` (`parse.rs:2420-2428`, 5 fields: `decl`, `value`, `theorem`, `limits`, `context`) | `Dc`: pushed to `Input.jobs` (`parse.rs:1209`) with `context` captured before `env.insert_arc` (`:1207-1208`) | `Fl` (and `Qu`/`Cp`/`Cm` via flush): workers read all 5 fields (`check_declaration`, `parse.rs:2010-2065`, `recheck`, `:1850-1865`) | `Fl`/`Qu`/`Cp`/`Cm`: moved into `PendingBatch.jobs` (`parse.rs:1996`) then dropped on `release_batch` (`:2092-2098`); `Rb`: `Input.jobs.clear()` (`parse/transaction.rs:568`) | `[S1]` never moved to `PendingBatch` during `Dc` |
| `parse::PendingBatch` (`parse.rs:2156-2165`, 6 fields: `snapshot`, `jobs`, `env`, `order`, `reordered`, `store_budget`) | `Fl` (and `Dc` at `BATCH` without `[S1]`): `submit_jobs` (`parse.rs:2052-2063`) | `Fl`/`Qu`/`Cp`/`Cm`/`Rb`: `settle_batch` (`:1805-1845`) and `release_batch` (`:2092-2098`, retires `snapshot` via `env.retire_snapshot`) | `release_batch` (`:2092-2098`), always before `Fl`/`Qu`/`Cp`/`Cm`/`Rb` return | `[S1]` → never exists across any call boundary (purely intra-call inside `Fl`/`Qu`/`Cp`/`Cm`) |
| `parse::Dispatched` (`parse.rs:2151-2154`, 2 fields: `handle`, `lease`) | `Fl` (and `Dc` at `BATCH` without `[S1]`): `dispatch` (`parse.rs:2076-2090`), pushed to `Input.pending` | `Fl`/`Qu`/`Cp`/`Cm`/`Rb`: `settle_batch` (`:1810-1820`) and `join_abandoned` (`:2120-2130`, joins `handle`, retires `lease` via `t.retire`) | `settle_batch` / `join_abandoned`, always before `Fl`/`Qu`/`Cp`/`Cm`/`Rb` return | `[S1]` → never exists across any call boundary |
| `synthetic::Context` (`synthetic.rs:64-69`, 4 fields: `generation`, `names`, `known`, `live`) | `New` (`generation = 0`, `names = [None; _]`, `live = false`, `parse.rs:406`); `Dc`/`Df`/`Di` via `Input::context` (`parse/views.rs:814`); `Context::LIVE` (`live = true`, `synthetic.rs:73`) used directly by `Dq` and `Qu` | `Dc`/`Df`/`Di` (captured into `Job.context` or passed to `builtins::validate` / `inductive` stages / `package_store`); `Fl` (workers read `Job.context` for `for_context`, spelling resolution, `known`) | Replaced in `Input.context` on next capture whose spellings changed or when `context_reset` is true (`parse/views.rs:812-814`); job-held `Arc`s dropped with `Job` | `[S2]` → `Input.context` updated eagerly at the seven invalidation sites instead of lazily on `Input::context()` |

## 7. The checkpoint token and the process counter (`parse/transaction.rs:8-27`)

A `Checkpoint` is held by the caller, not by the input, and is consumed by rollback. It is state the simulation relation must cover: each open token corresponds to one mark of the model, innermost first.

| Field | Set at `Cp` to | Read at `Cm` | Read at `Rb` | Clause of `Rep` |
|---|---|---|---|---|
| `owner` | a fresh identity from the process-wide counter `CHECKPOINTS` (`:8-14`, `:497`) | compared with `Input.transaction` (`owns_checkpoint`, `:522-528`) | same | The open tokens' owners are distinct, and the innermost one's is `Input.transaction`. |
| `parent` | the previous `Input.transaction` (`:508`) | becomes `Input.transaction` (`:551`) | same (`:593`) | The tokens form a chain by `parent`, in the order of the model's marks. |
| `terms`, `names` | the arenas' counts after the freeze (`:502-503,512-513`) | – | the rewind targets (`:573,575`) | The arenas at these counts are the arenas at the mark; they are prefixes of the current ones. |
| `dependencies`, `dependency_undo` | the lengths of the mark memo and of the undo list (`:514-515`) | – | bound the undo and the truncation (`:579-585`) | The undo list above this length records exactly the marks set since. |
| `count`, `string_package` | the input's values (`:516-517`) | – | restored (`:588-589`) | Equal to the values at the mark. |
| `views` | the views' mark (`:507,518`) | closes a module when its `current` is none (`:535,547`) | restored (`:590`) | Idle for the session milestones. |

`CHECKPOINTS` is the one piece of state shared between inputs in scope. Its only clause is that it never returns an identity twice (`next_checkpoint`, `:11-14`), which the simulation of checkpoint uses for the distinctness above.

## 8. What the table counts, and what it treats as a leaf

The table has a row or a row group for 46 fields of `Input` (section 1), 149 fields of the fifteen types they contain (sections 2 to 6), and 9 fields of the checkpoint token (section 7). Container types (`storage::Map`, `NodeMemo`, `IndexMap`, `DepGraph`, `Fingerprints`, the verified arenas and interners) are leaves: a row speaks of their abstract content (a finite map, a sequence, a set of journal frames), and their own representation invariants are the existing lemmas about each container, not rows here.

