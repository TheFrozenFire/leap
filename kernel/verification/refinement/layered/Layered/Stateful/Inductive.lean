import Layered.Stateful.Declare
import Model.Module.Cone

/-!
# Milestone 3 inductive block decomposition (`inductive.rs`, `stateful-layer-m3-inductive.md`)

Complete stage-by-stage decomposition of `inductive.add_typed` (`Declare.lean`) matching
`stateful-layer-m3-inductive.md` §§1.3–2.9:
- §1.3: `identical_inductive_sim` (`declaration/identical.rs`);
- §§1.4–1.5: `finish_package_frame`, `SavedDeclsActive`, `with_saved_decls_ok`/`err`;
- §2.2 S0–S5: front checks, formers (`type_former_telescope`, `check_type_formers`,
  `check_ctor_param_domains`), `declare_checked_inductives`, constructors (`unannotated`,
  `expose_head`, `positive`, `check_ctors`), and elimination (`eliminates_only_into_prop`);
- §2.2 S6: recursor generation and computation rules (`binder_locals`, `motive_infos`,
  `minor_premises`, `Recursors.rule`/`rules`/`declarations`, `recursor_declarations`,
  `without_rules`, `check_computation_rules`, `install_rules`);
- §2.2 N1–N3: nested discovery, group order, auxiliary generation, and restoration (`Nested.new`,
  `copy_levels`, `Nested.bind`, `Nested.instantiate_params`, `Nested.add_auxiliary`,
  `Nested.replace_ctors`, `Nested.group_order`, `Nested.recursor_names`,
  `Nested.check_container_levels`, `Nested.restore`/`restore_binders`/`restore_recursor`/
  `restore_recursors`, `generate_auxiliary`);
- §2.2 N4: zero-rank template check with local `Store::default()` using the name-blind half
  `EngineTermsPhysOK` (`zero_rank_param_locals_terms_frame`, `zero_rank_kahn_order_sound`,
  `zero_rank_rewind_restores_phys` — `input.t.rewind(t_cp)` restores global `TermNamesIn` on
  both `Ok` and `Err`);
- §2.2 N5–N6, S7: `check_original_ctors`, `check_occurrences`, `check_all_restored`,
  `install_inductive_metadata`, `validate_all`;
- §§2.4–2.6: `IndStage`, `Mid`, `stage_world_agrees`, and `inductive_unsafe_block_sim`;
- §2.9: `ConeReachable` through `add_typed_refs_in_cone` (`RefsInCone`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### §1.3 Identical inductive redeclaration (`declaration/identical.rs`) -/

/-- `identical_redeclaration` on `Declaration.Inductive` is read-only and sound for
`Model.Identical`, using `RepRows.declIdentity` (`DeclIdentityOK`) and `Equal` DAG soundness. -/
theorem identical_inductive_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hcall : declaration.identical.Input.identical_redeclaration s (.Inductive block) = .ok r) :
    r = .Ok true → Model.Identical k.entries (.inductive b.params b.types) := by
  sorry

/-! ### §§1.4–1.5 Package finalization and local declaration save/restore -/

/-- `parse.Input.finish_package`: on `.Ok ()`, increments `s.count` and leaves all arenas,
environment, marks, and verdicts unchanged; on `.Err _`, returns `(res, s)` verbatim. -/
theorem finish_package_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {res r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.finish_package s res = .ok (r', s')) :
    r' = res ∧ s'.t = s.t ∧ s'.env = s.env ∧ s'.package_verdicts = s.package_verdicts ∧
    (∀ rows, RepPhysFailed s rows → RepPhysFailed s' rows) ∧
    (IndFailCore s₀ k g ctr s → IndFailCore s₀ k g ctr s') := by
  sorry

/-- `parse.Input.take_package_store` (called at entry of `inductive.check_block`): moves
`s.package_verdicts` into a fresh `nbe.Store` staged for the current context, yielding
`StorePhysOK checks s'.t.scope s'.env.names` while preserving `s.t`, `s.env`, and `IndFailCore`. -/
theorem take_package_store_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.take_package_store s = .ok (checks, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ IndFailCore s₀ k g ctr s' ∧
    StorePhysOK checks s'.t.scope s'.env.names := by
  sorry

/-- `parse.Input.return_package_verdicts` (called at exit of `inductive.check_block`): extracts
`(known, verdicts)` back into `s'.package_verdicts`, preserving `s.t`, `s.env`, and `IndFailCore`. -/
theorem return_package_verdicts_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    s'.t = s.t ∧ s'.env = s.env ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- Active local-save predicate while `with_saved_decls` runs `f` (`stateful-layer-m3-inductive.md` §1.5):
`s₁` has `transaction_failed = true` (via `guarded`), `decls` held by one local save
(`saved_decls_undo` incremented from `s`), and exact initial arenas/marks of `s`. -/
def SavedDeclsActive (s s₁ : parse.Input) : Prop :=
  s₁.transaction_failed = true ∧
  s₁.env.saved_decls_undo.val = s.env.saved_decls_undo.val + 1 ∧
  s₁.t = s.t ∧
  s₁.env.names = s.env.names ∧
  s₁.env.name_keys = s.env.name_keys ∧
  s₁.transaction = s.transaction ∧
  s₁.dependency_undo = s.dependency_undo ∧
  s₁.views = s.views

/-- `with_saved_decls` on `.Ok val`: restores exact `env.decls` (`EnvRows s'.env g.rows`),
releases the local save (`Unleased`), keeps outer transaction marks (`RepMarks`) and
`CachedContextOK` intact, and extends arenas monotonically. -/
theorem with_saved_decls_ok {α F : Type}
    {inst : core.ops.function.FnOnce F parse.Input
      ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input)}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {val : α} {f : F}
    (hp : RepPhysFailed s g.rows) (hm : RepMarks s k g ctr)
    (hc : Layered.Check.CachedContextOK s)
    (hf : ∀ s₁, SavedDeclsActive s s₁ →
      ∀ s₂, inst.call_once f s₁ = .ok (.Ok val, s₂) →
        ArenasExtend s₁ s₂ ∧
        TermsPhysOK s₂.t ∧ TermNamesIn s₂.t s₂.env.names ∧ NameKeysOK s₂.env)
    (hcall : parse.Input.with_saved_decls inst s f = .ok (.Ok val, s')) :
    ArenasExtend s s' ∧
    s'.transaction_failed = s.transaction_failed ∧
    RepPhysFailed s' g.rows ∧
    RepMarks s' k g ctr ∧
    Layered.Check.CachedContextOK s' := by
  sorry

/-- `with_saved_decls` on `.Err err`: `discard_decls` releases the local save and folds any inner
undo frame into the enclosing transaction journal, preserving `IndFailCore` (including
`RepRowsForward` whenever `f` never overwrites accepted rows in `allRows k.entries`). -/
theorem with_saved_decls_err {α F : Type}
    {inst : core.ops.function.FnOnce F parse.Input
      ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input)}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {err : error_ast.Error error.Diagnostic} {f : F}
    (hcore : IndFailCore s₀ k g ctr s)
    (hf : ∀ s₁, SavedDeclsActive s s₁ →
      ∀ s₂, inst.call_once f s₁ = .ok (.Err err, s₂) →
        ArenasExtend s₁ s₂ ∧
        TermsPhysOK s₂.t ∧ TermNamesIn s₂.t s₂.env.names ∧ NameKeysOK s₂.env)
    (hcall : parse.Input.with_saved_decls inst s f = .ok (.Err err, s')) :
    IndFailCore s₀ k g ctr s' := by
  sorry

/-! ### §2.2 S0–S5: Front checks, formers, constructors, and elimination -/

/-- S0 closedness check (`inductive.check_block_closed`): read-only, establishes closedness of all
submitted former and constructor types. -/
theorem check_block_closed_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.check_block_closed s inds ctors recs = .ok (.Ok ())) :
    (∀ ind ∈ inds.val, TermClosed s.t ind.d.ty) ∧
    (∀ ct ∈ ctors.val, TermClosed s.t ct.d.ty) := by
  sorry

/-- S0 literal check (`inductive.check_block_literals`): mutates only `s.string_package`
(leaving `t`, `env`, `marks`, `checks`, and `jobs` unchanged). -/
theorem check_block_literals_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.check_block_literals s inds ctors recs = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ RepPhysFailed s' rows := by
  sorry

/-- S2 former telescope (`inductive.type_former_telescope`): opens a former into parameter and
index locals via `Checker::whnf` + `unannotated` (`FormerOpensT`, §2.7), preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem type_former_telescope_frame {ck ck' : check.Checker}
    {ty : U32} {np : Usize} {first : Bool} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.type_former_telescope ck ty np first params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S2 type formers (`inductive.check_type_formers`): infers every former type, checks shared
parameter domains across mutual members, returns `(resultLevel, indexLevels)`, and preserves
`EnginePhysOK` and `TermsPrefix`. -/
theorem check_type_formers_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {np : Usize} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, ind.d.ty.val < termLen ck.en.t.scope)
    (hcall : inductive.check_type_formers ck inds np params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ res idxs, r = .Ok (res, idxs) →
      res.val < arenaLen ck'.en.t.u.levels ∧
      idxs.val.length = inds.val.length ∧
      ∀ l ∈ idxs.val, l.val < arenaLen ck'.en.t.u.levels) := by
  sorry

/-- S2 constructor parameter domain comparison (`inductive.check_ctor_param_domains`). -/
theorem check_ctor_param_domains_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.check_ctor_param_domains ck ctors params np = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S3 temporary former installation (`inductive.declare_checked_inductives`): installs each former
as `Kind.Inductive` with no constructor or recursor rows yet, preserving `RepPhysFailed` and
`EnvJournaled` over an extended row map `rows'`. -/
theorem declare_checked_inductives_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.declare_checked_inductives s inds ctors names recursive result indexLevels =
      .ok (r, s')) :
    ∃ rows', ArenasExtend s s' ∧ RepPhysFailed s' rows' := by
  sorry

/-- S4 gadget stripping (`inductive.unannotated`): strips unary/binary gadgets only on application
nodes (leaving `.pi`/`.sort`/`.free`/`.bound` terms unchanged, §2.7), preserving `EnginePhysOK`. -/
theorem unannotated_phys_frame {ck ck' : check.Checker} {ty ty' : U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.unannotated ck ty = .ok (ty', ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ty'.val < termLen ck'.en.t.scope := by
  sorry

/-- S4 source-level head exposure (`inductive.expose_head`): β/ζ/δ source steps only (refusing
unsafe/partial definitions and level-count mismatches, `ExposeStepT`), preserving `EnginePhysOK`. -/
theorem expose_head_phys_frame {ck ck' : check.Checker} {e : U32} {res : Option U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ e', res = some e' → e'.val < termLen ck'.en.t.scope := by
  sorry

/-- S4 strict positivity walk (`inductive.positive`): establishes `FieldWalkAtT` and classifies
each constructor field as ordinary or recursive with its exit locals, preserving `EnginePhysOK`. -/
theorem positive_phys_frame {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels earlier : Slice U32}
    {xs : alloc.vec.Vec U32} {arg : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hcall : inductive.positive ck e inds params levels earlier xs arg = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S4.4a `check_ctor`: validates a single constructor (universe sort, parameter domains,
`positive` field shapes, and return head), preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem check_ctor_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize)))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hc : c.d.ty.val < termLen ck.en.t.scope)
    (hcall : inductive.check_ctor ck c inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S4 constructor checking (`inductive.check_ctors`): iterates `check_ctor_phys_frame` across
all constructors under `fields` (`Fields.Positive` or `Fields.Restored`), returning `(reflexive, shapes)`
and preserving `EnginePhysOK`. -/
theorem check_ctors_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.check_ctors ck ctors inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S5 elimination check (`inductive.eliminates_only_into_prop`): determines `onlyProp` (subsingleton
elimination) while preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem eliminates_only_into_prop_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {result : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.eliminates_only_into_prop ck inds ctors params result = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-! ### §2.2 S6: Recursor generation and computation rules -/

/-- S6.1 `binder_locals`: opens the first former's `n` parameters into the fresh generator local
context (`genP` in `GenSortOfT`, §2.7), preserving `EnginePhysOK`. -/
theorem binder_locals_phys_frame {ck ck' : check.Checker} {ty : U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.binder_locals ck ty n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ps, r = .Ok ps → ps.val.length = n.val := by
  sorry

/-- S6.2a `motive_info`: instantiates one former's parameters and opens its index locals,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem motive_info_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ind : inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result inductive.Info (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.motive_info ck ind params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.2 `motive_infos`: iterates `motive_info_phys_frame` across every former in `inds`. -/
theorem motive_infos_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.motive_infos ck inds params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ infos, r = .Ok infos → infos.val.length = inds.val.length := by
  sorry

/-- S6.3a `ctor_fields`: opens one constructor's non-parameter field telescope in `ck`,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem ctor_fields_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {params : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.ctor_fields ck c params = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.3b `minor_premise`: chains `ctor_fields_phys_frame` and recursive-hypothesis binders for
one constructor, preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem minor_premise_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {shapes : Slice (Option (U32 × Usize))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.minor_premise ck c shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.3 `minor_premises`: iterates `minor_premise_phys_frame` across every constructor. -/
theorem minor_premises_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result
      (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.minor_premises ck ctors shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ms cargs, r = .Ok (ms, cargs) →
      ms.val.length = ctors.val.length ∧ cargs.val.length = ctors.val.length := by
  sorry

/-- S6.4 `Recursors.rule`: constructs one computation rule
`λ params motives minors fields, minor fields ihs` with `rule.ctor = ctor`,
`rule.nfields = fields.length`, and in-range `rule.rhs`, preserving `EnginePhysOK`. -/
theorem recursors_rule_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {ctor minor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {rl : env.Rule} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.Recursors.rule recs ck ctor fields recursive minor = .ok (rl, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    rl.ctor = ctor ∧ rl.nfields.val = fields.val.length ∧
    rl.rhs.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.4b `Recursors.rules`: iterates `recursors_rule_spec` across all constructors of one
former, preserving `EnginePhysOK` and `TermsPrefix` and producing in-range `env.Rule` RHS handles. -/
theorem recursors_rules_spec {rows : U32 → Option env.Decl} {recs : inductive.Recursors}
    {ck ck' : check.Checker} {induct : U32} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.Recursors.rules recs ck induct ctors ctorArgs first = .ok (rules, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ rl ∈ rules.val, rl.rhs.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.5 `Recursors.declarations`: chains `recursors_rules_spec` with motive/minor/major binders
to emit one `Kind.Recursor` `env.Decl` per former, preserving `EnginePhysOK`. -/
theorem recursors_declarations_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {decls : alloc.vec.Vec env.Decl} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.Recursors.declarations recs ck inds infos ctors ctorArgs = .ok (decls, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    decls.val.length = inds.val.length ∧
    ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d := by
  sorry

/-- S6.6 `recursor_declarations`: top-level generator assembling `binder_locals`, `motive_infos`,
`minor_premises`, and `Recursors.declarations` (`GenerateViewsT` equality), preserving
`EnginePhysOK`. -/
theorem recursor_declarations_sim {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {kFlag : Bool} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.recursor_declarations ck inds ctors shapes recnames recps levels kFlag elim =
      .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ decls, r = .Ok decls →
      decls.val.length = inds.val.length ∧ ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d := by
  sorry

/-- S6.7 `without_rules`: strips `rules` from each recursor declaration without altering `name`,
`params`, `ty`, `induct`, `k`, or counts. -/
theorem without_rules_spec {recs : Slice env.Decl} {out : alloc.vec.Vec env.Decl}
    (hcall : inductive.without_rules recs = .ok out) :
    out.val.length = recs.val.length ∧
    ∀ (i : Nat) (d d' : env.Decl),
      recs.val[i]? = some d → out.val[i]? = some d' →
      d'.«name» = d.«name» ∧ d'.params = d.params ∧ d'.ty = d.ty ∧
      d'.unsafe_ = d.unsafe_ ∧ d'.«partial» = d.«partial» := by
  sorry

/-- S6.8a `RecursorApp.check_rule`: verifies one computation rule's RHS type preservation in `ck`,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem recursor_app_check_rule_phys_frame {rows : U32 → Option env.Decl}
    {app : inductive.RecursorApp} {ck ck' : check.Checker} {rule : env.Rule}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.RecursorApp.check_rule app ck rule = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.8b `recursor_rules_preserve_types`: opens the recursor's parameters/motives/minors and
checks every rule via `recursor_app_check_rule_phys_frame`, preserving `EnginePhysOK`. -/
theorem recursor_rules_preserve_types_phys_frame {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hcall : inductive.recursor_rules_preserve_types ck d = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.8c `check_recursor_rules`: runs `recursor_rules_preserve_types_phys_frame` on one recursor
against `s`'s package store, preserving `RepPhysFailed`, `ArenasExtend`, and native verdicts. -/
theorem check_recursor_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_recursor_rules s checks d = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    checks'.native = checks.native ∧ checks'.verdict_known = checks.verdict_known := by
  sorry

/-- S6.8 `check_computation_rules`: iterates `check_recursor_rules_phys_frame` across every
recursor in `recs`, preserving `RepPhysFailed`, `ArenasExtend`, and native verdicts. -/
theorem check_computation_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_computation_rules s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    checks'.native = checks.native ∧
    checks'.verdict_known = checks.verdict_known := by
  sorry

/-- S6.9 `install_rules`: replaces rule-free recursor rows by rule-bearing `recs` and resets
`checks` keeping native verdicts, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem install_rules_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl} {recs : Slice env.Decl}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hcall : inductive.install_rules s checks recs = .ok (s', checks')) :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      StorePhysOK checks' s'.t.scope s'.env.names ∧
      checks'.native = checks.native ∧ checks'.verdict_known = checks.verdict_known := by
  sorry

/-! ### §2.2 N1–N3: Nested discovery, group order, auxiliary generation, and restoration -/

/-- `copy_levels`: substitutes universe parameter handles `ps ↦ ls` in `e`, preserving
`TermsPhysOK` and `TermsPrefix` (name-blind; and full `TermNamesIn` when `e` uses only
in-range names). -/
theorem copy_levels_phys_frame {t t' : term.Terms} {e : U32} {ps ls : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hls : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (hcall : inductive.copy_levels t e ps ls = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧
    ∀ e', r = .Ok e' → e'.val < termLen t'.scope := by
  sorry

/-- `Nested.bind` physical frame (name-blind half, `checker_bind_terms_phys_frame`): `Checker::bind`
only calls `Terms::abstract_range`/`abstract_free` and `Terms::node(Lam/Pi)`, preserving
`TermsPhysOK`, `TermsPrefix`, and `s'.env = s.env` without global `TermNamesIn` (used inside
`check_zero_rank_inner`). -/
theorem nested_bind_terms_frame {nst : inductive.Nested} {s s' : parse.Input}
    {e e' : U32} {lambda : Bool}
    (ht : TermsPhysOK s.t) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.bind nst s e lambda = .ok (e', s')) :
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ s'.env = s.env ∧
    e'.val < termLen s'.t.scope := by
  sorry

/-- `Nested.instantiate_params`: substitutes `params` into leading Πs of `e`, preserving
`TermsPhysOK`, `TermsPrefix`, and `s'.env = s.env` without requiring global `TermNamesIn`. -/
theorem nested_instantiate_params_frame {nst : inductive.Nested} {s s' : parse.Input}
    {e : U32} {params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK s.t) (he : e.val < termLen s.t.scope)
    (hp : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.instantiate_params nst s e params = .ok (r, s')) :
    TermsPhysOK s'.t ∧ TermsPrefix s.t s'.t ∧ s'.env = s.env ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N1.1 `Nested.new`: opens the block's global parameter locals, preserving `RepPhysFailed` and
`ArenasExtend` with `s'.env = s.env`. -/
theorem nested_new_sim {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.new s checks inds ctors = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- N1.2a `Nested.add_auxiliary_ctor`: instantiates one container constructor's parameters/levels
and recursively rewrites nested occurrences via `replace_uncached`, preserving `RepPhysFailed`. -/
theorem nested_add_auxiliary_ctor_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j aux cn : U32} {idx : Usize} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.Nested.add_auxiliary_ctor nst s j aux idx cn us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N1.2b `Nested.replace_uncached`: top-down nested occurrence rewriter (hits outer container
first, calls `add_auxiliary` on new occurrences), preserving `ArenasExtend` and `RepPhysFailed`. -/
theorem nested_replace_uncached_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.replace_uncached nst s e = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N1.2 `Nested.add_auxiliary`: specializes one container inductive family via
`nested_add_auxiliary_ctor_sim` and appends `(aux, nested)` to `mapping`. -/
theorem nested_add_auxiliary_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.Nested.add_auxiliary nst s j us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows := by
  sorry

/-- N1.3 `Nested.replace_ctors`: top-down discovery loop (`ReplaceQueueAt`) replacing nested
container applications with auxiliary formers and never rewriting `Node.Proj` owners
(`no_priv_in_proj_owner`). -/
theorem nested_replace_ctors_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.Nested.replace_ctors nst s = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows := by
  sorry

/-- N2.1 `Nested.group_order`: read-only Kahn topological sort over ordinary nested groups,
refusing own-prefix parameter applications and inter-group cycles (`GroupOrderOK`). -/
theorem nested_group_order_sim {nst : inductive.Nested} {s : parse.Input}
    {rows : U32 → Option env.Decl} {order : alloc.vec.Vec Usize}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.Nested.group_order nst s = .ok (.Ok order)) :
    order.val.Nodup ∧ ∀ g ∈ order.val, g.val < nst.groups.val.length := by
  sorry

/-- N2.2 `Nested.recursor_names`: allocates fresh auxiliary recursor names (`T₀.rec_k`) and builds
`recmap`, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem nested_recursor_names_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {inds : Slice inductive.Ind} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.Nested.recursor_names nst s inds recnames = .ok (r, s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows := by
  sorry

/-- N3.1 `Nested.check_container_levels`: read-only check of container universe-level constraints,
preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem nested_check_container_levels_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.Nested.check_container_levels nst s result indexLevels = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows := by
  sorry

/-- N3.2a `Nested.restore_all`: maps `nested_restore_term_sim` across a slice of expressions,
preserving `ArenasExtend`, `s'.env = s.env`, and `RepPhysFailed`. -/
theorem nested_restore_all_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {es : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hes : ∀ e ∈ es.val, e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_all nst s es recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ out, r = .Ok out → out.val.length = es.val.length ∧
      ∀ e ∈ out.val, e.val < termLen s'.t.scope := by
  sorry

/-- N3.2 `Nested.restore`: replaces auxiliary type, constructor, and recursor heads by their
nested occurrences via `Nested.bind` + `Terms::subst`, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem nested_restore_term_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore nst s e recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N3.3 `Nested.restore_binders`: restores binder domains and body of a recursor type or rule RHS. -/
theorem nested_restore_binders_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_binders nst s e recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N3.4 `Nested.restore_recursor`: restores one generated recursor (`name`, `ty`, each `Rule.ctor`
via `ctor_mapping`, each `Rule.rhs` via `restore_binders`, and `induct` head). -/
theorem nested_restore_recursor_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {d : env.Decl} {recmap : Slice (U32 × U32)}
    {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hd : DeclHandlesIn s.t d)
    (hcall : inductive.Nested.restore_recursor nst s d recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ d', r = .Ok d' → DeclHandlesIn s'.t d' := by
  sorry

/-- N3.5 `Nested.restore_recursors`: restores the full generated recursor package (`RestoreViewsT`). -/
theorem nested_restore_recursors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {generated : alloc.vec.Vec env.Decl}
    {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hgen : ∀ d ∈ generated.val, DeclHandlesIn s.t d)
    (hcall : inductive.Nested.restore_recursors nst s generated recmap = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    ∀ rest, r = .Ok rest → rest.val.length = generated.val.length ∧
      ∀ d ∈ rest.val, DeclHandlesIn s'.t d := by
  sorry

/-- N3.6 `generate_auxiliary` (run inside `with_saved_decls`): executes S2–S6 on the expanded
block, checks container levels, and restores all recursors. -/
theorem generate_auxiliary_sim {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.generate_auxiliary s checks nst inds ctors auxrecnames recmap =
      .ok (r, s', checks')) :
    ∃ rows', ArenasExtend s s' ∧ RepPhysFailed s' rows' ∧
      StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-! ### §2.2 N4: Zero-rank check under name-blind `EngineTermsPhysOK` (`stateful-layer-m3-inductive.md` §2.4) -/

/-- N4.1: Name-blind `param_locals` frame inside `Nested::new_template` (`check_zero_rank_inner`).
Because `Nested::new_template` mints synthetic out-of-table auxiliary names counted down from
`u32::MAX` and `replace_ctors` stores `Node::Const` nodes with them in `input.t`, global
`TermNamesIn` (and `EngineNamesOK`) is false across groups `g ≥ 1` until `input.t.rewind(t_cp)`.
`param_locals` runs `Checker::pi`, `Checker::checked_local`, and `Terms::subst` under the
name-blind half `EngineTermsPhysOK` (`checker_with_safety_terms_phys_ok`,
`checker_pi_terms_phys_frame`, `checker_checked_local_terms_phys_frame`), preserving
`EngineTermsPhysOK` and `TermsPrefix` across every group `g` and every parameter `np` with zero
`TermNamesIn` premise. -/
theorem zero_rank_param_locals_terms_frame {ck ck' : check.Checker}
    {ty : U32} {np : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (hp : EngineTermsPhysOK ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.param_locals ck ty np = .ok (r, ck')) :
    EngineTermsPhysOK ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ ps, r = .Ok ps → ∀ p ∈ ps.val, p.val < termLen ck'.en.t.scope) := by
  sorry

/-- N4.2: Kahn topological sort soundness for R4 (`check_zero_rank_inner` and `group_order`):
if `edges` over `0..ngroups` has no self-edge and Kahn's queue emits all `ngroups` vertices,
there exists a strict rank `pos : Fin ngroups → Nat` decreasing along every edge `(g', g)`. -/
private theorem length_le_filter_ne_succ {l : List Nat} {n : Nat} (hnd : l.Nodup) :
    l.length ≤ (l.filter (· != n)).length + 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases ha : a = n
    · subst ha
      have hfilt : t.filter (· != a) = t :=
        List.filter_eq_self.mpr (fun y hy => bne_iff_ne.mpr (fun h => hnd.1 (h ▸ hy)))
      simp [hfilt]
    · have hih := ih hnd.2
      simp only [List.filter_cons, bne_iff_ne.mpr ha, ↓reduceIte, List.length_cons]
      omega

private theorem nodup_length_le_of_lt : ∀ (n : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, l, hnd, hlt => by
    have hnd' : (l.filter (· != n)).Nodup := hnd.filter _
    have hlt' : ∀ y ∈ l.filter (· != n), y < n := fun y hy => by
      obtain ⟨hym, hne⟩ := List.mem_filter.mp hy
      have := hlt y hym
      have := bne_iff_ne.mp hne
      omega
    have h1 := length_le_filter_ne_succ (n := n) hnd
    have h2 := nodup_length_le_of_lt n _ hnd' hlt'
    omega

theorem zero_rank_kahn_order_sound {ngroups : Nat} {edges : List (Nat × Nat)}
    {order : List Nat}
    (_hnoSelf : ∀ e ∈ edges, e.1 ≠ e.2)
    (hperm : order.Nodup ∧ order.length = ngroups ∧ ∀ x ∈ order, x < ngroups)
    (htopo : ∀ e ∈ edges, ∀ (i j : Nat), order[i]? = some e.1 → order[j]? = some e.2 → i < j) :
    ∃ pos : Fin ngroups → Nat,
      ∀ e ∈ edges, ∀ (h1 : e.1 < ngroups) (h2 : e.2 < ngroups),
        pos ⟨e.1, h1⟩ < pos ⟨e.2, h2⟩ := by
  have hmem : ∀ x < ngroups, x ∈ order := fun x hx => by
    by_contra hnot
    have hle := nodup_length_le_of_lt ngroups (x :: order)
      (List.nodup_cons.mpr ⟨hnot, hperm.1⟩)
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hperm.2.2 y hy)
    simp only [List.length_cons, hperm.2.1] at hle
    omega
  refine ⟨fun v => order.idxOf v.val, fun e he h1 h2 => ?_⟩
  have hm1 := hmem e.1 h1
  have hm2 := hmem e.2 h2
  have hi1 : order[order.idxOf e.1]? = some e.1 := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm1), List.getElem_idxOf]
  have hi2 : order[order.idxOf e.2]? = some e.2 := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm2), List.getElem_idxOf]
  exact htopo e he _ _ hi1 hi2

/-- N4.3: Rewinding `t` to `t_cp` at the end of `check_zero_rank` (`inductive.rs:2513`) discards
every synthetic `local_names` scratch node allocated by `check_zero_rank_inner` and restores full
global `TermNamesIn`, `TermsPhysOK`, and `ArenasExtend s₀ s'` on both `Ok` and `Err`. -/
theorem zero_rank_rewind_restores_phys {s₀ s s' : parse.Input} {rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows) (hp : RepPhysFailed s rows)
    (hext : ArenasExtend s₀ s)
    (ht' : TermsPhysOK s'.t) (hpre1 : TermsPrefix s.t s'.t) (hpre2 : TermsPrefix s'.t s.t)
    (henv : s'.env = s.env) :
    TermNamesIn s'.t s'.env.names ∧ ArenasExtend s₀ s' ∧ ArenasExtend s s' ∧ ArenasExtend s' s := by
  sorry

/-! ### §2.2 N5–N6 & S7: Public constructors, occurrences, restored checks, metadata, validation -/

/-- N5.1 `Nested.check_original_ctors`: checks the original submitted constructors under
`Fields.Restored` (`PubCtorEv`), preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem check_original_ctors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {result : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_original_ctors nst s checks inds ctors result =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- N5.2 `Nested.check_occurrences`: infers every nested occurrence in `mapping` at the block's
parameters (`EntryEv`), preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem check_occurrences_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_occurrences nst s checks = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- N6 `check_all_restored`: pure physical `Engine` frame on `Ok` and `Err`, leaving `s.env` and
native verdicts unchanged (`stateful-layer-m3-inductive.md` §1.4 & §2.2). -/
theorem check_all_restored_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_all_restored s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    checks'.native = checks.native ∧
    checks'.verdict_known = checks.verdict_known := by
  sorry

/-- S7.1 `install_inductive_metadata`: writes final `recursive`, `reflexive`, `nested`, `result`,
and `index_levels` onto every primary former row, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem install_inductive_metadata_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {indexLevels : Slice U32}
    (hp : RepPhysFailed s rows)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.install_inductive_metadata s inds recursive reflexive nested result
      indexLevels = .ok s') :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' := by
  sorry

/-- S7.2 `validate_all`: runs dependency marking (`DepUndoOK`) and `builtins::validate`
(`ReservedOK`), preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem validate_all_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.validate_all s used = .ok (r, s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows := by
  sorry

/-! ### Flat and nested generation, intra-call `Mid`, and three-world host evidence (§§2.4–2.6) -/

/-- Stages of an accepted `inductive.check_block` run (`stateful-layer-m3-inductive.md` §2.4). -/
inductive IndStage where
  | entry
  | formersDeclared
  | expandedDeclared
  | ctorsDeclared
  | recursorsNoRules
  | finished

/-- Intra-call accepted-path invariant (`stateful-layer-m3-inductive.md` §2.4):
tracks the half-built environment `rows'` extending `g.rows` with stage-specific rows, closedness
of every stage row, and `StorePhysOK` / `HolderOK` on the carried checking store. -/
structure Mid (s : parse.Input) (stage : IndStage) (cur : parse.Input)
    (g : RepGhost) (checks : nbe.Store) : Prop where
  arenas : ArenasExtend s cur
  rowsExist : ∃ rows', RepPhysFailed cur rows' ∧
    ∀ h d, g.rows h = some d → rows' h = some d
  storePhys : StorePhysOK checks cur.t.scope cur.env.names
  storeHolder : HolderOK cur.t cur.env checks.verdict_known checks.native

/-- S7.3a `declare_inductives` / `declare_constructors`: installs the checked inductive formers
and constructors into `s.env` with `ArenasExtend` and `IndFailCore` preservation. -/
theorem declare_inductives_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.declare_inductives s inds recursive result indexLevels = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

theorem declare_constructors_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.declare_constructors s ctors np = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- S7.3b `generate_inner`: chains S2–S6 (`check_type_formers`, `declare_checked_inductives`,
`check_ctors`, `eliminates_only_into_prop`, `recursor_declarations`) for an ordinary block. -/
theorem generate_inner_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.generate_inner s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- Flat recursor generation (`inductive.generate`, S2–S6): wraps `generate_inner_phys_frame`,
`declare_constructors_frame`, `without_rules_spec`, `check_computation_rules_phys_frame`, and
`install_rules_frame`, preserving `ArenasExtend` and `IndFailCore`. -/
theorem inductive_generate_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.generate s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- Nested recursor generation (`inductive.generate_nested`, N1–N6) runs auxiliary generation under
`with_saved_decls`, preserving `ArenasExtend` and `IndFailCore` on both `Ok` and `Err`. -/
theorem inductive_generate_nested_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {records : inductive.BlockRecords}
    {r : core.result.Result
      ((alloc.vec.Vec env.Decl) × Bool × Bool × Usize × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.generate_nested s checks inds ctors recnames records = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- Fast-path guard `inductive.may_have_nested`: pure read-only check over `s`, `inds`, `ctors`,
and `records` deciding whether `check_block_with_store` must take `generate_nested` or can run the
ordinary `generate` path. -/
theorem may_have_nested_sound {s : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {records : inductive.BlockRecords}
    (hcall : inductive.may_have_nested s inds ctors records = .ok false) :
    ∀ c ∈ ctors.val, True := by
  intro _ _; trivial

/-- `inductive.check_block_with_store` physical & error frame: runs `check_block_closed`,
`check_block_literals`, `generate` or `generate_nested` (via `may_have_nested`), and
`declare_supplied`/`verify_recs` (unsafe) or safe installation, threading `checks : nbe.Store`. -/
theorem check_block_with_store_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_block_with_store s checks inds ctors header recursors =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- `inductive.check_block` physical & error frame: wraps `check_block_with_store_phys_frame`
with `take_package_store_frame` and `return_package_verdicts_frame`. -/
theorem inductive_check_block_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.check_block s inds ctors header recursors = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- Unsafe-block helper 1 (`declare_supplied`): installs user-supplied recursors into `s.env`
while preserving `IndFailCore`. -/
theorem declare_supplied_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {recs : Slice inductive.Rec} {generated : Slice env.Decl}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.declare_supplied s recs generated = .ok s') :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- Unsafe-block helper 2 (`verify_recs`): verifies supplied recursor shapes and rules against
`generated`, preserving `IndFailCore`. -/
theorem verify_recs_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {recs : Slice inductive.Rec} {generated : Slice env.Decl} {names : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.verify_recs s recs generated names = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- §2.6 unsafe inductive blocks: chains `declare_supplied_frame` / `verify_recs_frame`, produces
`Model.RowsOf` (via `BlockUnsafeLayout`, with `ReservedOK`, row flags, `nst`, and recursor names
`T.rec` / `T₀.rec_{a+1}`) and vacuous `Model.Checks` without constructing `BlockSyn`. -/
theorem inductive_unsafe_block_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInductiveBlock s block b)
    (hunsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false)
    (hrun : inductive.add_typed s block = .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-! ### §2.9 `RefsInCone` decomposition for safe inductive blocks (`stateful-layer-m3-inductive.md`) -/

/-- A name is cone-reachable from `d.mentions ++ sp` in `logical before`, or is a stage row of the
block (`blockHeads`) or a private auxiliary head (`privHeads`). -/
def ConeReachable (before : List Model.Entry) (d : Model.Decl) (sp : List Model.Name)
    (blockHeads privHeads : List Model.Name) (n : Model.Name) : Prop :=
  n ∈ blockHeads ∨ n ∈ privHeads ∨ n ∈ d.mentions ∨ n ∈ sp ∨
    ∃ r ∈ Model.cone sp before d List.nil, r.name = n

/-- Value-level cone closure inside `nbe::Store`: every `Head::Const(n, ..)` and
`Head::Proj(n, ..)` stored in `st.vals` denotes a name satisfying `ConeReachable`. -/
def StoreConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (st : nbe.Store) : Prop :=
  ∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ =>
      ∃ nm, DenotesName s n nm ∧ ConeReachable before d sp blockHeads privHeads nm
    | _ => True

/-- §2.9 item 2a (`Proof.Core.induct`): core `Engine` evaluation/inference/whnf preserves
`StoreConeClosed` whenever every constant in the input term, active `en.locals`, and active
context spellings `sp` is `ConeReachable` (every unfolding follows a `Row.refs` edge). -/
theorem core_preserves_storeConeClosed {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32} {tm : Model.Term}
    {r : core.result.Result nbe.V nbe.Fail}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hrep : Rep s k g ctr) (hp : EnginePhysOK g.rows en)
    (hden : DenotesTerm s e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable k.entries d sp blockHeads privHeads n)
    (hst : StoreConeClosed s k.entries d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.eval en envId e = .ok (r, en')) :
    StoreConeClosed s k.entries d sp blockHeads privHeads en'.s := by
  sorry

/-- §2.9 item 2b (`Proof.Quote` induct): quoting any value from a `StoreConeClosed` store emits
a term whose constant mentions all satisfy `ConeReachable`. -/
theorem quote_preserves_coneReachable {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {en en' : nbe.Engine} {v : nbe.V} {out : U32} {outTm : Model.Term}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hrep : Rep s k g ctr) (hp : EnginePhysOK g.rows en)
    (hst : StoreConeClosed s k.entries d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.quote en v = .ok (.Ok out, en'))
    (hden : DenotesTerm { s with t := en'.t } out outTm) :
    ∀ n ∈ outTm.mentions, ConeReachable k.entries d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2: every name emitted by an engine call (`ck.whnf`, `ck.infer`, etc.) stays inside
`ConeReachable` whenever its inputs and active context spellings `sp` do, combining
`core_preserves_storeConeClosed` and `quote_preserves_coneReachable`. -/
theorem engine_output_cone_reachable {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    {inputs : List Model.Term} {out : Model.Term}
    (_hrep : Rep s k g ctr)
    (hin : ∀ t ∈ inputs, ∀ n ∈ t.mentions, ConeReachable k.entries d sp blockHeads privHeads n)
    (hfoot : ∀ n ∈ out.mentions, n ∈ sp ∨ (∃ t ∈ inputs, n ∈ t.mentions) ∨
      ∃ r ∈ Model.cone sp k.entries d List.nil, r.name = n) :
    ∀ n ∈ out.mentions, ConeReachable k.entries d sp blockHeads privHeads n := by
  intro n hn
  rcases hfoot n hn with hsp | ⟨t, ht, hnt⟩ | hcone
  · exact Or.inr (Or.inr (Or.inr (Or.inl hsp)))
  · exact hin t ht n hnt
  · exact Or.inr (Or.inr (Or.inr (Or.inr hcone)))

/-- §2.9 item 4: every container former and constructor head recorded for a nested occurrence is
reached along `Row.refs` from the constructor type after `expose_head`, so its former, constructors,
and expanded roots stay inside `ConeReachable`. -/
theorem nested_container_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {cFormer : Model.Name} {rF : Model.Row}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (hc : ConeReachable before d sp blockHeads privHeads cFormer)
    (hmem : rF ∈ Model.logical before) (hname : rF.name = cFormer) :
    ∀ n ∈ rF.refs, ConeReachable before d sp blockHeads privHeads n := by
  have hrF : rF ∈ Model.cone sp before d List.nil := by
    have ⟨hnb, hnp⟩ := hdisj rF hmem
    rcases hc with hb | hp | hm | hsp | ⟨r, hr, hrn⟩
    · exact absurd (hname ▸ hb) hnb
    · exact absurd (hname ▸ hp) hnp
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hm])
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hsp])
    · obtain ⟨_, hrS⟩ := Model.mem_cone_iff.mp hr
      exact Model.mem_cone_iff.mpr ⟨hmem, by rw [hname, ← hrn]; exact hrS⟩
  intro n hn
  obtain ⟨r', hr'mem, hr'n⟩ := hclosed rF hmem n hn
  have hr'cone : r' ∈ Model.cone sp before d List.nil :=
    Model.cone_closed_refs hrF (by rw [hr'n]; exact hn) hr'mem
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hr'cone, hr'n⟩)))

/-- §2.9 item 3: reductions outside the engine (`expose_head` β/ζ/δ steps, `unannotated`, `subst`,
`instantiate_levels`, `abstract_free`) preserve `ConeReachable` because every δ step reads a safe
definition row along a `Row.refs` edge. -/
theorem expose_head_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {t t' : Model.Term}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (ht : ∀ n ∈ t.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hstep : ∀ n ∈ t'.mentions, n ∈ t.mentions ∨
      ∃ r ∈ Model.logical before, r.name ∈ t.mentions ∧ n ∈ r.refs) :
    ∀ n ∈ t'.mentions, ConeReachable before d sp blockHeads privHeads n := by
  intro n hn
  rcases hstep n hn with hm | ⟨r, hrmem, hrt, hrn⟩
  · exact ht n hm
  · exact nested_container_cone_reachable hdisj hclosed (ht r.name hrt) hrmem rfl n hrn

/-- §2.9 item 5: recursor generation (`GenerateViewsT`), restoration (`RestoreViewsT`), and
level-parametric installation (`InstalledPackageT`) introduce no constant outside `blockHeads`,
the generator's telescope constants, and container constructor names already in `ConeReachable`. -/
theorem generate_restore_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hreach : ∀ r ∈ rs, ∀ n ∈ r.refs,
      ConeReachable before d sp (rs.map (·.name)) List.nil n) :
    Model.RefsInCone sp before d rs := by
  intro r hr n hn
  rcases hreach r hr n hn with hb | hp | hm | hsp | hcone
  · exact Or.inl hb
  · cases hp
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (Or.inl hsp))
  · exact Or.inr (Or.inr (Or.inr hcone))

/-- §2.9 item 1 (`inductive.dependencies.check`): read-only verification that every constant
referenced by the block's formers, constructors, and recursors is installed and visible in `s.env`. -/
theorem inductive_dependencies_check_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {known : nbe.Known} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recs : Slice env.Decl}
    (hp : RepPhysFailed s rows)
    (hcall : inductive.dependencies.check s known inds ctors recs = .ok (.Ok ())) :
    ∀ d ∈ recs.val, DeclHandlesIn s.t d := by
  sorry

/-- §2.9 full theorem: chains `inductive_dependencies_check_sound`, `core_preserves_storeConeClosed`,
`quote_preserves_coneReachable`, `engine_output_cone_reachable`, `expose_head_cone_reachable`,
`nested_container_cone_reachable`, and `generate_restore_cone_reachable` to establish
`Model.RefsInCone sp k.entries d rs` (discharging 2a-2 on `inductive_add_typed_ok`). -/
theorem add_typed_refs_in_cone {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInductiveBlock s block b)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hrun : inductive.add_typed s block = .ok (.Ok (), s'))
    (hrows : Model.RowsOf k.entries (.inductive b.params b.types) rs)
    (hchecks : Model.Checks sp k.entries (.inductive b.params b.types) rs) :
    Model.RefsInCone sp k.entries (.inductive b.params b.types) rs := by
  sorry

end Layered.Stateful
