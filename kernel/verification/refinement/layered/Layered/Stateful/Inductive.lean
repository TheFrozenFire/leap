import Layered.Stateful.Declare

/-!
# Milestone 3 inductive block decomposition (`inductive.rs`, `stateful-layer-m3-inductive.md`)

Decomposes `inductive.add_typed` (`Declare.lean`) into the routine stage-by-stage lemmas of
`stateful-layer-m3-inductive.md` §§1.4–2.6:
- `parse.Input.finish_package` (package store reset / verdict retention on `Ok`, `IndFailCore` on `Err`);
- `parse.Input.with_saved_decls` (restoring `env.decls` and refreshing context on `Ok`, folding inner
  journal / keeping debris and `IndFailCore` on `Err`);
- `inductive.check_all_restored` and `inductive.check_computation_rules` (pure physical `Engine`
  frames on `Ok` and `Err`, leaving `env` and verdicts unchanged);
- `inductive.check_block_closed` and `inductive.check_block_literals`;
- `inductive.generate` (flat route) and `inductive.generate_nested` (nested route, including
  `with_saved_decls` wrapper);
- `inductive.check_block` (package verdict setup, closed/literal checks, flat/nested generation,
  final `finish_package` and `BlockRows`/`BlockCheckEv` assembly).

Re-pin note (`kernel/src` at `c34cd01426`): S3 replaces `s.checks : Store` + `finish_package` with
`s.package_verdicts` + `take_package_store`/`stage_store`/`return_package_verdicts`, and `c34cd01426`
adds `check_zero_rank` (rewinding scratch terms without writing rows) and `may_have_nested` /
`nested_container_hit` routing.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### Package finalization and local declaration save/restore (`stateful-layer-m3-inductive.md` §§1.4–1.5) -/

/-- `finish_package` resets `s.checks` (keeping `native` and `verdict_known`), preserves
`ArenasExtend`, restores `RepCaches.checksShape`/`checksHolder` on `.Ok ()`, and preserves
`IndFailCore` on `.Err _`. -/
theorem finish_package_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {res r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.finish_package s res = .ok (r', s')) :
    r' = res ∧ s'.t = s.t ∧ s'.env = s.env ∧
    (∀ rows, RepPhysFailed s rows → RepPhysFailed s' rows) ∧
    (IndFailCore s₀ k g ctr s → IndFailCore s₀ k g ctr s') := by
  sorry

/-- Active local-save predicate while `with_saved_decls` runs `f` (`stateful-layer-m3-inductive.md` §1.5):
`s₁` has `transaction_failed = true` (via `guarded`), `decls` held by one local save, and exact
initial arenas/marks of `s`. -/
def SavedDeclsActive (s s₁ : parse.Input) : Prop :=
  s₁.transaction_failed = true ∧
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
        ∃ rows₂, EnvRows s₂.env rows₂ ∧ NameKeysOK s₂.env ∧ TermsPhysOK s₂.t ∧
          TermNamesIn s₂.t s₂.env.names ∧ EnvNamesIn rows₂ (arenaLen s₂.env.names) ∧
          EnvHandlesIn s₂.t rows₂ ∧ QuotKindValid rows₂ ∧
          RepRowsForward s₂ k { g with rows := rows₂ })
    (hcall : parse.Input.with_saved_decls inst s f = .ok (.Err err, s')) :
    IndFailCore s₀ k g ctr s' := by
  sorry

/-! ### Intra-block validation stages (pure physical `Engine` frames, `stateful-layer-m3-inductive.md` §1.4) -/

/-- `check_all_restored` runs only `Checker` checks over `restored` without writing `env` or native
verdicts; preserves `TermsPhysOK`, `TermNamesIn`, `ArenasExtend`, and `IndFailCore` on `Ok` and `Err`. -/
theorem check_all_restored_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {restored : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hrest : ∀ d ∈ restored.val,
      DeclNamesIn (arenaLen s.env.names) d ∧ DeclHandlesIn s.t d)
    (hcall : inductive.check_all_restored s restored = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- `check_computation_rules` runs only `Checker` definitional-equality checks over generated
recursor rules without writing `env` or native verdicts; preserves `ArenasExtend` and `IndFailCore`. -/
theorem check_computation_rules_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {recs : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hrecs : ∀ d ∈ recs.val,
      DeclNamesIn (arenaLen s.env.names) d ∧ DeclHandlesIn s.t d)
    (hcall : inductive.check_computation_rules s recs = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- `check_block_closed` reads `s.t` without mutating `s` and checks that every former/constructor
type in the block is closed. -/
theorem check_block_closed_sound {s : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    (hcall : inductive.check_block_closed s inds ctors recs = .ok (.Ok ())) :
    (∀ ind ∈ inds.val, TermClosed s.t ind.d.ty) ∧
    (∀ ct ∈ ctors.val, TermClosed s.t ct.d.ty) := by
  sorry

/-- `check_block_literals` mutates at most `s.string_package` (preserving `Rep` and `IndFailCore`),
leaving `t` and `env` unchanged. -/
theorem check_block_literals_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recs : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : inductive.check_block_literals s inds ctors recs = .ok (r, s')) :
    Rep s' k g ctr ∧ s'.t = s.t ∧ s'.env = s.env := by
  sorry

/-! ### Flat and nested generation (`generate`, `generate_nested`, `check_block`) -/

/-- Flat recursor generation (`inductive.generate`) preserves `ArenasExtend` and `IndFailCore` on
both `Ok` and `Err`, and on `Ok` returns well-bounded recursor rows (`DeclNamesIn`, `DeclHandlesIn`). -/
theorem inductive_generate_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.generate s inds ctors recnames = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- Nested recursor generation (`inductive.generate_nested`) runs auxiliary generation under
`with_saved_decls`, preserving `ArenasExtend` and `IndFailCore` on both `Ok` and `Err`, and
restoring `env.decls` to the pre-call rows on `Ok`. -/
theorem inductive_generate_nested_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {records : inductive.BlockRecords}
    {r : core.result.Result
      ((alloc.vec.Vec env.Decl) × Bool × Bool × Usize × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.generate_nested s inds ctors recnames records = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- `inductive.check_block` physical & error frame: on `.Err _`, preserves `IndFailCore` (which
`add_typed_err` hands straight to `transaction_result`); on `.Ok ()`, preserves `ArenasExtend`
and leaves `s'` physically well-formed with all block rows installed. -/
theorem inductive_check_block_phys_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : inductive.check_block s inds ctors header recursors = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  sorry

end Layered.Stateful
