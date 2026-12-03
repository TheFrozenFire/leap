import Layered.Check.M4Views
import Layered.Check.FootprintRestrict

/-!
# M4 Part I (Step 5): Native Module Artifacts — Checkpoints, Writer Fidelity, and Non-Order-Preserving Replay

Implements Step 5 of `ideas/m4-entry-points-and-footprint.md` Part I over the transparent
extracted artifact functions in `Kernel/Funs.lean`:

1. **`ModuleViews` transaction framing & `M4InputCoupled` rollback bridge:**
   - `views_clear_view_spec`, `views_begin_spec`, `views_commit_spec`, `views_rollback_no_mod`,
   - `m4_input_rollback_coupled`: lifts `Transaction.lean`'s `input_rollback_world` to full
     `M4InputCoupled`, `WorldAgreesC`, and `EnvJournaled` restoration,
   - `rollback_module_artifact_coupled`: exact two-stage rollback (`checkpoint.module`, then
     `checkpoint.publication`) restoring the pre-`begin_module_artifact` state and popping both
     journal frames,
   - `commit_artifact_checkpoint_coupled`: commits or rolls back an artifact checkpoint.
2. **Artifact entry (`open_module_artifact`, `begin_module_artifact`):**
   - `open_module_artifact_coupled`: refusal framing (`transaction_ready`, `!in_module`,
     `native_module_name`, `!has_unowned_declarations`), nested `publication` + `module`
     checkpoints, `enter_module_view` integration, and rollback on failure,
   - `begin_module_artifact_coupled`: proves `ensure_publishes` refuses root inputs
     (`inp.root = true`) with `inp' = inp` before resolving imports or touching any state.
3. **Artifact commit (`commit_hashed_artifact`) & Theorem II.A writer-slice fidelity:**
   - `views_insert_artifact_coupled` and `views_take_installed_blocks_coupled`,
   - `commit_hashed_artifact_coupled`: `owns_checkpoint` refusal (`inp' = inp`), toolchain and
     `artifact_commit_imports` refusal with `rollback_module_artifact`, module checkpoint commit,
     `encode`, `views.artifacts` registration, and publication checkpoint commit/rollback,
   - `artifact_writer_slice_sound`: connects a settled writer `RawOpTrace` at a committed artifact
     cut and its pre-erasure dependency-closed `Keep : Occurrence → Bool` via Theorem II.A
     (`footprint_structural_restriction`) to a concrete well-formed thinned `(ζ', E', ι : SigsEmb ζ' ζ, B')`
     with `EnvSub E' E ι` and `EnvMap E' E ι.toHeadRen`, unaffected by `sorryAx` outside `Keep`.
4. **Non-order-preserving replay transport (`EnvMap` / `DefeqR.mapHead`) & `import_hashed_artifact`:**
   - `DeltaEntries` / `DeltaWF` and `replay_delta_envMap_sound`: transports any well-formed section
     delta along an arbitrary (possibly non-order-preserving) `EnvMap E_dep E_recv ρ` into a genuine
     extension `E_out` of `E_recv` with `EnvWF E_out`, prefix `E_recv.as ⟶ E_out.as`, extended
     `EnvMap E_src E_out ρ'`, and full `DefeqR` transport,
   - `replay_swap_independent_modules`: concrete bidirectional `EnvMap` transport between opposite
     import orders `E₀ + A + B` and `E₀ + B + A`,
   - `import_hashed_artifact_coupled`: hash-mismatch refusal (`inp' = inp` before touching state),
     `resolve_imports`/`manifest.read` refusal (`inp' = inp`), and full `open_module_artifact` →
     `replay` → `commit_artifact_checkpoint` → `views.artifacts` registration → publication commit
     (and rollback on failure).
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-! ### 1. `ModuleViews` Transaction Helpers & `M4InputCoupled` Rollback Bridge -/

private theorem map_default_len_zero {m : storage.Map U32 U32}
    (h : storage.Map.Insts.CoreDefaultDefault.default U32 U32 = Result.ok m) :
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash m = Result.ok 0#usize := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨hs, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold storage.Map.impl.len
  simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  rfl

/-- `ModuleViews.clear_view` resets `local` to length 0 while keeping `current` and
`partial_definitions` unchanged. -/
theorem views_clear_view_spec {v v' : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.clear_view v = Result.ok v') :
    v'.current = v.current ∧
    v'.partial_definitions = v.partial_definitions ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash v'.«local» = Result.ok 0#usize := by
  unfold parse.views.ModuleViews.clear_view at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
    exact ⟨rfl, rfl, map_default_len_zero hm⟩
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    split at h1
    · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
      exact ⟨rfl, rfl, map_default_len_zero hm⟩
    · obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
      cases Result.ok_injective h2
      exact ⟨rfl, rfl, map_default_len_zero hm⟩

/-- `ModuleViews.begin` preserves `current`, `local`, `partial_definitions`, `base`, and `identities`
and records `mark.current = v.current`. -/
theorem views_begin_spec {v v' : parse.views.ModuleViews} {mk : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = Result.ok (mk, v')) :
    mk.current = v.current ∧ v'.current = v.current ∧
    v'.«local» = v.«local» ∧ v'.partial_definitions = v.partial_definitions ∧
    v'.base = v.base ∧ v'.identities = v.identities := by
  unfold parse.views.ModuleViews.begin at h
  iterate 9 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ModuleViews.commit` closes a view when `mark.current = none ∧ v.current.isSome` (clearing
`current` to `none` and resetting `local` to length 0), and keeps `current`, `local`, and
`partial_definitions` unchanged when `v.current = none`. -/
theorem views_commit_spec {v v' : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.commit v mark = Result.ok v') :
    v'.partial_definitions = v.partial_definitions ∧
    (mark.current = none →
      v'.current = none ∧
      (v.current = none → v'.«local» = v.«local») ∧
      (v.current.isSome = true →
        storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash v'.«local» = Result.ok 0#usize)) := by
  unfold parse.views.ModuleViews.commit at h
  iterate 7 obtain ⟨_, -, h⟩ := bind_eq_ok h
  by_cases hm : core.option.Option.is_none mark.current = true
  · simp only [hm, ↓reduceIte] at h
    by_cases hv : core.option.Option.is_some v.current = true
    · simp only [hv, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨hcur, hpd, hloc⟩ := views_clear_view_spec h
      refine ⟨hpd, fun _ => ⟨hcur, ?_, fun _ => hloc⟩⟩
      intro hvn; rw [hvn] at hv; cases hv
    · have hvF : core.option.Option.is_some v.current = false := by
        cases hc : core.option.Option.is_some v.current <;> simp_all
      have hvn : v.current = none := by
        cases hc : v.current with
        | none => rfl
        | some _ => simp [hc, core.option.Option.is_some] at hvF
      simp only [hvF, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨rfl, fun _ => ⟨hvn, fun _ => rfl, fun hvs => by rw [hvn] at hvs; cases hvs⟩⟩
  · have hmF : core.option.Option.is_none mark.current = false := by
      cases hc : core.option.Option.is_none mark.current <;> simp_all
    simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨rfl, fun hmn => by rw [hmn] at hmF; cases hmF⟩

/-- `ModuleViews.rollback` to a mark taken outside a view (`mark.current = none`) leaves no active
view (`v'.current = none`), empties `partial_definitions`, and resets `local` to length 0. -/
theorem views_rollback_no_mod {v v' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark}
    (hm : mark.current = none)
    (h : parse.views.ModuleViews.rollback v t ev mark = Result.ok v') :
    v'.current = none ∧
    v'.partial_definitions.val = [] ∧
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash v'.«local» = Result.ok 0#usize := by
  unfold parse.views.ModuleViews.rollback at h
  iterate 13 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨v1, v2⟩, hv12, h⟩ := bind_eq_ok h
  have hv2Empty : v2.val = [] := by
    simp only [hm, core.option.Option.is_none, Option.isNone, ↓reduceIte] at hv12
    obtain ⟨_, -, hv12⟩ := bind_eq_ok hv12
    obtain ⟨v4, hv4, hv12⟩ := bind_eq_ok hv12
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hv12)
    unfold alloc.vec.Vec.clear at hv4
    cases Result.ok_injective hv4; rfl
  obtain ⟨self1, hcv, h⟩ := bind_eq_ok h
  obtain ⟨hcur1, hpd1, hloc1⟩ := views_clear_view_spec hcv
  have hcurNone : self1.current = none := hcur1.trans hm
  have hs : core.option.Option.is_some self1.current = false := by rw [hcurNone]; rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  cases Result.ok_injective h
  exact ⟨hcurNone, by rw [hpd1]; exact hv2Empty, hloc1⟩

private theorem recheck_frame_fields {inp inp' : parse.Input} {batch : parse.PendingBatch}
    {seen : Slice Bool} {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (h : parse.Input.recheck inp batch seen before = Result.ok (o, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.recheck at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, _⟩, -, h⟩ := bind_eq_ok h
  cases r with
  | Ok _ =>
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | Err _ =>
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem release_batch_frame_fields {inp inp' : parse.Input} {batch : parse.PendingBatch}
    (h : parse.Input.release_batch inp batch = Result.ok inp') :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.release_batch at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem settle_batch_frame_fields {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.settle_batch inp = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.settle_batch at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, batch1, verdict⟩, hbr, h⟩ := bind_eq_ok h
  have h1 : self1.root = inp.root ∧ self1.context = inp.context ∧ self1.generations = inp.generations ∧
      self1.views = inp.views ∧ self1.transaction = inp.transaction := by
    split at hbr
    · split at hbr
      · iterate 3 obtain ⟨_, -, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨⟨self2, _, _⟩, hbr2, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        split at hbr2
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · split at hbr2
          · split at hbr2
            · obtain ⟨⟨_, self3⟩, hrec, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨_, -, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              obtain ⟨hr, hc, hg, hv, ht⟩ := recheck_frame_fields hrec
              exact ⟨hr, hc, hg, hv, ht⟩
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
            exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases batch1 with
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | some batch2 =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hr2, hc2, hg2, hv2, ht2⟩ := release_batch_frame_fields hrel
    exact ⟨hr2.trans h1.1, hc2.trans h1.2.1, hg2.trans h1.2.2.1, hv2.trans h1.2.2.2.1, ht2.trans h1.2.2.2.2⟩

private theorem finish_frame_fields {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.finish at h
  obtain ⟨⟨_, self1⟩, hsb, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hr, hc, hg, hv, ht⟩ := settle_batch_frame_fields hsb
  exact ⟨hr, hc, hg, hv, ht⟩

private theorem join_abandoned_loop_frame_fields :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (inp inp' : parse.Input),
      parse.Input.join_abandoned_loop iter inp = Result.ok inp' →
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter inp inp' h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  | some _ =>
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, store, _, _, _⟩, -, h⟩ := bind_eq_ok h
    cases store with
    | none =>
      have ⟨hv, ht⟩ := ih iter1 _ inp' h
      exact ⟨hv, ht⟩
    | some _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have ⟨hv, ht⟩ := ih iter1 _ inp' h
      exact ⟨hv, ht⟩

private theorem dispatch_loop_frame_fields {W T1 : Type}
    (i1 : core.ops.function.FnOnce W Unit (((core.result.Result Unit (Usize × (error_ast.Error error.Diagnostic))) × nbe.Store × Bool × Bool × (alloc.vec.Vec (Usize × Usize))) × Bool))
    (i2 : core.ops.function.FnMut T1 (Usize × term.Terms × nbe.Store) W) :
    ∀ (iter : core.ops.range.Range Usize) (inp inp' : parse.Input) (work : T1)
      (dispatched : alloc.vec.Vec parse.Dispatched)
      (r : core.result.Result (alloc.vec.Vec parse.Dispatched) String),
      parse.Input.dispatch_loop i1 i2 iter inp work dispatched = Result.ok (r, inp') →
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  partial_induct parse.Input.dispatch_loop
  intro loop ih iter inp inp' work dispatched r h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl⟩
  | some _ =>
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨rr, -, h⟩ := bind_eq_ok h
    cases rr with
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      have ⟨hv, ht⟩ := ih iter1 _ inp' _ _ r h
      exact ⟨hv, ht⟩
    | Err _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨self1, hj, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold parse.Input.join_abandoned at hj
      obtain ⟨it, -, hj⟩ := bind_eq_ok hj
      have ⟨hv, ht⟩ := join_abandoned_loop_frame_fields it _ self1 hj
      exact ⟨hv, ht⟩

private theorem submit_jobs_frame_fields {inp inp' : parse.Input} {budget : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.submit_jobs inp budget = Result.ok (r, inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.submit_jobs at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_eq_ok h
  iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, disp⟩, hdisp, h⟩ := bind_eq_ok h
  have h1 : self1.views = inp.views ∧ self1.transaction = inp.transaction := by
    split at hdisp
    · obtain ⟨⟨_, self2⟩, hd, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      unfold parse.Input.dispatch at hd
      have ⟨hv, ht⟩ := dispatch_loop_frame_fields _ _ _ _ self2 _ _ _ hd
      exact ⟨hv, ht⟩
    · iterate 3 obtain ⟨_, -, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨⟨_, self2⟩, hd, hdisp⟩ := bind_eq_ok hdisp
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hdisp)
      unfold parse.Input.dispatch at hd
      have ⟨hv, ht⟩ := dispatch_loop_frame_fields _ _ _ _ self2 _ _ _ hd
      exact ⟨hv, ht⟩
  cases disp with
  | Ok _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | Err _ =>
    obtain ⟨self2, hrel, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, _, _, hv2, ht2⟩ := release_batch_frame_fields hrel
    exact ⟨hv2.trans h1.1, ht2.trans h1.2⟩

private theorem submit_frame_fields {inp inp' : parse.Input} {budget : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.submit inp budget = Result.ok (r, inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.submit at h
  obtain ⟨⟨r0, self1⟩, hfin, h⟩ := bind_eq_ok h
  have h1 := finish_frame_fields hfin
  cases r0 with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
  | Ok _ =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨h1.2.2.2.1, h1.2.2.2.2⟩
    | false =>
      obtain ⟨⟨_, self2⟩, hsub, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hv2, ht2⟩ := submit_jobs_frame_fields hsub
      exact ⟨hv2.trans h1.2.2.2.1, ht2.trans h1.2.2.2.2⟩

private theorem flush_frame_fields {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.flush inp = Result.ok (r, inp')) :
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction := by
  unfold parse.Input.flush at h
  obtain ⟨rdy, -, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl⟩
  | Ok _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, self1⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨hv1, ht1⟩ := submit_frame_fields hsub
    obtain ⟨⟨r2, c⟩, hand, h⟩ := bind_eq_ok h
    have h2 : c.views = self1.views ∧ c.transaction = self1.transaction := by
      unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand
      obtain ⟨⟨_, _, _⟩, hinner, hand⟩ := bind_eq_ok hand
      cases r1 with
      | Err _ =>
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
        exact ⟨rfl, rfl⟩
      | Ok _ =>
        obtain ⟨⟨_, c2⟩, hcall, hinner⟩ := bind_eq_ok hinner
        unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
        obtain ⟨⟨_, s2⟩, hfin2, hcall⟩ := bind_eq_ok hcall
        have hf2 := finish_frame_fields hfin2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
        simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
        exact ⟨hf2.2.2.2.1, hf2.2.2.2.2⟩
    obtain ⟨res, -, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨h2.1.trans hv1, h2.2.trans ht1⟩
    | false =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨h2.1.trans hv1, h2.2.trans ht1⟩

/-- `parse.transaction.Input.rollback` leaves `inp` completely unchanged on `.Err e`. -/
theorem input_rollback_err_unchanged {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {e : error_ast.Error error.Diagnostic}
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Err e, inp')) :
    inp' = inp := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  | Ok _ =>
    iterate 16 obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1

/-- Extra physical fields preserved/reset by a successful `parse.transaction.Input.rollback`. -/
theorem input_rollback_extra_fields {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    inp'.root = inp.root ∧
    inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧
    inp'.stores.val = [] ∧
    (∀ W' ev', StoreInv W' Ghost.init inp'.checks ev') ∧
    FingerprintsValidFor inp' inp'.fingerprints := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨⟨_, self1⟩, hfin, h⟩ := bind_eq_ok h
    obtain ⟨hroot1, hctx1, hgen1, _, _⟩ := finish_frame_fields hfin
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨self2, hclr, h⟩ := bind_eq_ok h
    have hClrSpec : self2 = { self1 with jobs := v, stores := self2.stores, checks := self2.checks, context_reset := true } ∧
        self2.stores.val = [] ∧ (∀ W' ev', StoreInv W' Ghost.init self2.checks ev') := by
      unfold parse.transaction.Input.clear_checking_stores at hclr
      obtain ⟨sv, hsv, hclr⟩ := bind_eq_ok hclr
      obtain ⟨sc, hsc, hclr⟩ := bind_eq_ok hclr
      cases Result.ok_injective hclr
      have hsvE : sv.val = [] := by unfold alloc.vec.Vec.clear at hsv; cases Result.ok_injective hsv; rfl
      exact ⟨rfl, hsvE, fun W' ev' => (store_default_inv hsc).1⟩
    obtain ⟨hs2Eq, hStE, hChk⟩ := hClrSpec
    obtain ⟨t, -, h⟩ := bind_eq_ok h
    obtain ⟨t1, -, h⟩ := bind_eq_ok h
    obtain ⟨self3, hff, h⟩ := bind_eq_ok h
    have hffSpec : self3 = { self2 with t := t1, fingerprints := self3.fingerprints } ∧
        FingerprintsValidFor self3 self3.fingerprints := by
      unfold declaration.identical.Input.forget_fingerprints at hff
      obtain ⟨f, hf, hff⟩ := bind_eq_ok hff
      cases Result.ok_injective hff
      exact ⟨rfl, FingerprintsValidFor.empty hf⟩
    obtain ⟨hs3Eq, hFp3⟩ := hffSpec
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    obtain ⟨im, -, h⟩ := bind_eq_ok h
    obtain ⟨im1, -, h⟩ := bind_eq_ok h
    obtain ⟨im2, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨iter, v1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨v2, -, h⟩ := bind_eq_ok h
    obtain ⟨v3, -, h⟩ := bind_eq_ok h
    obtain ⟨v4, -, h⟩ := bind_eq_ok h
    obtain ⟨v5, -, h⟩ := bind_eq_ok h
    obtain ⟨mv, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs3Eq, hs2Eq]; exact hroot1
    · rw [hs3Eq, hs2Eq]; exact hctx1
    · rw [hs3Eq, hs2Eq]; exact hgen1
    · rw [hs3Eq]; exact hStE
    · rw [hs3Eq]; exact hChk
    · unfold declaration.identical.Input.forget_fingerprints at hff
      obtain ⟨f, hf, hff⟩ := bind_eq_ok hff
      cases Result.ok_injective hff
      exact FingerprintsValidFor.empty hf

/-- **Headline Theorem (`M4InputCoupled` Rollback Soundness):**
lifts `Transaction.lean`'s `input_rollback_world` to full `M4InputCoupled`, `WorldAgreesC`, and
`EnvJournaled` restoration whenever rolling back to a checkpoint `inpC` taken outside an active
module view (`cp.views.current = none`). -/
theorem m4_input_rollback_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    {inp inpC inp' : parse.Input} {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    {snaps : List env.Environment} {T : M4Target} {hE₀ : EnvWF T.base.E}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (hCC : inpC.env.checking_cache = none)
    (hCCoupled : M4InputCoupled inpC T)
    (hCJobsEmpty : inpC.jobs.val = [])
    (hCWA : WorldAgreesC (staticWorld inpC.t inpC.env inpC.context inpC.context.known) T.base.g T.base.K
      (T.toLogicalWorld inpC hE₀))
    (hrootEq : inp.root = inpC.root)
    (hctxEq : inp.context = inpC.context)
    (hgenGe : inpC.generations.val ≤ inp.generations.val)
    (hpN : arenaVals inpC.t.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpM : arenaVals inpC.t.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpL : arenaVals inpC.t.u.levels <+: arenaVals inp.t.u.levels)
    (hcp : term.Terms.checkpoint inpC.t = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hag0 : EnvAgrees inpC.env e0)
    (hn : cp.names.val = arenaLen inpC.env.names)
    (hNoMod : cp.views.current = none)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    M4InputCoupled inp' T ∧
    WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE₀) ∧
    EnvJournaled inp'.env snaps ∧
    EnvAgrees inp'.env inpC.env ∧
    inp'.pending.val = [] ∧ inp'.jobs.val = [] ∧
    inp'.views.current = none ∧ inp'.views.partial_definitions.val = [] ∧
    inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
    inp'.env.checking_cache = none ∧
    arenaVals inp'.t.scope.nodes = arenaVals inpC.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inpC.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels := by
  obtain ⟨rowsC, hrootC, hokC, hlwC, hinstC, hntC, hEC, hliveC, hgenLeC, hknOKC, _, _, _,
    _, _, _, _, _, hCovC⟩ := hCCoupled
  have hKNewC : nbe.Known.new inpC.env inpC.context = Result.ok inpC.context.known := by
    unfold nbe.Known.new synthetic.known
    simp only [hliveC, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hW, _, hN, hM, hL, _, hagC, hp', hpb', hjb', hvw', hE', hnt', hok', hlw', hinst',
    hj', hcc', htx', htf'⟩ :=
    input_rollback_world hArc hMapErr hp hpb hok hlw hinst hwfN hwfK hokC hlwC hEC hntC hCC
      hpN hpM hpL hcp hj hag0 hn hKNewC h
  obtain ⟨hroot', hctx', hgen', hst', hchk', hfp'⟩ := input_rollback_extra_fields h
  obtain ⟨hcur', hpd', hloc'⟩ := views_rollback_no_mod hNoMod hvw'
  have hctxC : inp'.context = inpC.context := hctx'.trans hctxEq
  have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := by
    rw [hctxC]
    intro o s hm
    have h0 := hknOKC o s hm
    exact (resolve_congr (fun k => nameGet_agree hagC k) inpC.context s).trans h0
  have hC' : M4InputCoupled inp' T := by
    refine ⟨rowsC, hroot'.trans (hrootEq.trans hrootC), hok', hlw', hinst', hnt',
      (by rw [hctxC]; exact hE'), (by rw [hctxC]; exact hliveC),
      (by rw [hctxC, hgen']; exact Nat.le_trans hgenLeC hgenGe), hknOK',
      ⟨fun _ => hpd', fun orig hm => by rw [hpd'] at hm; cases hm⟩,
      fun _ => hloc', hfp', hpb',
      (fun s hs => by rw [hst'] at hs; cases hs), hchk',
      (fun job hj0 => by rw [hjb'] at hj0; cases hj0),
      (fun j1 hj1 => by rw [hjb'] at hj1; cases hj1),
      fun n d hr hu hp0 => by
        rcases hCovC n d hr hu hp0 with hres | ⟨job, hjm, _⟩
        · exact .inl hres
        · rw [hCJobsEmpty] at hjm; cases hjm⟩
  have hWA' : WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE₀) := by
    have hNodesEq : arenaCell inp'.t.scope.nodes = arenaCell inpC.t.scope.nodes :=
      (arenaCell_agree hok'.terms.nodesWF hokC.terms.nodesWF hN.symm).symm
    have hLvlsEq : arenaCell inp'.t.u.levels = arenaCell inpC.t.u.levels :=
      (arenaCell_agree hlw'.mem hlwC.mem hL.symm).symm
    have hLEq : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inpC hE₀ := by
      unfold M4Target.toLogicalWorld M1Target.toLogicalWorld
      rw [hNodesEq, hLvlsEq]
    rw [hctxC, hW, hLEq]; exact hCWA
  exact ⟨hC', hWA', hj', hagC, hp', hjb', hcur', hpd', htx', htf', hcc', hN, hM, hL⟩

/-- **Headline Theorem (`parse.artifact.Input.rollback_module_artifact` Soundness):**
exact two-stage rollback of a module artifact (`checkpoint.module`, then `checkpoint.publication`),
restoring the pre-`begin_module_artifact` `M4InputCoupled` state, `WorldAgreesC`, and popping both
environment journal frames (`snaps ++ [ePub, eMod] → snaps`). -/
theorem rollback_module_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    {inp inpPub inpMod inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {ePub eMod : env.Environment} {snaps : List env.Environment}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    -- Module checkpoint premises (`inpMod`):
    (hModCC : inpMod.env.checking_cache = none)
    (hModCoupled : M4InputCoupled inpMod T)
    (hModJobsEmpty : inpMod.jobs.val = [])
    (hModWA : WorldAgreesC (staticWorld inpMod.t inpMod.env inpMod.context inpMod.context.known) T.base.g T.base.K
      (T.toLogicalWorld inpMod hE₀))
    (hModRoot : inp.root = inpMod.root) (hModCtx : inp.context = inpMod.context)
    (hModGen : inpMod.generations.val ≤ inp.generations.val)
    (hpNMod : arenaVals inpMod.t.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpMMod : arenaVals inpMod.t.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpLMod : arenaVals inpMod.t.u.levels <+: arenaVals inp.t.u.levels)
    (hcpMod : term.Terms.checkpoint inpMod.t = Result.ok cp.module.terms)
    (hagMod : EnvAgrees inpMod.env eMod) (hnMod : cp.module.names.val = arenaLen inpMod.env.names)
    (hNoModMod : cp.module.views.current = none)
    -- Publication checkpoint premises (`inpPub`):
    (hPubCC : inpPub.env.checking_cache = none)
    (hPubCoupled : M4InputCoupled inpPub T)
    (hPubJobsEmpty : inpPub.jobs.val = [])
    (hPubWA : WorldAgreesC (staticWorld inpPub.t inpPub.env inpPub.context inpPub.context.known) T.base.g T.base.K
      (T.toLogicalWorld inpPub hE₀))
    (hPubRoot : inpMod.root = inpPub.root) (hPubCtx : inpMod.context = inpPub.context)
    (hPubGen : inpPub.generations.val ≤ inpMod.generations.val)
    (hpNPub : arenaVals inpPub.t.scope.nodes <+: arenaVals inpMod.t.scope.nodes)
    (hpMPub : arenaVals inpPub.t.scope.«meta» <+: arenaVals inpMod.t.scope.«meta»)
    (hpLPub : arenaVals inpPub.t.u.levels <+: arenaVals inpMod.t.u.levels)
    (hcpPub : term.Terms.checkpoint inpPub.t = Result.ok cp.publication.terms)
    (hagPub : EnvAgrees inpPub.env ePub) (hnPub : cp.publication.names.val = arenaLen inpPub.env.names)
    (hNoModPub : cp.publication.views.current = none)
    -- Journal holds both frames:
    (hj : EnvJournaled inp.env ((snaps ++ [ePub]) ++ [eMod]))
    (h : parse.artifact.Input.rollback_module_artifact inp cp = Result.ok (r, inp')) :
    (r = .Ok () →
      M4InputCoupled inp' T ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀) ∧
      EnvJournaled inp'.env snaps ∧
      EnvAgrees inp'.env inpPub.env ∧
      inp'.pending.val = [] ∧ inp'.jobs.val = [] ∧
      inp'.views.current = none ∧ inp'.views.partial_definitions.val = [] ∧
      inp'.transaction = cp.publication.parent ∧ inp'.transaction_failed = false) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (M4InputCoupled inp' T ∧
       WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
         (T.toLogicalWorld inp' hE₀) ∧
       EnvJournaled inp'.env (snaps ++ [ePub]) ∧
       inp'.transaction = cp.module.parent ∧ inp'.transaction_failed = false)) := by
  unfold parse.artifact.Input.rollback_module_artifact at h
  obtain ⟨⟨r1, self1⟩, hrb1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e1 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have heq := input_rollback_err_unchanged hrb1
    exact ⟨(fun hc => by cases hc), fun _ _ => .inl heq⟩
  | Ok _ =>
    obtain ⟨hC1, hWA1, hj1, _, hp1, _, _, _, htx1, htf1, _, hN1, hM1, hL1⟩ :=
      m4_input_rollback_coupled hArc hMapErr hp hpb hok hlw hinst hwfN hwfK
        hModCC hModCoupled hModJobsEmpty hModWA hModRoot hModCtx hModGen
        hpNMod hpMMod hpLMod hcpMod hj hagMod hnMod hNoModMod hrb1
    obtain ⟨hroot1, hctx1, hgen1, _, _, _⟩ := input_rollback_extra_fields hrb1
    cases r with
    | Err e2 =>
      have heq := input_rollback_err_unchanged h
      subst self1
      exact ⟨(fun hc => by cases hc), fun _ _ => .inr ⟨hC1, hWA1, hj1, htx1, htf1⟩⟩
    | Ok _ =>
      obtain ⟨_, _, hok1, hlw1, hinst1, hnt1, _, _, _, _, _, _, _, hpb1, _, _, _, _, _⟩ := hC1
      obtain ⟨hC2, hWA2, hj2, hag2, hp2, hjb2, hcur2, hpd2, htx2, htf2, _, _, _, _⟩ :=
        m4_input_rollback_coupled hArc hMapErr hp1 hpb1 hok1 hlw1 hinst1 hnt1.1 hnt1.2.1
          hPubCC hPubCoupled hPubJobsEmpty hPubWA
          (hroot1.trans (hModRoot.trans hPubRoot))
          (hctx1.trans (hModCtx.trans hPubCtx))
          (Nat.le_trans hPubGen (by rw [hgen1]; exact hModGen))
          (by rw [hN1]; exact hpNPub) (by rw [hM1]; exact hpMPub) (by rw [hL1]; exact hpLPub)
          hcpPub hj1 hagPub hnPub hNoModPub h
      exact ⟨fun _ => ⟨hC2, hWA2, hj2, hag2, hp2, hjb2, hcur2, hpd2, htx2, htf2⟩,
        fun _ hc => by cases hc⟩

/-- **Headline Theorem (`parse.artifact.Input.commit_artifact_checkpoint` Frame):**
commits `cp` on `.Ok ()` (closing the module view if `cp.views.current = none`, popping one
environment journal frame, and restoring `inp'.transaction = cp.parent`, `transaction_failed = false`),
or rolls back `cp` on `.Err e`. -/
theorem commit_artifact_checkpoint_frame (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.commit_artifact_checkpoint inp cp = Result.ok (r, inp')) :
    (r = .Ok () →
      ∃ (inp1 inp2 : parse.Input) (closes : Bool),
        parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
        (closes = true ↔ core.option.Option.is_none cp.views.current = true ∧ inp.views.current.isSome = true) ∧
        (closes = true → parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2) ∧
        (closes = false → inp2 = inp1) ∧
        env.Environment.commit_transaction inp2.env = Result.ok inp'.env ∧
        parse.views.ModuleViews.commit inp2.views cp.views = Result.ok inp'.views ∧
        inp'.t = inp2.t ∧ inp'.pending = inp2.pending ∧ inp'.pending_batch = inp2.pending_batch ∧
        inp'.jobs = inp2.jobs ∧ inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
        (∀ snaps e0, EnvJournaled inp2.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps)) ∧
    (∀ e, r = .Err e →
      ∃ self1 e1 r1,
        parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Err e1, self1) ∧
        parse.transaction.Input.rollback self1 cp = Result.ok (r1, inp')) := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at h
  obtain ⟨⟨rc, self1⟩, hcc, h⟩ := bind_eq_ok h
  cases rc with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨inp1, inp2, closes, hfl, hcl, hclT, hclF, hcmE, hcmV, ht, hp, hpb, hjb, htx, htf⟩ :=
      input_commit_frame hcc
    refine ⟨fun _ => ⟨inp1, inp2, closes, hfl, hcl, hclT, hclF, hcmE, hcmV, ht, hp, hpb, hjb, htx, htf,
      fun snaps e0 hj => (env_commit_journaled hArc hj hcmE).1⟩, fun _ hc => by cases hc⟩
  | Err e1 =>
    obtain ⟨⟨r1, self2⟩, hrb, h⟩ := bind_eq_ok h
    cases r1 with
    | Ok _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Ok (), hcc, hrb⟩⟩
    | Err e2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Err e2, hcc, hrb⟩⟩

/-! ### 2. `open_module_artifact` and `begin_module_artifact` -/

private theorem in_module_spec (inp : parse.Input) :
    parse.views.Input.in_module inp = Result.ok inp.views.current.isSome := by
  unfold parse.views.Input.in_module
  cases inp.views.current <;> rfl

/-- **Headline Theorem (`parse.artifact.Input.open_module_artifact` Framing & Soundness):**
enforces `transaction_ready`, `!in_module`, registered `native_module_name`, and
`!has_unowned_declarations` before touching state (`inp' = inp`), opens nested `publication` and
`module` checkpoints, enters the module view (`enter_module_view_coupled`), and rolls back on
any post-checkpoint failure. -/
theorem open_module_artifact_frame
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.open_module_artifact inp module imports = Result.ok (r, inp')) :
    (inp.transaction_failed = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (inp.views.current.isSome = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      ∃ self1 self2,
        inp.transaction_failed = false ∧
        inp.views.current = none ∧
        cp.toolchain = module.toolchain ∧
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        parse.views.Input.enter_module_view self2 module.index module.name
          (alloc.vec.Vec.deref imports.direct) module.partial_axioms = Result.ok (.Ok (), inp') ∧
        cp.publication.views.current = none ∧
        cp.module.views.current = none ∧
        cp.publication.parent = inp.transaction ∧
        cp.module.parent = some cp.publication.owner ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.views.current.isSome = true) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ e1, parse.transaction.Input.checkpoint inp = Result.ok (.Err e1, inp')) ∨
      (∃ pub self1 self2 e2 r3,
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok pub, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Err e2, self2) ∧
        parse.transaction.Input.rollback self2 pub = Result.ok (r3, inp')) ∨
      (∃ cp self1 self2 self3 e3 r4,
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        parse.views.Input.enter_module_view self2 module.index module.name
          (alloc.vec.Vec.deref imports.direct) module.partial_axioms = Result.ok (.Err e3, self3) ∧
        parse.artifact.Input.rollback_module_artifact self3 cp = Result.ok (r4, inp'))) := by
  unfold parse.artifact.Input.open_module_artifact at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  have hrdySpec : (inp.transaction_failed = true → ∃ e, rdy = .Err e) ∧
      (rdy = .Ok () → inp.transaction_failed = false) := by
    unfold parse.transaction.Input.transaction_ready at hrdy
    by_cases htf : inp.transaction_failed = true
    · simp only [htf, ↓reduceIte] at hrdy
      obtain ⟨_, -, hrdy⟩ := bind_eq_ok hrdy
      cases Result.ok_injective hrdy
      exact ⟨fun _ => ⟨_, rfl⟩, fun hc => by cases hc⟩
    · have htfF : inp.transaction_failed = false := by cases hc : inp.transaction_failed <;> simp_all
      simp only [htfF, Bool.false_eq_true, ↓reduceIte] at hrdy
      cases Result.ok_injective hrdy
      exact ⟨(fun hc => by rw [htfF] at hc; cases hc), fun _ => htfF⟩
  cases rdy with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, fun _ => ⟨⟨e, rfl⟩, rfl⟩,
      (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  | Ok _ =>
    have htfF := hrdySpec.2 rfl
    rw [in_module_spec, bind_ok] at h
    by_cases hcur : inp.views.current.isSome = true
    · simp only [hcur, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by rw [htfF] at hc; cases hc), fun _ => ⟨⟨_, rfl⟩, rfl⟩,
        (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
    · have hcurF : inp.views.current.isSome = false := by cases hc : inp.views.current.isSome <;> simp_all
      have hcurNone : inp.views.current = none := by
        cases hc : inp.views.current with
        | none => rfl
        | some _ => simp [hc] at hcurF
      simp only [hcurF, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
          (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
      | false =>
        obtain ⟨b2, -, h⟩ := bind_eq_ok h
        cases b2 with
        | true =>
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
            (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
        | false =>
          obtain ⟨⟨r1, self1⟩, hcp1, h⟩ := bind_eq_ok h
          cases r1 with
          | Err e1 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
              (fun _ hc => by cases hc), fun _ _ => .inr (.inl ⟨e1, hcp1⟩)⟩
          | Ok pub =>
            obtain ⟨⟨r2, self2⟩, hcp2, h⟩ := bind_eq_ok h
            cases r2 with
            | Err e2 =>
              obtain ⟨⟨r3, self3⟩, hrb3, h⟩ := bind_eq_ok h
              cases r3 with
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                  (fun _ hc => by cases hc), fun _ _ => .inr (.inr (.inl ⟨pub, self1, self2, e2, .Ok (), hcp1, hcp2, hrb3⟩))⟩
              | Err e3 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                  (fun _ hc => by cases hc), fun _ _ => .inr (.inr (.inl ⟨pub, self1, self2, e2, .Err e3, hcp1, hcp2, hrb3⟩))⟩
            | Ok modCp =>
              obtain ⟨⟨r3, self3⟩, hemv, h⟩ := bind_eq_ok h
              cases r3 with
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨inpA, hflA, _, _, _, hvb1, hpar1, htx1, _, _, _, _⟩ := input_checkpoint_frame hcp1
                obtain ⟨inpB, hflB, _, _, _, hvb2, hpar2, htx2, _, _, _, _⟩ := input_checkpoint_frame hcp2
                have hflA_cur : inpA.views.current = none := by
                  have hcur_eq := flush_preserves_views_current hflA
                  exact hcur_eq.trans hcurNone
                have hflA_tx : inpA.transaction = inp.transaction := flush_preserves_transaction hflA
                obtain ⟨hmk1, hv1Cur, _, _, _, _⟩ := views_begin_spec hvb1
                have hflB_cur : inpB.views.current = none := by
                  have hcur_eq := flush_preserves_views_current hflB
                  exact hcur_eq.trans (hv1Cur.trans hflA_cur)
                have hflB_tx : inpB.transaction = some pub.owner := (flush_preserves_transaction hflB).trans htx1
                obtain ⟨hmk2, hv2Cur, _, _, _, _⟩ := views_begin_spec hvb2
                have hemvTx : self3.transaction = self2.transaction ∧ self3.views.current.isSome = true := by
                  -- Direct extraction from `enter_module_view` on `.Ok ()`:
                  unfold parse.views.Input.enter_module_view at hemv
                  have htx2None : core.option.Option.is_none self2.transaction = false := by rw [htx2]; rfl
                  have hcur2Some : core.option.Option.is_some self2.views.current = false := by
                    rw [hv2Cur.trans hflB_cur]; rfl
                  simp only [htx2None, hcur2Some, Bool.false_eq_true, ↓reduceIte] at hemv
                  obtain ⟨_, -, hemv⟩ := bind_eq_ok hemv
                  obtain ⟨s0, hs0, hemv⟩ := bind_eq_ok hemv
                  cases s0 with
                  | inr p =>
                    have hErr : ∃ e, p.1 = .Err e := by
                      split at hs0
                      · cases Result.ok_injective hs0
                      · obtain ⟨b3, -, hs0⟩ := bind_eq_ok hs0
                        cases b3 with
                        | false =>
                          obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0
                          cases Sum.inr.inj (Result.ok_injective hs0); exact ⟨_, rfl⟩
                        | true =>
                          obtain ⟨b4, -, hs0⟩ := bind_eq_ok hs0
                          cases b4 with
                          | false =>
                            obtain ⟨_, -, hs0⟩ := bind_eq_ok hs0
                            cases Sum.inr.inj (Result.ok_injective hs0); exact ⟨_, rfl⟩
                          | true => cases Result.ok_injective hs0
                    obtain ⟨_, he⟩ := hErr
                    have h1 := (Prod.mk.inj (Result.ok_injective hemv)).1
                    rw [he] at h1; cases h1
                  | inl _ =>
                    obtain ⟨_, -, hemv⟩ := bind_eq_ok hemv
                    obtain ⟨b3, -, hemv⟩ := bind_eq_ok hemv
                    cases b3 with
                    | true =>
                      obtain ⟨_, -, hemv⟩ := bind_eq_ok hemv
                      cases (Prod.mk.inj (Result.ok_injective hemv)).1
                    | false =>
                      obtain ⟨⟨rAdd, mv⟩, hadd, hemv⟩ := bind_eq_ok hemv
                      cases rAdd with
                      | Err _ => cases (Prod.mk.inj (Result.ok_injective hemv)).1
                      | Ok val =>
                        obtain ⟨⟨r1, mv1, ev1⟩, hselPart, hemv⟩ := bind_eq_ok hemv
                        have hmv1Cur : mv1.current = some val := by
                          unfold parse.views.ModuleViews.select_partial_axioms at hselPart
                          obtain ⟨cur, _, hselPart⟩ := bind_eq_ok hselPart
                          obtain ⟨iter, _, hselPart⟩ := bind_eq_ok hselPart
                          -- `select_partial_axioms_loop0` only modifies `partial_definitions`
                          have hloop : ∀ (it : core.slice.iter.Iter (U32 × U32)) (m0 : parse.views.ModuleViews) (e0 : env.Environment)
                              (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)) (m' : parse.views.ModuleViews) (e' : env.Environment),
                              parse.views.ModuleViews.select_partial_axioms_loop0 it m0 e0 cur (toStr "an entered module") = Result.ok (rr, m', e') →
                              m'.current = m0.current := by
                            partial_induct parse.views.ModuleViews.select_partial_axioms_loop0
                            intro loop ih it m0 e0 rr m' e' hl
                            dsimp only at hl
                            obtain ⟨⟨o, it1⟩, -, hl⟩ := bind_eq_ok hl
                            cases o with
                            | none =>
                              obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                              exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                            | some p =>
                              obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                              obtain ⟨ra, -, hl⟩ := bind_eq_ok hl
                              cases ra with
                              | Err _ =>
                                obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                                exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                              | Ok _ =>
                                dsimp only at hl
                                split at hl
                                · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                  obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                                  exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                                · obtain ⟨bb, -, hl⟩ := bind_eq_ok hl
                                  cases bb with
                                  | false =>
                                    obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                    obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                                    exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                                  | true =>
                                    iterate 2 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                    obtain ⟨rb, -, hl⟩ := bind_eq_ok hl
                                    cases rb with
                                    | Err _ =>
                                      obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                      obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                                      exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                                    | Ok _ =>
                                      iterate 2 obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                      obtain ⟨rc, -, hl⟩ := bind_eq_ok hl
                                      cases rc with
                                      | Err _ =>
                                        obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                        obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                                        exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                                      | Ok _ =>
                                        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hl
                                        split at hl
                                        · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                          simp only [alloc.sync.Arc.clone] at hl
                                          obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                          simp only [alloc.sync.Arc.new] at hl
                                          obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                          have hcur' := ih it1 _ _ rr m' e' hl
                                          exact hcur'
                                        · obtain ⟨_, -, hl⟩ := bind_eq_ok hl
                                          obtain ⟨_, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
                                          exact congrArg parse.views.ModuleViews.current (Prod.mk.inj h2).1.symm
                          exact hloop iter _ _ r1 mv1 ev1 hselPart
                        obtain ⟨⟨selected, c⟩, hand, hemv⟩ := bind_eq_ok hemv
                        have hmv2Cur : ∃ mv2, c = ((self2.t, ev1, mv2) : parse.views.Input.enter_module_view.closure_1) ∧ mv2.current = some val := by
                          unfold core.result.Result.and_thenTupleErrorDiagnosticTupleenter_module_viewclosure_1 at hand
                          obtain ⟨⟨r', b', back⟩, hinner, hand⟩ := bind_eq_ok hand
                          cases r1 with
                          | Err _ =>
                            obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
                            simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
                            exact ⟨mv1, rfl, hmv1Cur⟩
                          | Ok _ =>
                            obtain ⟨⟨_, _⟩, hcall, hinner⟩ := bind_eq_ok hinner
                            unfold parse.views.Input.enter_module_view.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
                            obtain ⟨⟨_, mv2⟩, hselAll, hcall⟩ := bind_eq_ok hcall
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
                            obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
                            simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
                            obtain ⟨hmv2Eq, _⟩ := select_all_views_frame hselAll
                            exact ⟨mv2, rfl, by rw [hmv2Eq]; exact hmv1Cur⟩
                        obtain ⟨mv2, rfl, hmv2Cur⟩ := hmv2Cur
                        cases selected with
                        | Err _ =>
                          iterate 2 obtain ⟨_, -, hemv⟩ := bind_eq_ok hemv
                          cases (Prod.mk.inj (Result.ok_injective hemv)).1
                        | Ok _ =>
                          simp only [lift, bind_ok] at hemv
                          obtain ⟨_, -, hemv⟩ := bind_eq_ok hemv
                          obtain ⟨vDir, -, hemv⟩ := bind_eq_ok hemv
                          obtain ⟨b5, -, hemv⟩ := bind_eq_ok hemv
                          cases b5 with
                          | false =>
                            obtain ⟨s1, hcd, hemv⟩ := bind_eq_ok hemv
                            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hemv)
                            unfold parse.Input.clear_dependencies at hcd
                            iterate 2 obtain ⟨_, -, hcd⟩ := bind_eq_ok hcd
                            cases Result.ok_injective hcd
                            exact ⟨rfl, by dsimp only; rw [hmv2Cur]; rfl⟩
                          | true =>
                            obtain ⟨s1, hclr, hemv⟩ := bind_eq_ok hemv
                            obtain ⟨s2, hcd, hemv⟩ := bind_eq_ok hemv
                            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hemv)
                            unfold parse.transaction.Input.clear_checking_stores at hclr
                            iterate 2 obtain ⟨_, -, hclr⟩ := bind_eq_ok hclr
                            cases Result.ok_injective hclr
                            unfold parse.Input.clear_dependencies at hcd
                            iterate 2 obtain ⟨_, -, hcd⟩ := bind_eq_ok hcd
                            cases Result.ok_injective hcd
                            exact ⟨rfl, by dsimp only; rw [hmv2Cur]; rfl⟩
                refine ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                  fun cp hcp => ?_, fun _ hc => by cases hc⟩
                cases core.result.Result.Ok.inj hcp
                exact ⟨self1, self2, htfF, hcurNone, rfl, hcp1, hcp2, hemv,
                  hmk1.trans hflA_cur, hmk2.trans hflB_cur,
                  hpar1.trans hflA_tx, hpar2.trans hflB_tx,
                  hemvTx.1.trans htx2, hemvTx.2⟩
              | Err e3 =>
                obtain ⟨⟨r4, self4⟩, hrb4, h⟩ := bind_eq_ok h
                cases r4 with
                | Ok _ =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                    (fun _ hc => by cases hc),
                    fun _ _ => .inr (.inr (.inr ⟨⟨modCp, pub, module.toolchain⟩, self1, self2, self3, e3, .Ok (), hcp1, hcp2, hemv, hrb4⟩))⟩
                | Err e4 =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨(fun hc => by rw [htfF] at hc; cases hc), (fun hc => by rw [hcurF] at hc; cases hc),
                    (fun _ hc => by cases hc),
                    fun _ _ => .inr (.inr (.inr ⟨⟨modCp, pub, module.toolchain⟩, self1, self2, self3, e3, .Err e4, hcp1, hcp2, hemv, hrb4⟩))⟩
where
  flush_preserves_views_current {a b : parse.Input}
      (hfl : parse.Input.flush a = Result.ok (.Ok (), b)) : b.views.current = a.views.current :=
    congrArg parse.views.ModuleViews.current (flush_frame_fields hfl).1
  flush_preserves_transaction {a b : parse.Input}
      (hfl : parse.Input.flush a = Result.ok (.Ok (), b)) : b.transaction = a.transaction :=
    (flush_frame_fields hfl).2

/-- **Headline Theorem (`parse.artifact.Input.begin_module_artifact` Soundness):**
enforces `ensure_publishes` FIRST (refusing root inputs `inp.root = true` with `inp' = inp` before
resolving imports or mutating any state), resolves imports on non-root inputs, and delegates to
`open_module_artifact_frame`. -/
theorem begin_module_artifact_frame
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.begin_module_artifact inp module = Result.ok (r, inp')) :
    (inp.root = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      inp.root = false ∧
      ∃ imports,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, inp') ∧
        inp.transaction_failed = false ∧
        inp.views.current = none ∧
        cp.toolchain = module.toolchain ∧
        cp.publication.views.current = none ∧
        cp.module.views.current = none ∧
        cp.publication.parent = inp.transaction ∧
        cp.module.parent = some cp.publication.owner ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.views.current.isSome = true) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      ∃ imports,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Err e, inp')) := by
  unfold parse.artifact.Input.begin_module_artifact at h
  by_cases hrt : inp.root = true
  · obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := ensure_publishes_root_err hrt hr0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  · have hrtF : inp.root = false := by cases hc : inp.root <;> simp_all
    rw [ensure_publishes_nonroot_ok hrtF, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by rw [hrtF] at hc; cases hc), (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
    | Ok imports =>
      obtain ⟨_, _, hOk, _⟩ := open_module_artifact_frame h
      refine ⟨(fun hc => by rw [hrtF] at hc; cases hc), fun cp hcp => ?_, fun e he => ?_⟩
      · subst hcp
        obtain ⟨_, _, htfF, hcurN, htc, _, _, _, hpv, hmv, hpp, hmp, htx, hcur'⟩ := hOk cp rfl
        exact ⟨hrtF, imports, hr1, h, htfF, hcurN, htc, hpv, hmv, hpp, hmp, htx, hcur'⟩
      · subst he
        exact .inr ⟨imports, hr1, h⟩

/-! ### 3. `commit_hashed_artifact` Framing & Theorem II.A Writer-Slice Fidelity -/

/-- Inserting an installed artifact entry into `inp.views.artifacts` preserves `M4InputCoupled`,
`WorldAgreesC`, `FingerprintsValidFor`, and `EnvJournaled`. -/
theorem views_insert_artifact_coupled {inp : parse.Input} {T : M4Target} {hE₀ : EnvWF T.base.E}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    (hC : M4InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀)) :
    let inp' := { inp with views := { inp.views with artifacts := m } }
    M4InputCoupled inp' T ∧
    WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE₀) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  dsimp only
  have hFpa : FingerprintsAgree inp { inp with views := { inp.views with artifacts := m } } :=
    ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
     fun n d hd => by rw [← declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  exact ⟨m4_coupled_reframe hC rfl rfl rfl rfl rfl rfl rfl rfl (fun hf => hf.mono hFpa) rfl rfl rfl rfl,
    hWA, fun _ hj => hj⟩

/-- Taking `inp.views.installed_blocks` preserves `M4InputCoupled`, `WorldAgreesC`,
`FingerprintsValidFor`, and `EnvJournaled`. -/
theorem views_take_installed_blocks_coupled {inp : parse.Input} {T : M4Target} {hE₀ : EnvWF T.base.E}
    {v : alloc.vec.Vec (alloc.vec.Vec U32)}
    (hC : M4InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀)) :
    let inp' := { inp with views := { inp.views with installed_blocks := v } }
    M4InputCoupled inp' T ∧
    WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE₀) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  dsimp only
  have hFpa : FingerprintsAgree inp { inp with views := { inp.views with installed_blocks := v } } :=
    ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
     fun n d hd => by rw [← declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  exact ⟨m4_coupled_reframe hC rfl rfl rfl rfl rfl rfl rfl rfl (fun hf => hf.mono hFpa) rfl rfl rfl rfl,
    hWA, fun _ hj => hj⟩

private theorem owns_checkpoint_spec (inp : parse.Input) (cp : parse.transaction.Checkpoint)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.transaction.Input.owns_checkpoint inp cp = Result.ok r) :
    (inp.transaction ≠ some cp.owner → ∃ e, r = .Err e) ∧
    (r = .Ok () → inp.transaction = some cp.owner) := by
  unfold parse.transaction.Input.owns_checkpoint at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hbEq : b = decide (inp.transaction = some cp.owner) := by
    unfold core.option.Option.Insts.CoreCmpPartialEqOption.eq at hb
    cases htx : inp.transaction with
    | none =>
      simp only [htx] at hb; cases Result.ok_injective hb; rfl
    | some u =>
      simp only [htx] at hb
      by_cases hu : u = cp.owner <;>
        simp only [core.cmp.impls.PartialEqU64.eq, liftFun2, hu, decide_true, decide_false] at hb <;>
        (cases Result.ok_injective hb; simp [hu])
  cases b with
  | true =>
    cases Result.ok_injective h
    have hEq : inp.transaction = some cp.owner := of_decide_eq_true hbEq.symm
    exact ⟨fun hne => (hne hEq).elim, fun _ => hEq⟩
  | false =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨fun _ => ⟨_, rfl⟩, fun hc => by cases hc⟩

/-- **Headline Theorem (`parse.artifact.Input.commit_hashed_artifact` Framing & Soundness):**
verifies:
1. If `inp.transaction ≠ some cp.module.owner`, refuses immediately with `inp' = inp`.
2. On `.Ok sec`, `inp.transaction = some cp.module.owner`, `module.toolchain = cp.toolchain`,
   `commit_artifact_checkpoint` succeeded on `cp.module` (flushing, restoring partial definitions,
   and committing module transaction), `parse.artifact.encode` produced `sec`, `views.artifacts`
   registered `module.index`, and `commit_artifact_checkpoint` succeeded on `cp.publication`
   (settling `inp'.transaction = cp.publication.parent`, `inp'.transaction_failed = false`,
   `inp'.views.current = none` whenever `cp.publication.views.current = none`).
3. On `.Err e`, either `inp' = inp` (ownership failure), or `rollback_module_artifact` ran
   (toolchain/imports failure), or `rollback` on `cp.publication` ran (module-commit/encode
   failure), or `commit_artifact_checkpoint` on `cp.publication` rolled back. -/
theorem commit_hashed_artifact_frame (hArc : ArcGetMutLaw)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher = Result.ok (r, inp')) :
    (inp.transaction ≠ some cp.module.owner → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ sec, r = .Ok sec →
      ∃ imports blocks v self1 rows addresses m,
        inp.transaction = some cp.module.owner ∧
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
          Result.ok (.Ok (sec, rows, addresses)) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self1 with views := { self1.views with artifacts := m } } cp.publication = Result.ok (.Ok (), inp') ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        (cp.publication.views.current = none → inp'.views.current = none)) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ r1, parse.artifact.Input.rollback_module_artifact inp cp = Result.ok (r1, inp')) ∨
      (∃ self1 r2, parse.transaction.Input.rollback self1 cp.publication = Result.ok (r2, inp')) ∨
      (∃ self1 e2, parse.artifact.Input.commit_artifact_checkpoint self1 cp.publication = Result.ok (.Err e2, inp'))) := by
  unfold parse.artifact.Input.commit_hashed_artifact at h
  obtain ⟨ro, hro, h⟩ := bind_eq_ok h
  obtain ⟨hNotOwn, hOwnOk⟩ := owns_checkpoint_spec inp cp.module hro
  cases ro with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  | Ok _ =>
    have hOwn := hOwnOk rfl
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      obtain ⟨⟨r1, self1⟩, hrb1, h⟩ := bind_eq_ok h
      cases r1 with
      | Ok _ =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
          fun _ _ => .inr (.inl ⟨.Ok (), hrb1⟩)⟩
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
          fun _ _ => .inr (.inl ⟨.Err e1, hrb1⟩)⟩
    | false =>
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      cases r1 with
      | Err e1 =>
        obtain ⟨⟨r2, self1⟩, hrb2, h⟩ := bind_eq_ok h
        cases r2 with
        | Ok _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
            fun _ _ => .inr (.inl ⟨.Ok (), hrb2⟩)⟩
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
            fun _ _ => .inr (.inl ⟨.Err e2, hrb2⟩)⟩
      | Ok imports =>
        obtain ⟨⟨blocks, v⟩, htake, h⟩ := bind_eq_ok h
        obtain ⟨⟨r2, self1⟩, hcmMod, h⟩ := bind_eq_ok h
        cases r2 with
        | Err e2 =>
          obtain ⟨⟨r3, self2⟩, hrb3, h⟩ := bind_eq_ok h
          cases r3 with
          | Ok _ =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
              fun _ _ => .inr (.inr (.inl ⟨self1, .Ok (), hrb3⟩))⟩
          | Err e3 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
              fun _ _ => .inr (.inr (.inl ⟨self1, .Err e3, hrb3⟩))⟩
        | Ok _ =>
          obtain ⟨r3, henc, h⟩ := bind_eq_ok h
          cases r3 with
          | Err e3 =>
            obtain ⟨⟨r4, self2⟩, hrb4, h⟩ := bind_eq_ok h
            cases r4 with
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨self1, .Ok (), hrb4⟩))⟩
            | Err e4 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨self1, .Err e4, hrb4⟩))⟩
          | Ok encoded =>
            rcases encoded with ⟨sec, rows, addresses⟩
            obtain ⟨_, -, h⟩ := bind_eq_ok h
            simp only [lift, alloc.sync.Arc.new, bind_ok] at h
            obtain ⟨m, -, h⟩ := bind_eq_ok h
            obtain ⟨⟨r4, self2⟩, hcmPub, h⟩ := bind_eq_ok h
            cases r4 with
            | Err e4 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inr ⟨{ self1 with views := { self1.views with artifacts := m } }, e4, hcmPub⟩))⟩
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨_, _, _, _, _, _, _, _, hcmV, _, _, _, _, htx', htf', _⟩ :=
                (commit_artifact_checkpoint_frame hArc hcmPub).1 rfl
              refine ⟨fun hne => (hne hOwn).elim, fun s hs => ?_, fun _ hc => by cases hc⟩
              cases core.result.Result.Ok.inj hs
              exact ⟨imports, blocks, v, self1, rows, addresses, m, hOwn, hr1, htake, hcmMod, henc,
                hcmPub, htx', htf', fun hcur => ((views_commit_spec hcmV).2 hcur).1⟩

/-- **Headline Theorem (Theorem II.A Writer-Slice Fidelity for M4 Module Artifacts):**
at any settled writer cut modeled by `tr : RawOpTrace S₀ S₁` over seed `seed : SeedData S₀`,
restricting along any occurrence-indexed pre-erasure dependency-closed `Keep : Occurrence → Bool`
(for example, the rows owned by a committed module artifact together with their transitive
dependencies, excluding unrelated modules or `sorryAx`) produces a concrete well-formed thinned
environment `(R.ζ', R.E', R.hE', R.ι : SigsEmb R.ζ' R.ζ, R.B')` with `EnvSub R.E' R.E R.ι`,
`EnvMap R.E' R.E R.ι.toHeadRen`, exact forward/reverse coverage of `Keep`, and exact transport of
every kept declaration's type and pre-erasure body. -/
noncomputable def artifact_writer_slice_sound
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep) :
    FootprintRestriction seed Keep seed' tr :=
  footprint_structural_restriction tr Keep seed' hClosed

/-- Corollary of `artifact_writer_slice_sound`: the thinned writer slice embeds into the full
writer environment via an injective order-preserving `EnvMap` (`R.ι.toHeadRen`). -/
theorem artifact_writer_slice_envMap
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep) :
    let R := artifact_writer_slice_sound tr Keep seed' hClosed
    EnvSub R.E' R.E R.ι ∧
    EnvMap R.E' R.E R.ι.toHeadRen ∧
    (∀ {sig} (η₁ η₂ : Head R.ζ' sig), R.ι.toHeadRen.apply η₁ = R.ι.toHeadRen.apply η₂ → η₁ = η₂) ∧
    (∀ n occ, R.B.resolve n = some occ → Keep occ = true → R.B'.resolve n = some occ) ∧
    (∀ n occ, R.B'.resolve n = some occ → R.B.resolve n = some occ ∧ Keep occ = true) := by
  dsimp only [artifact_writer_slice_sound]
  let R := footprint_structural_restriction tr Keep seed' hClosed
  exact ⟨R.hSub, EnvSub.toEnvMap R.hSub, fun η₁ η₂ h => SigsEmb.toHeadRen_inj R.ι h,
    fun n occ hr hk => (R.hResKeep n occ).mpr ⟨hr, hk⟩,
    fun n occ hr => (R.hResKeep n occ).mp hr⟩

/-! ### 4. Non-Order-Preserving Replay Transport (`EnvMap` / `DefeqR.mapHead`) & `import_hashed_artifact` -/

/-- Pure data representation of a finite sequence of logical entries (`Entry`) extending a base
signature `ζ₀` to `ζ₁` (covering safe axioms, definitions, opaques, quotients, and inductive blocks
in a replayed module section; no `Prop`-valued fields). -/
inductive DeltaEntries : Sigs → Sigs → Type where
  | nil {ζ : Sigs} : DeltaEntries ζ ζ
  | snoc {ζ₀ ζ₁ : Sigs} {sig : Sig} :
      DeltaEntries ζ₀ ζ₁ → Entry ζ₁ sig → DeltaEntries ζ₀ (ζ₁.snoc sig)

/-- Apply a `DeltaEntries` sequence on top of a base environment `E₀ : Env ζ₀`. -/
def DeltaEntries.apply {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) : DeltaEntries ζ₀ ζ₁ → Env ζ₁
  | .nil => E₀
  | .snoc δ e => (δ.apply E₀).snoc e

/-- Canonical signature-prefix morphism `ζ₀ ⟶ ζ₁` witnessing that `δ.apply E₀` extends `E₀`. -/
def DeltaEntries.prefixSigs {ζ₀ ζ₁ : Sigs} : DeltaEntries ζ₀ ζ₁ → (ζ₀ ⟶ ζ₁)
  | .nil => .refl
  | .snoc δ _ => .step δ.prefixSigs

/-- Canonical environment-prefix morphism `E₀.as ⟶ (δ.apply E₀).as`. -/
def DeltaEntries.prefixEnv {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) :
    (δ : DeltaEntries ζ₀ ζ₁) → (E₀.as ⟶ (δ.apply E₀).as)
  | .nil => .refl
  | .snoc δ _ => .step (δ.prefixEnv E₀)

theorem DeltaEntries.prefixEnv_sigs {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) (δ : DeltaEntries ζ₀ ζ₁) :
    (δ.prefixEnv E₀).sigs = δ.prefixSigs := by
  induction δ with
  | nil => rfl
  | snoc δ e ih =>
    change Sigs.Prefix.step (δ.prefixEnv E₀).sigs = Sigs.Prefix.step δ.prefixSigs
    rw [ih]

/-- Well-formedness predicate for a `DeltaEntries` sequence over `E₀`: every appended entry is
`EntryWF` in the preceding environment. -/
def DeltaWF {ζ₀ ζ₁ : Sigs} (E₀ : Env ζ₀) : DeltaEntries ζ₀ ζ₁ → Prop
  | .nil => True
  | .snoc δ e => DeltaWF E₀ δ ∧ EntryWF (δ.apply E₀) e

theorem DeltaWF.envWF {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {δ : DeltaEntries ζ₀ ζ₁}
    (hE₀ : EnvWF E₀) (hδ : DeltaWF E₀ δ) : EnvWF (δ.apply E₀) := by
  induction δ with
  | nil => exact hE₀
  | snoc δ e ih => exact EnvWF.snoc (ih hδ.1) hδ.2

/-- Transport a `DeltaEntries` sequence along an arbitrary head renaming `ρ : HeadRen ζ₀ ζ'`,
producing the replayed delta over `ζ'` together with the extended `HeadRen ζ₁ ζ₁'`. -/
def DeltaEntries.transport {ζ₀ ζ₁ ζ' : Sigs} (ρ : HeadRen ζ₀ ζ') :
    DeltaEntries ζ₀ ζ₁ → Σ ζ₁' : Sigs, DeltaEntries ζ' ζ₁' × HeadRen ζ₁ ζ₁'
  | .nil => ⟨ζ', .nil, ρ⟩
  | .snoc (sig := sig) δ e =>
    let ⟨ζm, δ', ρm⟩ := δ.transport ρ
    ⟨ζm.snoc sig, .snoc δ' (entryMapHead ρm e), ρm.liftSelf sig⟩

/-- **Headline Theorem (Non-Order-Preserving Replay Transport via `EnvMap` and `DefeqR.mapHead`):**
given ANY well-formed dependency environment `E_dep`, ANY well-formed receiver environment `E_recv`,
an arbitrary (possibly non-order-preserving!) `EnvMap E_dep E_recv ρ` (handling opposite import
orders `A; B` vs `B; A`), and a well-formed section delta `δ : DeltaEntries ζ_dep ζ_src` with
`DeltaWF E_dep δ` (producing `E_src := δ.apply E_dep`), replaying `δ` via `δ.transport ρ` yields:
1. a well-formed receiver delta `δ'` (`DeltaWF E_recv δ'`) producing `E_out := δ'.apply E_recv`
   with `EnvWF E_out` and genuine prefix `pre := δ'.prefixEnv E_recv : E_recv.as ⟶ E_out.as`,
2. an extended `EnvMap E_src E_out ρ'`,
3. exact commutation on all dependency heads:
   `∀ {sig} (η : Head ζ_dep sig), ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map pre.sigs`,
4. full declarative typing/defeq transport (`DefeqR`) from `E_src` into `E_out` via `defeq_mapHead`. -/
theorem replay_delta_envMap_sound {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (hRecvWF : EnvWF E_recv)
    (hMap : EnvMap E_dep E_recv ρ)
    (δ : DeltaEntries ζ_dep ζ_src)
    (hδ : DeltaWF E_dep δ) :
    let res := δ.transport ρ
    let δ' := res.2.1
    let ρ' := res.2.2
    let E_src := δ.apply E_dep
    let E_out := δ'.apply E_recv
    DeltaWF E_recv δ' ∧
    EnvWF E_out ∧
    EnvMap E_src E_out ρ' ∧
    (∀ {sig : Sig} (η : Head ζ_dep sig),
      ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv E_recv).sigs) ∧
    (∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {e₁ e₂ t : Expr ζ_src ℓ n},
      E_src[Γ] ⊢ e₁ ≡ e₂ : t →
      E_out[Γ.mapHead ρ'] ⊢ e₁.mapHead ρ' ≡ e₂.mapHead ρ' : t.mapHead ρ') := by
  induction δ with
  | nil =>
    refine ⟨trivial, hRecvWF, hMap, ?_, fun hd => defeq_mapHead hMap hd⟩
    intro sig η
    rfl
  | snoc δ e ih =>
    obtain ⟨hWF', hOutWF, hMap', hComm', _⟩ := ih hδ.1
    have hEntry' : EntryWF ((δ.transport ρ).2.1.apply E_recv) (entryMapHead (δ.transport ρ).2.2 e) :=
      entryWF_mapHead hMap' hδ.2
    have hMapSnoc : EnvMap ((δ.apply E_dep).snoc e)
        (((δ.transport ρ).2.1.apply E_recv).snoc (entryMapHead (δ.transport ρ).2.2 e))
        ((δ.transport ρ).2.2.liftSelf _) :=
      EnvMap.snoc hMap' rfl
    refine ⟨⟨hWF', hEntry'⟩, EnvWF.snoc hOutWF hEntry', hMapSnoc, ?_,
      fun hd => defeq_mapHead hMapSnoc hd⟩
    intro sig0 η
    have hc := hComm' η
    change ((δ.transport ρ).2.2.apply (η.map δ.prefixSigs)).there =
      ((ρ.apply η).map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs).there
    rw [hc]

/-- **Headline Corollary (Non-Order-Preserving Commutativity for Independent Imports `A; B` vs `B; A`):**
given two independent well-formed module deltas `δA` and `δB` built atop a common base `E₀`,
constructing both installation orders `E_AB := (E₀ + δA) + δB` and `E_BA := (E₀ + δB) + δA`
yields well-formed environments `EnvWF E_AB` and `EnvWF E_BA` connected by **bidirectional
non-order-preserving `EnvMap` homomorphisms** `ρ_AB_BA : HeadRen _ _` and `ρ_BA_AB : HeadRen _ _`
that preserve every base head identically and transport every `DefeqR` judgment in both directions! -/
theorem replay_swap_independent_modules {ζ₀ ζA ζB : Sigs}
    {E₀ : Env ζ₀} (hE₀ : EnvWF E₀)
    (δA : DeltaEntries ζ₀ ζA) (hA : DeltaWF E₀ δA)
    (δB : DeltaEntries ζ₀ ζB) (hB : DeltaWF E₀ δB) :
    let EA := δA.apply E₀
    let EB := δB.apply E₀
    let resB_on_A := δB.transport (δA.prefixEnv E₀).sigs.toHeadRen
    let resA_on_B := δA.transport (δB.prefixEnv E₀).sigs.toHeadRen
    let E_AB := resB_on_A.2.1.apply EA
    let E_BA := resA_on_B.2.1.apply EB
    EnvWF E_AB ∧ EnvWF E_BA ∧
    (∃ ρ_AB_BA : HeadRen resB_on_A.1 resA_on_B.1,
      EnvMap E_AB E_BA ρ_AB_BA ∧
      (∀ {sig} (η : Head ζ₀ sig),
        ρ_AB_BA.apply ((η.map δA.prefixSigs).map resB_on_A.2.1.prefixSigs) =
          (η.map δB.prefixSigs).map resA_on_B.2.1.prefixSigs)) ∧
    (∃ ρ_BA_AB : HeadRen resA_on_B.1 resB_on_A.1,
      EnvMap E_BA E_AB ρ_BA_AB ∧
      (∀ {sig} (η : Head ζ₀ sig),
        ρ_BA_AB.apply ((η.map δB.prefixSigs).map resA_on_B.2.1.prefixSigs) =
          (η.map δA.prefixSigs).map resB_on_A.2.1.prefixSigs)) := by
  have hSwapAux : ∀ {ζ_0 ζ_1 ζ_2 : Sigs} {E_0 : Env ζ_0}
      (d1 : DeltaEntries ζ_0 ζ_1) (hd1 : DeltaWF E_0 d1)
      (d2 : DeltaEntries ζ_0 ζ_2) (hd2 : DeltaWF E_0 d2)
      (h0 : EnvWF E_0),
      let r21 := d2.transport (d1.prefixEnv E_0).sigs.toHeadRen
      let r12 := d1.transport (d2.prefixEnv E_0).sigs.toHeadRen
      let E12 := r21.2.1.apply (d1.apply E_0)
      let E21 := r12.2.1.apply (d2.apply E_0)
      EnvWF E12 ∧ EnvWF E21 ∧
      ∃ ρ : HeadRen r21.1 r12.1,
        EnvMap E12 E21 ρ ∧
        ∀ {sig} (η : Head ζ_0 sig),
          ρ.apply ((η.map d1.prefixSigs).map r21.2.1.prefixSigs) =
            (η.map d2.prefixSigs).map r12.2.1.prefixSigs := by
    intro ζ_0 ζ_1 ζ_2 E_0 d1 hd1 d2 hd2 h0
    have hE1 : EnvWF (d1.apply E_0) := hd1.envWF h0
    have hE2 : EnvWF (d2.apply E_0) := hd2.envWF h0
    have hM1 : EnvMap E_0 (d1.apply E_0) (d1.prefixEnv E_0).sigs.toHeadRen := EnvMap.ofPrefix (d1.prefixEnv E_0)
    have hM2 : EnvMap E_0 (d2.apply E_0) (d2.prefixEnv E_0).sigs.toHeadRen := EnvMap.ofPrefix (d2.prefixEnv E_0)
    obtain ⟨_, hE12, hMap2_12, hComm2_12, _⟩ := replay_delta_envMap_sound hE1 hM1 d2 hd2
    obtain ⟨_, hE21, hMap1_21, hComm1_21, _⟩ := replay_delta_envMap_sound hE2 hM2 d1 hd1
    let pre12 : (d2.apply E_0).as ⟶ ((d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.apply (d2.apply E_0)).as :=
      (d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.prefixEnv (d2.apply E_0)
    -- Direct induction over an arbitrary target `E_tgt` receiving `d1` and `d2`:
    have hLift : ∀ {ζ_t : Sigs} {E_t : Env ζ_t}
        {ρ1 : HeadRen ζ_1 ζ_t} (h1 : EnvMap (d1.apply E_0) E_t ρ1)
        {ζ_2' : Sigs} (d2' : DeltaEntries ζ_0 ζ_2')
        {ρ2 : HeadRen ζ_2' ζ_t} (h2 : EnvMap (d2'.apply E_0) E_t ρ2)
        (hAgree : ∀ {sig} (η : Head ζ_0 sig),
          ρ1.apply (η.map d1.prefixSigs) = ρ2.apply (η.map d2'.prefixSigs)),
        let r21' := d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen
        ∃ ρ : HeadRen r21'.1 ζ_t,
          EnvMap (r21'.2.1.apply (d1.apply E_0)) E_t ρ ∧
          (∀ {sig} (η : Head ζ_1 sig), ρ.apply (η.map r21'.2.1.prefixSigs) = ρ1.apply η) ∧
          (∀ {sig} (η : Head ζ_2' sig), ρ.apply (r21'.2.2.apply η) = ρ2.apply η) := by
      intro ζ_t E_t ρ1 h1 ζ_2' d2'
      induction d2' with
      | nil =>
        intro ρ2 h2 hAgree
        refine ⟨ρ1, h1, fun η => rfl, fun η => ?_⟩
        change ρ1.apply (η.map (d1.prefixEnv E_0).sigs) = ρ2.apply η
        rw [DeltaEntries.prefixEnv_sigs]
        exact hAgree η
      | @snoc ζ_b sig_e d2' e ih =>
        intro ρ2 h2 hAgree
        let ρ2_prev : HeadRen ζ_b ζ_t := ⟨fun η => ρ2.apply η.there⟩
        have h2_prev : EnvMap (d2'.apply E_0) E_t ρ2_prev := fun η => by
          have hget := h2 η.there
          change E_t.get (ρ2.apply η.there) = entryMapHead ρ2 (((d2'.apply E_0).get η).map (.step .refl)) at hget
          rw [entry_map_eq_mapHead, entryMapHead_comp] at hget
          have hren : ρ2.comp (Sigs.Prefix.step .refl).toHeadRen = ρ2_prev := by
            apply HeadRen.ext; funext sig1 η1; rfl
          rw [hren] at hget
          exact hget
        have hAgree_prev : ∀ {sig} (η : Head ζ_0 sig),
            ρ1.apply (η.map d1.prefixSigs) = ρ2_prev.apply (η.map d2'.prefixSigs) := fun η =>
          hAgree η
        obtain ⟨ρ_prev, hMap_prev, hOn1, hOn2⟩ := ih h2_prev hAgree_prev
        let ρ_cur : HeadRen ((d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).1.snoc sig_e) ζ_t :=
          ⟨fun η => match η with
            | .here => ρ2.apply .here
            | .there η' => ρ_prev.apply η'⟩
        refine ⟨ρ_cur, ?_, fun η => ?_, fun η => ?_⟩
        · intro sig0 η
          cases η with
          | here =>
            have hhere := h2 .here
            change E_t.get (ρ2.apply .here) = entryMapHead ρ2 (e.map (.step .refl)) at hhere
            change E_t.get (ρ2.apply .here) =
              entryMapHead ρ_cur ((entryMapHead (d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).2.2 e).map (.step .refl))
            have hcomp : entryMapHead ρ_cur ((entryMapHead (d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).2.2 e).map (.step .refl)) =
                entryMapHead ρ2 (e.map (.step .refl)) := by
              rw [entry_map_eq_mapHead, entryMapHead_comp, entryMapHead_comp, entry_map_eq_mapHead, entryMapHead_comp]
              congr 1
              apply HeadRen.ext; funext sig1 η1
              exact hOn2 η1
            rw [hcomp]; exact hhere
          | there η' =>
            have hprev := hMap_prev η'
            change E_t.get (ρ_prev.apply η') =
              entryMapHead ρ_cur (((d2'.transport (d1.prefixEnv E_0).sigs.toHeadRen).2.1.apply (d1.apply E_0) |>.get η').map (.step .refl))
            rw [entry_map_eq_mapHead, entryMapHead_comp]
            have hren : ρ_cur.comp (Sigs.Prefix.step .refl).toHeadRen = ρ_prev := by
              apply HeadRen.ext; funext sig1 η1; rfl
            rw [hren]; exact hprev
        · exact hOn1 η
        · cases η with
          | here => rfl
          | there η' => exact hOn2 η'
    have hMap2_into_21 : EnvMap (d2.apply E_0)
        ((d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.apply (d2.apply E_0))
        pre12.sigs.toHeadRen := EnvMap.ofPrefix pre12
    have hAgree : ∀ {sig} (η : Head ζ_0 sig),
        (d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.2.apply (η.map d1.prefixSigs) =
        pre12.sigs.toHeadRen.apply (η.map d2.prefixSigs) := fun η => by
      have hc := hComm1_21 η
      simpa [pre12, DeltaEntries.prefixEnv_sigs] using hc
    obtain ⟨ρ, hMap_12_21, hOn1, _⟩ := hLift hMap1_21 d2 hMap2_into_21 hAgree
    refine ⟨hE12, hE21, ρ, hMap_12_21, fun η => ?_⟩
    rw [hOn1 (η.map d1.prefixSigs)]
    have hc := hAgree η
    simpa [pre12, DeltaEntries.prefixEnv_sigs] using hc
  obtain ⟨hEAB, hEBA, ρ1, hM1, hC1⟩ := hSwapAux δA hA δB hB hE₀
  obtain ⟨_, _, ρ2, hM2, hC2⟩ := hSwapAux δB hB δA hA hE₀
  exact ⟨hEAB, hEBA, ⟨ρ1, hM1, hC1⟩, ⟨ρ2, hM2, hC2⟩⟩

private theorem u8_list_zip_eq : ∀ (a b : List U8), a.length = b.length →
    List.allM (fun (x, y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = Result.ok (decide (a = b))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hl => by
    simp only [List.zip_cons_cons, List.allM]
    have hxy : liftFun2 core.cmp.impls.PartialEqU8.eq x y = Result.ok (decide (x = y)) := by
      by_cases h : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU8.eq, h]
    rw [hxy]
    change (Std.bind (Result.ok (decide (x = y))) _) = _
    rw [bind_ok]
    by_cases h : x = y
    · subst h
      simp only [decide_true]
      exact (u8_list_zip_eq xs ys (by simpa using hl)).trans (by simp)
    · simp [h, Pure.pure]

set_option backward.isDefEq.respectTransparency false in
private theorem u8_array_eq {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = Result.ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.val.length = b.val.length := a.property.trans b.property.symm
  simp only [hlen, ↓reduceIte]
  have compare :
      (fun p : U8 × U8 => match p with
        | (x, y) => do
          let different ← core.cmp.PartialEqU8.ne x y
          Result.ok (decide (different ≠ true))) =
      (fun (x, y) => core.cmp.PartialEqU8.eq x y) := by
    funext p
    rcases p with ⟨x, y⟩
    by_cases same : x = y <;> simp [liftFun2, core.cmp.impls.PartialEqU8.eq, same]
  rw [compare, u8_list_zip_eq _ _ hlen]
  by_cases same : a.val = b.val
  · simp only [Std.Array.ext _ _ same, decide_true]
  · have different : a ≠ b := fun eq => same (congrArg Std.Array.val eq)
    simp only [same, different, decide_false]

private theorem u8_array_ne {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = Result.ok (decide (a ≠ b)) := by
  unfold core.array.equality.PartialEqArray.ne
  rw [u8_array_eq]
  by_cases same : a = b <;> simp [same]

/-- **Headline Theorem (`parse.artifact.Input.import_hashed_artifact` Framing & Soundness):**
verifies:
1. Hash mismatch refuses immediately with `inp' = inp` before touching any state.
2. `resolve_imports` or `manifest.read` failures refuse with `inp' = inp`.
3. On `.Ok prov`, the hash matches `expected_hash`, `open_module_artifact` opened nested
   `publication` and `module` checkpoints, `parse.artifact.replay` replayed the section,
   `commit_artifact_checkpoint` committed `cp.module`, `views.artifacts` registered `module.index`,
   and `commit_artifact_checkpoint` committed `cp.publication` (settling `inp'.transaction = cp.publication.parent`,
   `inp'.transaction_failed = false`, and `inp'.views.current = none`).
4. On `.Err e`, either `inp' = inp`, or `open_module_artifact` failed (already rolled back),
   or `replay` failed and `rollback_module_artifact` ran, or `commit_artifact_checkpoint` on
   `cp.module` failed and `rollback` on `cp.publication` ran, or `commit_artifact_checkpoint` on
   `cp.publication` rolled back. -/
theorem import_hashed_artifact_frame (hArc : ArcGetMutLaw)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {bytes : Slice U8} {expected_hash : Array U8 32#usize} {hasher : H}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.import_hashed_artifact inst inp module bytes expected_hash hasher =
      Result.ok (r, inp')) :
    (∀ actual_hash, inst.hash hasher bytes = Result.ok actual_hash →
      actual_hash ≠ expected_hash → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ prov, r = .Ok prov →
      ∃ actual_hash imports reader1 cp self1 self2 self3 rows addresses m,
        inst.hash hasher bytes = Result.ok actual_hash ∧
        actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        parse.artifact.Input.commit_artifact_checkpoint self2 cp.module = Result.ok (.Ok (), self3) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self3 with views := { self3.views with artifacts := m } } cp.publication = Result.ok (.Ok (), inp') ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        inp'.views.current = none) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ imports e1, parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Err e1, inp')) ∨
      (∃ self2 cp r3, parse.artifact.Input.rollback_module_artifact self2 cp = Result.ok (r3, inp')) ∨
      (∃ self3 pub r4, parse.transaction.Input.rollback self3 pub = Result.ok (r4, inp')) ∨
      (∃ self3 pub e4, parse.artifact.Input.commit_artifact_checkpoint self3 pub = Result.ok (.Err e4, inp'))) := by
  unfold parse.artifact.Input.import_hashed_artifact at h
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  rw [u8_array_ne, bind_ok] at h
  by_cases hne : a ≠ expected_hash
  · have hdt : decide (a ≠ expected_hash) = true := decide_eq_true hne
    rw [hdt] at h
    simp only [↓reduceIte] at h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ _ _ => ⟨⟨e, rfl⟩, rfl⟩, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  · have haEq : a = expected_hash := Classical.not_not.mp hne
    have hNoMismatch : ∀ actual_hash, inst.hash hasher bytes = Result.ok actual_hash →
        actual_hash ≠ expected_hash → (∃ e, r = .Err e) ∧ inp' = inp := by
      intro actual_hash hact hdiff
      have heq := Result.ok_injective (ha.symm.trans hact)
      exact (hdiff (heq.symm.trans haEq)).elim
    have hdf : decide (a ≠ expected_hash) = false := decide_eq_false hne
    rw [hdf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    cases r0 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hNoMismatch, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
    | Ok imports =>
      simp only [parse.artifact.wire.Reader.new, bind_ok] at h
      obtain ⟨⟨r1, reader1⟩, hr1, h⟩ := bind_eq_ok h
      cases r1 with
      | Err e1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨hNoMismatch, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
      | Ok prov =>
        obtain ⟨⟨r2, self1⟩, hopen, h⟩ := bind_eq_ok h
        cases r2 with
        | Err e2 =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨hNoMismatch, (fun _ hc => by cases hc),
            fun _ _ => .inr (.inl ⟨imports, e2, hopen⟩)⟩
        | Ok cp =>
          obtain ⟨⟨rRep, self2⟩, hrep, h⟩ := bind_eq_ok h
          cases rRep with
          | Err eRep =>
            obtain ⟨⟨rRb, self3⟩, hrb, h⟩ := bind_eq_ok h
            cases rRb with
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨self2, cp, .Ok (), hrb⟩))⟩
            | Err eRb =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨self2, cp, .Err eRb, hrb⟩))⟩
          | Ok resRep =>
            rcases resRep with ⟨rows, addresses⟩
            obtain ⟨⟨r3, self3⟩, hcmMod, h⟩ := bind_eq_ok h
            cases r3 with
            | Err e3 =>
              obtain ⟨⟨rRb, self4⟩, hrb, h⟩ := bind_eq_ok h
              cases rRb with
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inl ⟨self3, cp.publication, .Ok (), hrb⟩)))⟩
              | Err eRb =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inl ⟨self3, cp.publication, .Err eRb, hrb⟩)))⟩
            | Ok _ =>
              obtain ⟨_, -, h⟩ := bind_eq_ok h
              simp only [lift, alloc.sync.Arc.new, bind_ok] at h
              obtain ⟨m, -, h⟩ := bind_eq_ok h
              obtain ⟨⟨r4, self4⟩, hcmPub, h⟩ := bind_eq_ok h
              cases r4 with
              | Err e4 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inr ⟨{ self3 with views := { self3.views with artifacts := m } },
                    cp.publication, e4, hcmPub⟩)))⟩
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨_, _, _, _, _, _, _, _, hPubCur, _, _, _, _, _⟩ :=
                  (open_module_artifact_frame hopen).2.2.1 cp rfl
                obtain ⟨_, _, _, _, _, _, _, _, hcmV, _, _, _, _, htx', htf', _⟩ :=
                  (commit_artifact_checkpoint_frame hArc hcmPub).1 rfl
                refine ⟨hNoMismatch, fun p hp => ?_, fun _ hc => by cases hc⟩
                cases core.result.Result.Ok.inj hp
                exact ⟨a, imports, reader1, cp, self1, self2, self3, rows, addresses, m,
                  ha, haEq, hr0, hr1, hopen, hrep, hcmMod, hcmPub, htx', htf',
                  ((views_commit_spec hcmV).2 hPubCur).1⟩

#print axioms views_clear_view_spec
#print axioms views_rollback_no_mod
#print axioms m4_input_rollback_coupled
#print axioms rollback_module_artifact_coupled
#print axioms commit_artifact_checkpoint_frame
#print axioms open_module_artifact_frame
#print axioms begin_module_artifact_frame
#print axioms views_insert_artifact_coupled
#print axioms commit_hashed_artifact_frame
#print axioms artifact_writer_slice_envMap
#print axioms replay_delta_envMap_sound
#print axioms replay_swap_independent_modules
#print axioms import_hashed_artifact_frame

end Layered.Check
