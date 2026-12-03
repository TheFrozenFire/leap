import Layered.Check.M4Views
import Layered.Check.FootprintRestrict

/-!
# M4 Part I (Step 5): Native Module Artifacts — Checkpoints, Writer Fidelity, and Non-Order-Preserving Replay

Implements Step 5 of `ideas/m4-entry-points-and-footprint.md` Part I over the transparent
extracted artifact functions in `Kernel/Funs.lean`:

1. **`ModuleViews` transaction framing & general `M4InputCoupled` rollback bridge:**
   - `views_clear_view_spec`, `views_begin_spec`, `views_commit_spec`, `views_rollback_general`,
     `views_rollback_no_mod`,
   - `m4_input_rollback_coupled`: lifts `Transaction.lean`'s rollback restoration to full
     `M4InputCoupled`, `WorldAgreesC`, and `EnvJournaled` restoration WITHOUT requiring
     `inp.context = inpC.context` (via `EffectiveCtx` and `inp'.context_reset = true`), WITHOUT
     requiring idle `pending` / `pending_batch`, and handling BOTH `cp.views.current = none` and
     nested active-view rollback `cp.views.current = some cur` (re-establishing `SelectWinner`
     routing via `select_all_viewRoutingCoherent`),
   - `rollback_module_artifact_coupled`: exact two-stage rollback (`checkpoint.module`, then
     `checkpoint.publication`) restoring the pre-`begin_module_artifact` state and popping both
     journal frames,
   - `commit_artifact_checkpoint_frame` and `commit_artifact_checkpoint_coupled`.
2. **Coupled in-view operations (`context`, `flush`, `checkpoint`, `commit_checkpoint`):**
   - `m4_views_context_coupled`: proves `parse.views.Input.context` refreshes `context_reset = true`
     back to `context_reset = false` and preserves `M4InputCoupled` both inside and outside an
     active module view,
   - `m4_flush_idle_coupled`, `m4_checkpoint_coupled`, `m4_commit_checkpoint_coupled` (both nested
     in-view commit, closing-view commit restoring partial definitions, and root-view refusal).
3. **Artifact entry & registration (`open_module_artifact`, `begin_module_artifact`,
   `commit_hashed_artifact`, `import_hashed_artifact`):**
   - `views_insert_artifact_coupled` (with exact `mapGetInstalled` get-after-insert lookup) and
     `views_take_installed_blocks_coupled`,
   - `open_module_artifact_frame` / `open_module_artifact_coupled` and
     `begin_module_artifact_frame` / `begin_module_artifact_coupled`,
   - `commit_hashed_artifact_frame` / `commit_hashed_artifact_coupled` and
     `import_hashed_artifact_frame` / `import_hashed_artifact_coupled` (with exact `views.artifacts`
     `Map.insert` specification and tightened `.Err` branches with no unconstrained existentials).
4. **`parse.artifact.encode` specification & Theorem II.A writer-slice fidelity:**
   - `encode_rows_and_hash_spec`: proves `rows.declarations.val = (blocks.val.map (·.val)).flatten`,
     `addresses.val.length = rows.declarations.val.length`, and exact `SectionHasher.hash` match,
   - `commit_hashed_artifact_writer_slice_sound`, `artifact_writer_slice_sound`, and
     `artifact_writer_slice_envMap`: connects `commit_hashed_artifact` + `encode_rows_and_hash_spec`
     to Theorem II.A (`footprint_structural_restriction` / `footprint_target_entry_and_body`).
5. **`parse.artifact.replay` specification & non-order-preserving replay transport:**
   - `replay_steps_spec`: exact step-by-step decomposition of `parse.artifact.replay` through
     `read_references`, `replay_loop`, `read_tables`, `read_directory`, `read_terms`, `read_blocks`,
     `Reader.end` (`remaining.val = []`), and `literal_dependencies`,
   - `HeadRen.Injective`, `roleCoordMapHead`, `indBlockDecorMapHead`, `replayBindingTable`,
   - `DeltaEntries` / `DeltaWF` and `replay_delta_envMap_sound`: transports any well-formed section
     delta along an arbitrary (possibly non-order-preserving) `EnvMap E_dep E_recv ρ` with
     injectivity preservation, `MapsToHeadRen`-general `DefeqR`/`TypeEqR` transport, exact
     `RecAllowed` preservation (`inductive_recAllowed_mapHead`), and `BindingTable` transport,
   - `replay_swap_independent_modules`: concrete bidirectional injective `EnvMap` transport between
     opposite import orders `E₀ + A + B` and `E₀ + B + A`.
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

/-! ### 1. `ModuleViews` Transaction Helpers & General `M4InputCoupled` Rollback Bridge -/

/-- `ModuleViews.clear_view` resets both `local` and `minted` to empty maps (`len = 0` and
`∀ c, get minted c = ok none`) while keeping `current`, `partial_definitions`, `owner`, `copies`,
`closures`, `base`, `identities`, and `declaration_rows` unchanged. -/
theorem views_clear_view_spec {v v' : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.clear_view v = Result.ok v') :
    v'.current = v.current ∧
    v'.partial_definitions = v.partial_definitions ∧
    v'.owner = v.owner ∧
    v'.copies = v.copies ∧
    v'.closures = v.closures ∧
    v'.base = v.base ∧
    v'.identities = v.identities ∧
    v'.declaration_rows = v.declaration_rows ∧
    mapLenU32 v'.«local» = Result.ok 0#usize ∧
    mapLenU32 v'.minted = Result.ok 0#usize ∧
    (∀ c, mapGetU32 v'.minted c = Result.ok none) := by
  unfold parse.views.ModuleViews.clear_view at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
    cases Result.ok_injective h2
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      map_default_len_zero hm, map_default_len_zero hm, map_default_get_none hm⟩
  · obtain ⟨_, -, h1⟩ := bind_eq_ok h
    split at h1
    · obtain ⟨_, -, h2⟩ := bind_eq_ok h1
      obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
      cases Result.ok_injective h3
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        map_default_len_zero hm, map_default_len_zero hm, map_default_get_none hm⟩
    · obtain ⟨m, hm, h2⟩ := bind_eq_ok h1
      cases Result.ok_injective h2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        map_default_len_zero hm, map_default_len_zero hm, map_default_get_none hm⟩

/-- Lookup in a `storage.Map U32 (U32 × U32)` (e.g., `ModuleViews.declaration_rows`). -/
noncomputable abbrev mapGetU32Pair (m : storage.Map U32 (U32 × U32)) (k : U32) : Result (Option (U32 × U32)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m k

private theorem map_get_undo_irrel {V : Type} {m0 m1 : storage.Map U32 V}
    (hloc : m1.«local» = m0.«local») (hfl : m1.flat = m0.flat) (hrem : m1.removed = m0.removed)
    (k : U32) :
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) m1 k =
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) m0 k := by
  unfold storage.Map.get
  rw [hloc, hfl, hrem]
  congr 1; funext o
  cases o with
  | some _ => rfl
  | none =>
    dsimp only
    split
    · rfl
    · congr 1; funext b1
      split
      · rfl
      · exact get_base_flat _ _ _ _ _ _ _ hfl k

/-- `ModuleViews.begin` preserves `current`, `local`, `minted`, `partial_definitions`, `owner`,
`copies`, `closures`, `base`, `identities`, and `declaration_rows`, recording `mk.current = v.current`. -/
theorem views_begin_spec {v v' : parse.views.ModuleViews} {mk : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = Result.ok (mk, v')) :
    mk.current = v.current ∧ v'.current = v.current ∧
    v'.«local» = v.«local» ∧ v'.minted = v.minted ∧
    v'.partial_definitions = v.partial_definitions ∧
    v'.owner.flat = v.owner.flat ∧ v'.copies.flat = v.copies.flat ∧
    v'.closures = v.closures ∧ v'.base = v.base ∧ v'.identities = v.identities ∧
    (∀ k, mapGetU32 v'.owner k = mapGetU32 v.owner k) ∧
    (∀ k, mapGetU32Vec v'.copies k = mapGetU32Vec v.copies k) ∧
    (∀ k, mapGetU32Pair v'.declaration_rows k = mapGetU32Pair v.declaration_rows k) := by
  unfold parse.views.ModuleViews.begin at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨m1, -, h⟩ := bind_eq_ok h
  obtain ⟨m2, -, h⟩ := bind_eq_ok h
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨m5, hm5, h⟩ := bind_eq_ok h
  obtain ⟨m6, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hBeginGet : ∀ {V : Type} {m0 m0' : storage.Map U32 V},
      storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash m0 = Result.ok m0' →
      m0'.flat = m0.flat ∧
      ∀ k, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0' k =
        storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0 k := by
    intro V m0 m0' hbg
    unfold storage.Map.begin at hbg
    cases hu : m0.undo with
    | none =>
      rw [hu] at hbg
      cases Result.ok_injective hbg
      exact ⟨rfl, fun k => by apply map_get_undo_irrel <;> rfl⟩
    | some _ =>
      rw [hu] at hbg
      obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg
      cases Result.ok_injective hbg
      exact ⟨rfl, fun k => by apply map_get_undo_irrel <;> rfl⟩
  obtain ⟨hf3, hg3⟩ := hBeginGet hm3
  obtain ⟨_, hg4⟩ := hBeginGet hm4
  obtain ⟨hf5, hg5⟩ := hBeginGet hm5
  exact ⟨rfl, rfl, rfl, rfl, rfl, hf3, hf5, rfl, rfl, rfl, hg3, hg5, hg4⟩

/-- `ModuleViews.commit` handles BOTH closing a view (`mark.current = none ∧ v.current.isSome`,
clearing `current := none` and emptying `local` & `minted`) AND nested/outer commits (keeping
`current`, `local`, `minted` unchanged), while always preserving `partial_definitions`, `closures`,
`base`, `identities`, and all lookups in `owner`, `copies`, `declaration_rows`. -/
theorem views_commit_spec {v v' : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.commit v mark = Result.ok v') :
    v'.partial_definitions = v.partial_definitions ∧
    v'.closures = v.closures ∧ v'.base = v.base ∧ v'.identities = v.identities ∧
    (∀ k, mapGetU32 v'.owner k = mapGetU32 v.owner k) ∧
    (∀ k, mapGetU32Vec v'.copies k = mapGetU32Vec v.copies k) ∧
    (∀ k, mapGetU32Pair v'.declaration_rows k = mapGetU32Pair v.declaration_rows k) ∧
    (mark.current = none →
      v'.current = none ∧
      (v.current = none → v'.«local» = v.«local» ∧ v'.minted = v.minted) ∧
      (v.current.isSome = true →
        mapLenU32 v'.«local» = Result.ok 0#usize ∧
        mapLenU32 v'.minted = Result.ok 0#usize ∧
        ∀ c, mapGetU32 v'.minted c = Result.ok none)) ∧
    (mark.current.isSome = true →
      v'.current = v.current ∧ v'.«local» = v.«local» ∧ v'.minted = v.minted) := by
  have hCommitGet : ∀ {V : Type} {m0 m0' : storage.Map U32 V},
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash m0 = Result.ok m0' →
      ∀ k, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0' k =
        storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32) m0 k := by
    intro V m0 m0' hcm k
    unfold storage.Map.commit at hcm
    obtain ⟨_, -, hcm⟩ := bind_eq_ok hcm
    obtain ⟨_, -, hcm⟩ := bind_eq_ok hcm
    obtain ⟨⟨o1, v1⟩, -, hcm⟩ := bind_eq_ok hcm
    change (if core.option.Option.is_none o1 = true then _ else _) = _ at hcm
    cases ho : core.option.Option.is_none o1 <;> rw [ho] at hcm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcm
      cases Result.ok_injective hcm
      apply map_get_undo_irrel <;> rfl
    · simp only [↓reduceIte] at hcm
      cases Result.ok_injective hcm
      apply map_get_undo_irrel <;> rfl
  unfold parse.views.ModuleViews.commit at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  obtain ⟨m5, hm5, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  have hg3 := hCommitGet hm3
  have hg4 := hCommitGet hm4
  have hg5 := hCommitGet hm5
  by_cases hm : core.option.Option.is_none mark.current = true
  · simp only [hm, ↓reduceIte] at h
    have hmNone : mark.current = none := by
      cases hc : mark.current with | none => rfl | some _ => simp [hc, core.option.Option.is_none] at hm
    by_cases hv : core.option.Option.is_some v.current = true
    · simp only [hv, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨hcur, hpd, how, hcop, hcl, hba, hid, hdr, hloc, hmint, hmintG⟩ := views_clear_view_spec h
      refine ⟨hpd, hcl, hba, hid,
        (fun k => by rw [how]; exact hg3 k),
        (fun k => by rw [hcop]; exact hg5 k),
        (fun k => by rw [hdr]; exact hg4 k),
        fun _ => ⟨hcur, ?_, fun _ => ⟨hloc, hmint, hmintG⟩⟩,
        fun hms => by rw [hmNone] at hms; cases hms⟩
      intro hvn; rw [hvn] at hv; cases hv
    · have hvF : core.option.Option.is_some v.current = false := by
        cases hc : core.option.Option.is_some v.current <;> simp_all
      have hvn : v.current = none := by
        cases hc : v.current with
        | none => rfl
        | some _ => simp [hc, core.option.Option.is_some] at hvF
      simp only [hvF, Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl, rfl, hg3, hg5, hg4,
        fun _ => ⟨hvn, fun _ => ⟨rfl, rfl⟩, fun hvs => by rw [hvn] at hvs; cases hvs⟩,
        fun hms => by rw [hmNone] at hms; cases hms⟩
  · have hmF : core.option.Option.is_none mark.current = false := by
      cases hc : core.option.Option.is_none mark.current <;> simp_all
    simp only [hmF, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, hg3, hg5, hg4,
      (fun hmn => by rw [hmn] at hmF; cases hmF),
      fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- **General `ModuleViews.rollback` specification (Audit Item 3.3):**
handles BOTH:
1. rollback to a mark outside a view (`mark.current = none`): leaves `v'.current = none`,
   `v'.partial_definitions.val = []`, and empty `local` and `minted` (`len = 0`, `∀ c, get = none`),
2. **nested active-view rollback** (`mark.current = some cur`): keeps `v'.current = some cur` and
   `v'.partial_definitions = v.partial_definitions`, clears `minted` (`len = 0`, `∀ c, get = none`),
   and runs `select_all` so every routed `(d, c)` in `v'.local` is a `SelectWinner v' t ev d c`! -/
theorem views_rollback_general {v v' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.rollback v t ev mark = Result.ok v') :
    v'.current = mark.current ∧
    (mark.current = none →
      v'.partial_definitions.val = [] ∧
      mapLenU32 v'.«local» = Result.ok 0#usize ∧
      mapLenU32 v'.minted = Result.ok 0#usize ∧
      ∀ c, mapGetU32 v'.minted c = Result.ok none) ∧
    (∀ cur, mark.current = some cur →
      ∃ self1,
        self1.current = some cur ∧
        self1.partial_definitions = v.partial_definitions ∧
        mapLenU32 self1.minted = Result.ok 0#usize ∧
        (∀ c, mapGetU32 self1.minted c = Result.ok none) ∧
        parse.views.ModuleViews.select_all self1 t ev = Result.ok (.Ok (), v') ∧
        v'.partial_definitions = v.partial_definitions ∧
        mapLenU32 v'.minted = Result.ok 0#usize ∧
        (∀ c, mapGetU32 v'.minted c = Result.ok none) ∧
        ∀ d c, mapGetU32 v'.«local» d = Result.ok (some c) →
          c ≠ d ∧ SelectWinner v' t ev d c) := by
  unfold parse.views.ModuleViews.rollback at h
  iterate 13 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨v1, v2⟩, hv12, h⟩ := bind_eq_ok h
  obtain ⟨self1, hcv, h⟩ := bind_eq_ok h
  obtain ⟨hcur1, hpd1, _, _, _, _, _, _, hloc1, hmint1, hmintG1⟩ := views_clear_view_spec hcv
  cases hm : mark.current with
  | none =>
    have hv2Empty : v2.val = [] := by
      simp only [hm, core.option.Option.is_none, Option.isNone, ↓reduceIte] at hv12
      obtain ⟨_, -, hv12⟩ := bind_eq_ok hv12
      obtain ⟨v4, hv4, hv12⟩ := bind_eq_ok hv12
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hv12)
      unfold alloc.vec.Vec.clear at hv4
      cases Result.ok_injective hv4; rfl
    have hcurNone : self1.current = none := hcur1.trans hm
    have hs : core.option.Option.is_some self1.current = false := by rw [hcurNone]; rfl
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨hcurNone, fun _ => ⟨by rw [hpd1]; exact hv2Empty, hloc1, hmint1, hmintG1⟩,
      fun _ hc => by cases hc⟩
  | some cur =>
    have hv2Eq : v2 = v.partial_definitions := by
      simp only [hm, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at hv12
      exact (Prod.mk.inj (Result.ok_injective hv12)).2.symm
    have hcurSome : self1.current = some cur := hcur1.trans hm
    have hs : core.option.Option.is_some self1.current = true := by rw [hcurSome]; rfl
    simp only [hs, ↓reduceIte] at h
    obtain ⟨⟨rSel, self2⟩, hsel, h⟩ := bind_eq_ok h
    unfold core.result.Result.expect at h
    cases rSel with
    | Err _ =>
      obtain ⟨_, hfail, _⟩ := bind_eq_ok h
      simp at hfail
    | Ok u =>
      cases u
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hself2Eq, _, hWin⟩ := select_all_views_frame hsel
      have hcur2 : v'.current = some cur := by rw [hself2Eq]; exact hcurSome
      have hpd2 : v'.partial_definitions = v.partial_definitions := by
        rw [hself2Eq, hpd1]; exact hv2Eq
      have hmint2 : mapLenU32 v'.minted = Result.ok 0#usize := by rw [hself2Eq]; exact hmint1
      have hmintG2 : ∀ c, mapGetU32 v'.minted c = Result.ok none := fun c => by
        rw [hself2Eq]; exact hmintG1 c
      refine ⟨hcur2, (fun hc => by cases hc), fun cur' hcurEq => ?_⟩
      cases Option.some.inj hcurEq
      refine ⟨self1, hcurSome, hpd1.trans hv2Eq, hmint1, hmintG1, hsel, hpd2, hmint2, hmintG2,
        fun d c hl => ?_⟩
      have hw := hWin rfl d c hl
      refine ⟨hw.1, ?_⟩
      unfold SelectWinner parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hw ⊢
      rw [hself2Eq]; exact hw.2

/-- `ModuleViews.rollback` to a mark taken outside a view (`mark.current = none`) leaves no active
view (`v'.current = none`), empties `partial_definitions`, and resets `local` and `minted` to empty. -/
theorem views_rollback_no_mod {v v' : parse.views.ModuleViews} {t : term.Terms} {ev : env.Environment}
    {mark : parse.views.ViewsMark}
    (hm : mark.current = none)
    (h : parse.views.ModuleViews.rollback v t ev mark = Result.ok v') :
    v'.current = none ∧
    v'.partial_definitions.val = [] ∧
    mapLenU32 v'.«local» = Result.ok 0#usize ∧
    mapLenU32 v'.minted = Result.ok 0#usize ∧
    (∀ c, mapGetU32 v'.minted c = Result.ok none) := by
  obtain ⟨hcur, hNone, _⟩ := views_rollback_general h
  obtain ⟨hpd, hloc, hmint, hmintG⟩ := hNone hm
  exact ⟨hcur.trans hm, hpd, hloc, hmint, hmintG⟩

/-- Law for `settle_batch`'s `Result::map_err` diagnostic formatter: because it only borrows
`&self.t` read-only to format an error message, it returns `t` unchanged for ANY verdict
(`.Ok ()` or `.Err e`). Generalizes `MapErrOkLaw` to failing worker batches during rollback. -/
def MapErrTermsPreservedLaw : Prop :=
  ∀ (r : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (t : parse.Input.settle_batch.closure)
    (r' : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (t' : parse.Input.settle_batch.closure),
    core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (r', t') → t' = t

private theorem recheck_frame_fields {inp inp' : parse.Input} {batch : parse.PendingBatch}
    {seen : Slice Bool} {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (h : parse.Input.recheck inp batch seen before = Result.ok (o, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.env = inp.env ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch := by
  unfold parse.Input.recheck at h
  iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, _⟩, -, h⟩ := bind_eq_ok h
  cases r with
  | Ok _ =>
    iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Err _ =>
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem recheck_terms_preserves (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} {batch : parse.PendingBatch}
    {seen : Slice Bool} {before : Usize} {o : Option (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (h : parse.Input.recheck inp batch seen before = Result.ok (o, inp')) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels := by
  unfold parse.Input.recheck at h
  obtain ⟨t, hfr, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟨terms, lease⟩, t1⟩, hfk, h⟩ := bind_eq_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, _⟩ :=
    terms_freeze_ok hok hlw hinst (fun x o0 back hg => hArc x o0 back hg) hfr
  obtain ⟨_, _, _, hok1, hlw1, hinst1, _, _, _, hcn1, hcm1, hcl1, _⟩ :=
    terms_fork_leased_ok hokF hlwF hinstF hfk
  have finishRetire : ∀ {t2 : term.Terms}, term.Terms.retire t1 lease = Result.ok t2 →
      StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ InstOK t2 ∧
      arenaVals t2.scope.nodes = arenaVals inp.t.scope.nodes ∧
      arenaVals t2.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
      arenaVals t2.u.levels = arenaVals inp.t.u.levels := by
    intro t2 hret
    obtain ⟨hok2, hlw2, hinst2, _, _, hcn2, hcm2, hcl2⟩ := terms_retire_ok hok1 hlw1 hinst1 hret
    exact ⟨hok2, hlw2, hinst2,
      arenaVals_eq_of_cells hok.terms.nodesWF hok2.terms.nodesWF (fun k => (hcn2 k).trans ((hcn1 k).trans (hcnF k))),
      arenaVals_eq_of_cells hok.terms.metasWF hok2.terms.metasWF (fun k => (hcm2 k).trans ((hcm1 k).trans (hcmF k))),
      arenaVals_eq_of_cells hlw.mem hlw2.mem (fun k => (hcl2 k).trans ((hcl1 k).trans (hclF k)))⟩
  cases r with
  | Ok _ =>
    iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t2, hret, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact finishRetire hret
  | Err _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t2, hret, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact finishRetire hret

private theorem settle_batch_loop_terms_preserves (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms) (b : Bool)
      (v : alloc.vec.Vec nbe.Store) (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic)))
      (t' : term.Terms) (b' : Bool) (v' : alloc.vec.Vec nbe.Store) (seen' : alloc.vec.Vec Bool)
      (earliest' panic1' : Option (Usize × (error_ast.Error error.Diagnostic))),
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 =
        Result.ok (t', b', v', seen', earliest', panic1') →
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      arenaVals t'.scope.nodes = arenaVals t.scope.nodes ∧
      arenaVals t'.scope.«meta» = arenaVals t.scope.«meta» ∧
      arenaVals t'.u.levels = arenaVals t.u.levels := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 t' b' v' seen' earliest' panic1' hok hlw hinst h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨rfl, _⟩ := hinj
    exact ⟨hok, hlw, hinst, rfl, rfl, rfl⟩
  | some d =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨t1, hret, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hlw1, hinst1, _, _, hcn1, hcm1, hcl1⟩ := terms_retire_ok hok hlw hinst hret
    obtain ⟨⟨_, _, _, _, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨hok', hlw', hinst', hN', hM', hL'⟩ :=
      ih iter1 t1 _ _ _ _ _ t' b' v' seen' earliest' panic1' hok1 hlw1 hinst1 h
    exact ⟨hok', hlw', hinst',
      hN'.trans (arenaVals_eq_of_cells hok.terms.nodesWF hok1.terms.nodesWF hcn1),
      hM'.trans (arenaVals_eq_of_cells hok.terms.metasWF hok1.terms.metasWF hcm1),
      hL'.trans (arenaVals_eq_of_cells hlw.mem hlw1.mem hcl1)⟩

private theorem release_batch_frame_fields {inp inp' : parse.Input} {batch : parse.PendingBatch}
    (h : parse.Input.release_batch inp batch = Result.ok inp') :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.t = inp.t ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
    env.Environment.retire_snapshot inp.env batch.snapshot = Result.ok inp'.env := by
  unfold parse.Input.release_batch at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, he⟩

/-- `parse.Input.finish` preserves term-store invariants, `arenaVals`, `EnvJournaled`,
`InMemoryArenaWF`, and `views` / `root` / `context` / `generations` / `transaction` even when
`inp.pending` and `inp.pending_batch` are NON-EMPTY and workers return `.Err` or panic! -/
private theorem finish_any_result_preserves (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsPreservedLaw)
    {inp inp' : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (h : parse.Input.finish inp = Result.ok (r, inp')) :
    inp'.root = inp.root ∧ inp'.context = inp.context ∧ inp'.generations = inp.generations ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels ∧
    InMemoryArenaWF inp'.env.names ∧ InMemoryArenaWF inp'.env.name_keys ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold parse.Input.finish at h
  simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, self0⟩, hsb, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold parse.Input.settle_batch at hsb
  simp only [core.option.Option.take, Aeneas.Std.uncurry_apply_pair] at hsb
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨⟨_, v1⟩, htake, hsb⟩ := bind_eq_ok hsb
  have hv1Empty : v1.val = [] := by
    unfold core.mem.take at htake
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
    rfl
  obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
  obtain ⟨⟨t1, _, _, _, _, _⟩, hloop, hsb⟩ := bind_eq_ok hsb
  obtain ⟨hok1, hlw1, hinst1, hN1, hM1, hL1⟩ :=
    settle_batch_loop_terms_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok hlw hinst hloop
  obtain ⟨⟨self1, batch1, verdict⟩, hbr, hsb⟩ := bind_eq_ok hsb
  have h1 : self1.root = inp.root ∧ self1.context = inp.context ∧ self1.generations = inp.generations ∧
      self1.views = inp.views ∧ self1.transaction = inp.transaction ∧
      self1.env = inp.env ∧ self1.pending.val = [] ∧ self1.pending_batch = none ∧
      StoreOK self1.t.u.levels self1.t.scope ∧ LevelArenaWF self1.t.u.levels ∧ InstOK self1.t ∧
      arenaVals self1.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
      arenaVals self1.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
      arenaVals self1.t.u.levels = arenaVals inp.t.u.levels := by
    split at hbr
    · split at hbr
      · iterate 3 obtain ⟨_, -, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
      · obtain ⟨⟨self2, _, _⟩, hbr2, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
        split at hbr2
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
        · split at hbr2
          · split at hbr2
            · obtain ⟨⟨_, self3⟩, hrec, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨_, -, hbr2⟩ := bind_eq_ok hbr2
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              obtain ⟨hr, hc, hg, hv, ht, hev, hp3, hpb3⟩ := recheck_frame_fields hrec
              obtain ⟨hok3, hlw3, hinst3, hN3, hM3, hL3⟩ :=
                recheck_terms_preserves hArc hok1 hlw1 hinst1 hrec
              exact ⟨hr, hc, hg, hv, ht, hev, by rw [hp3]; exact hv1Empty, hpb3,
                hok3, hlw3, hinst3, hN3.trans hN1, hM3.trans hM1, hL3.trans hL1⟩
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr2)
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hbr)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv1Empty, rfl, hok1, hlw1, hinst1, hN1, hM1, hL1⟩
  obtain ⟨hr1, hc1, hg1, hv1, ht1, hev1, hp1, hpb1, hokS1, hlwS1, hinstS1, hNS1, hMS1, hLS1⟩ := h1
  cases batch1 with
  | none =>
    obtain ⟨⟨_, c⟩, hme, hsb⟩ := bind_eq_ok hsb
    have hcEq := hMapErr verdict self1.t _ c hme
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
    subst hcEq
    exact ⟨hr1, hc1, hg1, hv1, ht1, hp1, hpb1, hokS1, hlwS1, hinstS1, hNS1, hMS1, hLS1,
      by rw [hev1]; exact hwfN, by rw [hev1]; exact hwfK, fun _ hj => by rw [hev1]; exact hj⟩
  | some batch2 =>
    obtain ⟨self2, hrel, hsb⟩ := bind_eq_ok hsb
    obtain ⟨⟨_, c⟩, hme, hsb⟩ := bind_eq_ok hsb
    have hcEq := hMapErr verdict self2.t _ c hme
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
    subst hcEq
    obtain ⟨hr2, hc2, hg2, hv2, ht2, htt2, hp2, hpb2, hret⟩ := release_batch_frame_fields hrel
    rw [hev1] at hret
    have hretEnv : InMemoryArenaWF self2.env.names ∧ InMemoryArenaWF self2.env.name_keys ∧
        ∀ snaps, EnvJournaled inp.env snaps → EnvJournaled self2.env snaps := by
      obtain ⟨hdec, hnm, hni, _, _, _, _, _, hcn, hck⟩ := retire_snapshot_framing hret
      unfold env.Environment.retire_snapshot at hret
      obtain ⟨a, ha, hret⟩ := bind_eq_ok hret
      obtain ⟨a1, ha1, hret⟩ := bind_eq_ok hret
      obtain ⟨_, -, hret⟩ := bind_eq_ok hret
      obtain ⟨_, -, hret⟩ := bind_eq_ok hret
      have hretEq := Result.ok_injective hret
      have hwfRet : ∀ {α : Type} {ar ar' : verified_arena.Arena α} {l : verified_arena.ArenaLease},
          InMemoryArenaWF ar → verified_arena.Arena.retire ar l = Result.ok ar' →
          InMemoryArenaWF ar' ∧ arenaVals ar' = arenaVals ar := by
        intro α ar ar' l hwf hr0
        unfold verified_arena.Arena.retire at hr0
        obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0
        obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0
        cases Result.ok_injective hr0
        exact ⟨⟨hwf.unpacked, hwf.baseLen, hwf.bounded⟩, rfl⟩
      obtain ⟨hwN', hvN'⟩ := hwfRet hwfN ha
      obtain ⟨hwK', hvK'⟩ := hwfRet hwfK ha1
      refine ⟨by rw [← hretEq]; exact hwN', by rw [← hretEq]; exact hwK', fun snaps hj => ?_⟩
      obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := hj
      rw [← hretEq]
      refine ⟨j1, j2, j3, j4, j5, j6, ?_⟩
      rw [List.pairwise_append] at j7 ⊢
      refine ⟨j7.1, List.pairwise_singleton _ _, fun e he e' he' => ?_⟩
      simp only [List.mem_singleton] at he'
      subst he'
      obtain ⟨h1, h2⟩ := j7.2.2 e he inp.env (List.mem_singleton_self _)
      exact ⟨by dsimp only; rw [hvN']; exact h1, by dsimp only; rw [hvK']; exact h2⟩
    exact ⟨hr2.trans hr1, hc2.trans hc1, hg2.trans hg1, hv2.trans hv1, ht2.trans ht1,
      by rw [hp2]; exact hp1, hpb2.trans hpb1,
      by rw [htt2]; exact hokS1, by rw [htt2]; exact hlwS1, by rw [htt2]; exact hinstS1,
      by rw [htt2]; exact hNS1, by rw [htt2]; exact hMS1, by rw [htt2]; exact hLS1,
      hretEnv.1, hretEnv.2.1, hretEnv.2.2⟩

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
              obtain ⟨hr, hc, hg, hv, ht, _, _, _⟩ := recheck_frame_fields hrec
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
    obtain ⟨hr2, hc2, hg2, hv2, ht2, _, _, _, _⟩ := release_batch_frame_fields hrel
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
    obtain ⟨_, _, _, hv2, ht2, _, _, _, _⟩ := release_batch_frame_fields hrel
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

/-- Extra physical fields preserved/reset by a successful `parse.transaction.Input.rollback`
(including `inp'.context_reset = true`!). -/
theorem input_rollback_extra_fields {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    inp'.root = inp.root ∧
    inp'.context = inp.context ∧
    inp'.context_reset = true ∧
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
    obtain ⟨hs3Eq, _⟩ := hffSpec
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs3Eq, hs2Eq]; exact hroot1
    · rw [hs3Eq, hs2Eq]; exact hctx1
    · rw [hs3Eq, hs2Eq]
    · rw [hs3Eq, hs2Eq]; exact hgen1
    · rw [hs3Eq]; exact hStE
    · rw [hs3Eq]; exact hChk
    · unfold declaration.identical.Input.forget_fingerprints at hff
      obtain ⟨f, hf, hff⟩ := bind_eq_ok hff
      cases Result.ok_injective hff
      exact FingerprintsValidFor.empty hf

/-- **Headline Theorem (General `M4InputCoupled` Rollback Soundness — Audit Item 3.3):**
restores full `M4InputCoupled`, `WorldAgreesC`, and `EnvJournaled` on `parse.transaction.Input.rollback`:
- **NO `inp.context = inpC.context` assumption:** uses `inp'.context_reset = true` and `EffectiveCtx`
  (only requiring `inp.context.live = false`, `inp.context.generation ≤ inp.generations`, and
  `inpC.generations ≤ inp.generations`),
- **NO idle-batch restriction:** works even when `inp.pending` and `inp.pending_batch` are non-empty
  and workers fail or panic during `finish`,
- **Handles BOTH modes:** `cp.views.current = none` (vacuous `hActive`, clearing view & partial
  definitions) AND **nested active-view rollback** `cp.views.current = some cur` (re-establishing
  `ViewRoutingCoherent` and `SelectWinner` routing via `select_all_viewRoutingCoherent`)! -/
theorem m4_input_rollback_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsPreservedLaw)
    {inp inpC inp' : parse.Input} {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    {snaps : List env.Environment} {T : M4Target} {hE₀ : EnvWF T.base.E}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (hCC : inpC.env.checking_cache = none)
    (hCCoupled : M4InputCoupled inpC T)
    (hCNotFail : inpC.transaction_failed = false)
    (hCJobsEmpty : inpC.jobs.val = [])
    (hCWA : ∀ ctxC, EffectiveCtx inpC ctxC →
      WorldAgreesC (staticWorld inpC.t inpC.env ctxC ctxC.known) T.base.g T.base.K
        (T.toLogicalWorld inpC hE₀))
    (hrootEq : inp.root = inpC.root)
    (hliveInp : inp.context.live = false)
    (hgenLeInp : inp.context.generation.val ≤ inp.generations.val)
    (hgenGe : inpC.generations.val ≤ inp.generations.val)
    (hpN : arenaVals inpC.t.scope.nodes <+: arenaVals inp.t.scope.nodes)
    (hpM : arenaVals inpC.t.scope.«meta» <+: arenaVals inp.t.scope.«meta»)
    (hpL : arenaVals inpC.t.u.levels <+: arenaVals inp.t.u.levels)
    (hcp : term.Terms.checkpoint inpC.t = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hag0 : EnvAgrees inpC.env e0)
    (hn : cp.names.val = arenaLen inpC.env.names)
    -- Vacuous when `cp.views.current = none`; for nested active-view rollback, records that the
    -- enclosing active view's `current`, `partial_definitions`, and owner/includes witness match `inpC`:
    (hActive : ∀ cur, cp.views.current = some cur →
      inpC.views.current = some cur ∧
      inp.views.partial_definitions = inpC.views.partial_definitions ∧
      ∀ orig ∈ inpC.views.partial_definitions.val, ∀ owner,
        mapGetU32 inpC.views.owner orig.name = Result.ok (some owner) →
        parse.views.ModuleViews.includes inpC.views cur owner = Result.ok true →
        mapGetU32 inp'.views.owner orig.name = Result.ok (some owner) ∧
        parse.views.ModuleViews.includes inp'.views cur owner = Result.ok true)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    M4InputCoupled inp' T ∧
    (∃ ctxC, EffectiveCtx inp' ctxC ∧
      WorldAgreesC (staticWorld inp'.t inp'.env ctxC ctxC.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) ∧
    EnvJournaled inp'.env snaps ∧
    EnvAgrees inp'.env inpC.env ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
    inp'.views.current = cp.views.current ∧
    inp'.context_reset = true ∧
    (cp.views.current = none → inp'.views.partial_definitions.val = []) ∧
    (∀ cur, cp.views.current = some cur →
      ∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
        c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
    inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
    inp'.env.checking_cache = none ∧
    arenaVals inp'.t.scope.nodes = arenaVals inpC.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inpC.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels := by
  obtain ⟨rowsC, ctxC, hrootC, hokC, hlwC, hinstC, hntC, hEffC, _, _, hEC, hknOKC, hPmcC, _, _,
    _, _, _, _, _, hCovC⟩ := hCCoupled
  simp only [hCNotFail, ↓reduceIte] at hCovC
  have hWA0 := hCWA ctxC hEffC
  -- Unfold rollback directly using `finish_any_result_preserves` (no idle-batch assumption!):
  have hCore : StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      arenaVals inp'.t.scope.nodes = arenaVals inpC.t.scope.nodes ∧
      arenaVals inp'.t.scope.«meta» = arenaVals inpC.t.scope.«meta» ∧
      arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels ∧
      EnvJournaled inp'.env snaps ∧ EnvAgrees inp'.env e0 ∧
      InMemoryArenaWF inp'.env.names ∧ InMemoryArenaWF inp'.env.name_keys ∧
      inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views := by
    have hrb := h
    unfold parse.transaction.Input.rollback at hrb
    obtain ⟨r, -, hrb⟩ := bind_eq_ok hrb
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hrb)).1
    | Ok _ =>
      obtain ⟨⟨_, self1⟩, hfin, hrb⟩ := bind_eq_ok hrb
      obtain ⟨_, _, _, hvw1, _, hp1, hpb1, hok1, hlw1, hinst1, hN1, hM1, hL1, hwfN1, hwfK1, hj1⟩ :=
        finish_any_result_preserves hArc hMapErr hok hlw hinst hwfN hwfK hfin
      obtain ⟨v, hv, hrb⟩ := bind_eq_ok hrb
      have hvE : v.val = [] := by unfold alloc.vec.Vec.clear at hv; cases Result.ok_injective hv; rfl
      obtain ⟨self2, hcl, hrb⟩ := bind_eq_ok hrb
      obtain ⟨t, hfr, hrb⟩ := bind_eq_ok hrb
      obtain ⟨t1, hrw, hrb⟩ := bind_eq_ok hrb
      obtain ⟨self3, hff, hrb⟩ := bind_eq_ok hrb
      obtain ⟨e, he, hrb⟩ := bind_eq_ok hrb
      obtain ⟨im, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨im1, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨im2, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨⟨iter, v1⟩, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v2, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v3, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v4, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨v5, -, hrb⟩ := bind_eq_ok hrb
      obtain ⟨mv, hmv, hrb⟩ := bind_eq_ok hrb
      obtain ⟨-, hev⟩ := Prod.mk.inj (Result.ok_injective hrb)
      unfold parse.transaction.Input.clear_checking_stores at hcl
      obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
      obtain ⟨_, -, hcl⟩ := bind_eq_ok hcl
      cases Result.ok_injective hcl
      unfold declaration.identical.Input.forget_fingerprints at hff
      obtain ⟨_, -, hff⟩ := bind_eq_ok hff
      cases Result.ok_injective hff
      obtain ⟨hmN, hmL⟩ := terms_checkpoint_spec hcp
      have hn0 : cp.names.val = (arenaVals e0.names).length := by
        rw [hn, ← arenaVals_length hntC.1, hag0.2.2.2.2.2.2.1]
      have hnk0 : cp.names.val = (arenaVals e0.name_keys).length := by
        rw [hn, hntC.2.2.1, ← arenaVals_length hntC.2.1, hag0.2.2.2.2.2.2.2]
      obtain ⟨hokF, hlwF, -, hcnF, hcmF, hclF, -⟩ :=
        terms_freeze_ok hok1 hlw1 hinst1 (fun x o0 back hg => hArc x o0 back hg) hfr
      have hvN := arenaVals_eq_of_cells hok1.terms.nodesWF hokF.terms.nodesWF hcnF
      have hvM := arenaVals_eq_of_cells hok1.terms.metasWF hokF.terms.metasWF hcmF
      have hvL := arenaVals_eq_of_cells hlw1.mem hlwF.mem hclF
      obtain ⟨hok', hlw', hinst', hN, hM, hL⟩ := terms_rewind_restores hArc hokC hlwC hokF hlwF
        (by rw [hvN, hN1]; exact hpN) (by rw [hvM, hM1]; exact hpM)
        (by rw [hvL, hL1]; exact hpL) hmN hmL hrw
      obtain ⟨hj', hag, hwN', hwK', hC⟩ :=
        env_rollback_journaled hArc (hj1 _ hj) hwfN1 hwfK1 hn0 hnk0 he
      have hmv' : parse.views.ModuleViews.rollback inp.views t1 e cp.views = Result.ok mv := by
        rw [← hvw1]; exact hmv
      subst hev
      exact ⟨hok', hlw', hinst', hN, hM, hL, hj', hag, hwN', hwK', hC, rfl, rfl, hp1, hpb1, hvE, hmv'⟩
  obtain ⟨hok', hlw', hinst', hN, hM, hL, hj', hag', hwN', hwK', hcc', htx', htf', hp', hpb', hjb', hvw'⟩ := hCore
  have hagC : EnvAgrees inp'.env inpC.env := hag'.trans hag0.symm
  have hcN := arenaCell_agree hokC.terms.nodesWF hok'.terms.nodesWF hN
  have hcM := arenaCell_agree hokC.terms.metasWF hok'.terms.metasWF hM
  have hcL := arenaCell_agree hlwC.mem hlw'.mem hL
  have hlL := arenaLen_agree hlwC.mem hlw'.mem hL
  have hE' : EnvOK inp'.t inp'.env ctxC rowsC := hEC.agree hcN hlL hagC (.inl hcc') hwN'
  have hnt' : NameTablesOK inp'.env := NameTablesOK.agree hntC hagC hwN' hwK'
  have hW : staticWorld inp'.t inp'.env ctxC ctxC.known = staticWorld inpC.t inpC.env ctxC ctxC.known :=
    staticWorld_agree hokC hok' hlwC hlw' hcN hcM hcL hagC hcc' hCC hEC.table hntC.1 hwN' hntC.2.1 hwK'
  obtain ⟨hroot', hctx', hcr', hgen', hst', hchk', hfp'⟩ := input_rollback_extra_fields h
  obtain ⟨hcur', hRbNone, hRbSome⟩ := views_rollback_general hvw'
  have hEff' : EffectiveCtx inp' ctxC :=
    ⟨hEffC.1, by rw [hgen']; exact Nat.le_trans hEffC.2.1 hgenGe,
     fun h0 => by rw [hcr'] at h0; cases h0⟩
  have hknOK' : KnownOK inp'.env ctxC ctxC.known := by
    intro o s hm
    exact (resolve_congr (fun k => nameGet_agree hagC k) ctxC s).trans (hknOKC o s hm)
  have hPmcVrc : PartialMaskCoherent inp' rowsC ∧ ViewRoutingCoherent inp' rowsC := by
    cases hcv : cp.views.current with
    | none =>
      obtain ⟨hpd', hloc', hmint', hmintG'⟩ := hRbNone hcv
      refine ⟨⟨fun _ => hpd', by rw [hpd']; exact .nil, fun orig hm => by rw [hpd'] at hm; cases hm⟩,
        ⟨fun _ => ⟨hloc', hmint', hmintG'⟩, fun hne => (hne (hcur'.trans hcv)).elim⟩⟩
    | some cur =>
      obtain ⟨self1, hcur1, hpd1, hmint1, hmintG1, hsel, hpd', hmint', hmintG', hWin⟩ := hRbSome cur hcv
      obtain ⟨hcurCeq, hpdEq, hOwInc⟩ := hActive cur hcv
      have hpdC : inp'.views.partial_definitions = inpC.views.partial_definitions := hpd'.trans hpdEq
      have hPmc' : PartialMaskCoherent inp' rowsC := by
        refine ⟨(fun h0 => by rw [hcur', hcv] at h0; cases h0), (by rw [hpdC]; exact hPmcC.2.1), ?_⟩
        intro orig hmem
        rw [hpdC] at hmem
        obtain ⟨hp, hrok, ⟨cur0, owner, hcurC, howC, hne, hincC⟩, hmask⟩ := hPmcC.2.2 orig hmem
        have hcurEq : cur0 = cur := Option.some.inj (hcurC.symm.trans hcurCeq)
        subst hcurEq
        obtain ⟨how', hinc'⟩ := hOwInc orig hmem owner howC hincC
        have hxN : ArenaExtends inpC.t.scope.nodes inp'.t.scope.nodes := fun k v hv => by
          rw [congrFun hcN k]; exact hv
        have hxNm : ArenaExtends inpC.env.names inp'.env.names := fun k v hv => by
          have hcn := arenaCell_agree hntC.1 hwN' hagC.2.2.2.2.2.2.1
          rw [congrFun hcn k]; exact hv
        have hrok' : DeclRowOK inp'.t inp'.env orig :=
          DeclRowOK.mono hrok hxN (by omega) hxNm hntC.1 hwN'
        exact ⟨hp, hrok', ⟨cur0, owner, hcur'.trans hcv, how', hne, hinc'⟩, hmask⟩
      have hVrc' : ViewRoutingCoherent inp' rowsC := by
        have hselV := select_all_viewRoutingCoherent (inp := { inp' with views := self1 })
          (rows := rowsC) (by dsimp only; rw [hcur1]; simp) (fun c => hmintG1 c) hsel
        exact hselV
      exact ⟨hPmc', hVrc'⟩
  have hC' : M4InputCoupled inp' T := by
    refine ⟨rowsC, ctxC, hroot'.trans (hrootEq.trans hrootC), hok', hlw', hinst', hnt',
      hEff', by rw [hctx']; exact hliveInp, by rw [hctx', hgen']; exact hgenLeInp,
      hE', hknOK', hPmcVrc.1, hPmcVrc.2, hfp', hpb',
      (fun s hs => by rw [hst'] at hs; cases hs), hchk',
      (fun job hj0 => by rw [hjb'] at hj0; cases hj0),
      (fun j1 hj1 => by rw [hjb'] at hj1; cases hj1), ?_⟩
    simp only [htf', ↓reduceIte]
    intro n d hr hu hp0
    rcases hCovC n d hr hu hp0 with hres | ⟨job, hjm, _⟩
    · exact .inl hres
    · rw [hCJobsEmpty] at hjm; cases hjm
  have hWA' : WorldAgreesC (staticWorld inp'.t inp'.env ctxC ctxC.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE₀) := by
    have hLEq : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inpC hE₀ := by
      unfold M4Target.toLogicalWorld M1Target.toLogicalWorld
      rw [hcN, hcL]
    rw [hW, hLEq]; exact hWA0
  exact ⟨hC', ⟨ctxC, hEff', hWA'⟩, hj', hagC, hp', hpb', hjb', hcur', hcr',
    fun h0 => (hRbNone h0).1,
    (fun cur hcur => by obtain ⟨_, _, _, _, _, _, _, _, _, hWin⟩ := hRbSome cur hcur; exact hWin),
    htx', htf', hcc', hN, hM, hL⟩

/-- **Headline Theorem (`parse.artifact.Input.rollback_module_artifact` Soundness):**
exact two-stage rollback of a module artifact (`checkpoint.module`, then `checkpoint.publication`),
restoring the pre-`begin_module_artifact` `M4InputCoupled` state, `WorldAgreesC`, and popping both
environment journal frames (`snaps ++ [ePub, eMod] → snaps`) — WITHOUT requiring `inp.context = inpMod.context`
or idle `pending` / `pending_batch`. -/
theorem rollback_module_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrTermsPreservedLaw)
    {inp inpPub inpMod inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {ePub eMod : env.Environment} {snaps : List env.Environment}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : InMemoryArenaWF inp.env.names) (hwfK : InMemoryArenaWF inp.env.name_keys)
    (hliveInp : inp.context.live = false)
    (hgenLeInp : inp.context.generation.val ≤ inp.generations.val)
    -- Module checkpoint premises (`inpMod`):
    (hModCC : inpMod.env.checking_cache = none)
    (hModCoupled : M4InputCoupled inpMod T)
    (hModNotFail : inpMod.transaction_failed = false)
    (hModJobsEmpty : inpMod.jobs.val = [])
    (hModWA : ∀ ctxM, EffectiveCtx inpMod ctxM →
      WorldAgreesC (staticWorld inpMod.t inpMod.env ctxM ctxM.known) T.base.g T.base.K
        (T.toLogicalWorld inpMod hE₀))
    (hModRoot : inp.root = inpMod.root)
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
    (hPubNotFail : inpPub.transaction_failed = false)
    (hPubJobsEmpty : inpPub.jobs.val = [])
    (hPubWA : ∀ ctxP, EffectiveCtx inpPub ctxP →
      WorldAgreesC (staticWorld inpPub.t inpPub.env ctxP ctxP.known) T.base.g T.base.K
        (T.toLogicalWorld inpPub hE₀))
    (hPubRoot : inpMod.root = inpPub.root)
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
      (∃ ctxP, EffectiveCtx inp' ctxP ∧
        WorldAgreesC (staticWorld inp'.t inp'.env ctxP ctxP.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE₀)) ∧
      EnvJournaled inp'.env snaps ∧
      EnvAgrees inp'.env inpPub.env ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.views.current = none ∧ inp'.views.partial_definitions.val = [] ∧
      inp'.context_reset = true ∧
      inp'.transaction = cp.publication.parent ∧ inp'.transaction_failed = false) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (M4InputCoupled inp' T ∧
       (∃ ctxM, EffectiveCtx inp' ctxM ∧
         WorldAgreesC (staticWorld inp'.t inp'.env ctxM ctxM.known) T.base.g T.base.K
           (T.toLogicalWorld inp' hE₀)) ∧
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
    obtain ⟨hC1, hWA1, hj1, _, _, _, _, _, _, _, _, htx1, htf1, _, hN1, hM1, hL1⟩ :=
      m4_input_rollback_coupled hArc hMapErr hok hlw hinst hwfN hwfK
        hModCC hModCoupled hModNotFail hModJobsEmpty hModWA hModRoot hliveInp hgenLeInp hModGen
        hpNMod hpMMod hpLMod hcpMod hj hagMod hnMod
        (fun _ hc => by rw [hNoModMod] at hc; cases hc) hrb1
    obtain ⟨hroot1, hctx1, _, hgen1, _, _, _⟩ := input_rollback_extra_fields hrb1
    cases r with
    | Err e2 =>
      have heq := input_rollback_err_unchanged h
      subst self1
      exact ⟨(fun hc => by cases hc), fun _ _ => .inr ⟨hC1, hWA1, hj1, htx1, htf1⟩⟩
    | Ok _ =>
      obtain ⟨_, _, _, hok1, hlw1, hinst1, hnt1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hC1
      obtain ⟨hC2, hWA2, hj2, hag2, hp2, hpb2, hjb2, hcur2, hcr2, hpd2, _, htx2, htf2, _, _, _, _⟩ :=
        m4_input_rollback_coupled hArc hMapErr hok1 hlw1 hinst1 hnt1.1 hnt1.2.1
          hPubCC hPubCoupled hPubNotFail hPubJobsEmpty hPubWA
          (hroot1.trans (hModRoot.trans hPubRoot))
          (by rw [hctx1]; exact hliveInp) (by rw [hctx1, hgen1]; exact hgenLeInp)
          (Nat.le_trans hPubGen (by rw [hgen1]; exact hModGen))
          (by rw [hN1]; exact hpNPub) (by rw [hM1]; exact hpMPub) (by rw [hL1]; exact hpLPub)
          hcpPub hj1 hagPub hnPub
          (fun _ hc => by rw [hNoModPub] at hc; cases hc) h
      exact ⟨fun _ => ⟨hC2, hWA2, hj2, hag2, hp2, hpb2, hjb2, hcur2.trans hNoModPub,
        hpd2 hNoModPub, hcr2, htx2, htf2⟩,
        fun _ hc => by cases hc⟩

/-! ### 2. Coupled In-View Operations (`context`, `flush`, `checkpoint`, `commit_checkpoint`) -/

private theorem cmpByteList_eq_m4 : ∀ xs ys : List U8, StdModel.cmpByteList xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [StdModel.cmpByteList] at h
  | _ :: _, [], h => by simp [StdModel.cmpByteList] at h
  | a :: xs, b :: ys, h => by
    unfold StdModel.cmpByteList at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hab : a = b := UScalar.eq_of_val_eq (by omega)
        rw [hab, cmpByteList_eq_m4 xs ys h]

private theorem binarySearchAux_ok_eq_m4 {T : Type _} {cmp : T → T → Result Ordering}
    (hEq : ∀ a b, cmp a b = Result.ok .eq → a = b) (xs : List T) (target : T) :
    ∀ fuel lo hi idx, StdModel.binarySearchAux cmp xs target fuel lo hi = Result.ok (.Ok idx) →
      xs[idx]? = some target
  | 0, _, _, _, h => by simp [StdModel.binarySearchAux] at h
  | fuel + 1, lo, hi, idx, h => by
    unfold StdModel.binarySearchAux at h
    split at h
    · cases Result.ok_injective h
    · dsimp only at h
      cases hget : xs[lo + (hi - lo) / 2]? with
      | none => rw [hget] at h; cases Result.ok_injective h
      | some v =>
        rw [hget] at h
        obtain ⟨ord, hord, h⟩ := bind_eq_ok h
        cases ord with
        | eq =>
          cases core.result.Result.Ok.inj (Result.ok_injective h)
          rw [hget, hEq v target hord]
        | lt => exact binarySearchAux_ok_eq_m4 hEq xs target fuel _ hi idx h
        | gt => exact binarySearchAux_ok_eq_m4 hEq xs target fuel lo _ idx h

private theorem synthetic_position_some_m4 {text : Str} {idx : Usize}
    (h : synthetic.position text = Result.ok (some idx)) :
    synthetic.SPELLINGS.val[idx.val]? = some text := by
  unfold synthetic.position at h
  simp only [lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold core.result.Result.ok at h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok idx0 =>
    cases Option.some.inj (Result.ok_injective h)
    unfold core.slice.Slice.binary_search at hr
    obtain ⟨r0, hr0, hr⟩ := bind_eq_ok hr
    cases r0 with
    | Err _ =>
      dsimp only at hr
      split at hr
      · cases Result.ok_injective hr
      · simp at hr
    | Ok k =>
      dsimp only at hr
      split at hr
      · cases core.result.Result.Ok.inj (Result.ok_injective hr)
        have hStrCmp : ∀ a b : Str,
            (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd).cmp a b = Result.ok .eq → a = b := by
          intro a b hab
          unfold Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd.cmp at hab
          exact (Slice.eq_iff a b).mpr (cmpByteList_eq_m4 a.val b.val (Result.ok_injective hab))
        have h0 := binarySearchAux_ok_eq_m4 hStrCmp _ text _ _ _ k hr0
        simpa [Array.to_slice, UScalar.ofNatCore] using h0
      · simp at hr

private theorem synthetic_resolve_eq_context_new_call_m4 {ev : env.Environment}
    {gen : U64} {names : Array (Option U32) 120#usize} {k0 : nbe.Known} {text : Str} :
    synthetic.resolve ev { generation := gen, names := names, known := k0, live := false } text =
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text := by
  unfold synthetic.resolve
    synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1

private theorem knownOK_of_context_new_m4 {ev : env.Environment} {gen : U64}
    {names : Array (Option U32) 120#usize} {c : synthetic.Context}
    (hc : synthetic.Context.new gen names = Result.ok c) :
    c.live = false ∧ c.generation = gen ∧ c.names = names ∧ KnownOK ev c c.known := by
  unfold synthetic.Context.new at hc
  obtain ⟨k0, hk0, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hc
  unfold nbe.Known.resolved at hk0
  obtain ⟨o0, ho0, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o1, ho1, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o2, ho2, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o3, ho3, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o4, ho4, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o5, ho5, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o6, ho6, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o7, ho7, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o8, ho8, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o9, ho9, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o10, ho10, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o11, ho11, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o12, ho12, hk0⟩ := bind_eq_ok hk0
  obtain ⟨o13, ho13, hk0⟩ := bind_eq_ok hk0
  cases Result.ok_injective hk0
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro slot text hmem
  simp only [knownSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [synthetic_resolve_eq_context_new_call_m4]
  · exact ho0
  · exact ho1
  · exact ho2
  · exact ho3
  · exact ho4
  · exact ho5
  · exact ho6
  · exact ho7
  · exact ho8
  · exact ho9
  · exact ho10
  · exact ho11

private theorem views_context_loop_ok_m4 (self : parse.Input) {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK self.t self.env ctx rows) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (names names1 : Array (Option U32) 120#usize),
      (∀ (i : Nat) n, names.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n)) →
      (∀ (k : Nat) text, (sliceRest iter.iter)[k]? = some text →
        synthetic.SPELLINGS.val[iter.count.val + k]? = some text) →
      parse.views.Input.context_loop iter self names = Result.ok names1 →
      ∀ (i : Nat) n, names1.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet self.env text = Result.ok (some n) := by
  partial_induct parse.views.Input.context_loop
  intro loop ih iter names names1 hInv hIter h
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
  obtain ⟨⟨o0, it1⟩, hnext0, hnext⟩ := bind_eq_ok hnext
  cases o0 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact hInv
  | some text =>
    obtain ⟨c1, hc1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hrest : sliceRest iter.iter = text :: sliceRest it1 := by
      obtain ⟨h1, h2⟩ := slice_next_rest hnext0
      cases hsr : sliceRest iter.iter with
      | nil => rw [hsr] at h1; cases h1
      | cons hd tl =>
        rw [hsr] at h1 h2; cases Option.some.inj h1; exact congrArg (text :: ·) h2.symm
    have hc1Val : c1.val = iter.count.val + 1 := by
      have ha := UScalar.add_equiv iter.count 1#usize
      have h1 : (1#usize).val = 1 := rfl
      rw [hc1] at ha; simp only [Result.match.ok] at ha; omega
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    have hInvA : ∀ (i : Nat) n, a.val[i]? = some (some n) →
        ∃ t, synthetic.SPELLINGS.val[i]? = some t ∧ nameGet self.env t = Result.ok (some n) := by
      intro i n hi
      have haVal : a.val = names.val.set iter.count.val o1 := by
        unfold Array.update at ha
        split at ha
        · simp at ha
        · cases Result.ok_injective ha; simp
      rw [haVal] at hi
      by_cases heq : i = iter.count.val
      · subst heq
        have hlt : iter.count.val < names.val.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by rw [List.length_set]; omega)] at hi; cases hi
        rw [List.getElem?_set_self hlt] at hi
        have ho1Eq : o1 = some n := Option.some.inj hi
        rw [ho1Eq] at ho1
        have hsp := ((input_spelling_iff hE text n).mp ho1).1
        have ht0 : synthetic.SPELLINGS.val[iter.count.val]? = some text := by
          have := hIter 0 text (by rw [hrest]; rfl)
          simpa using this
        exact ⟨text, ht0, hsp⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hi
        exact hInv i n hi
    have hIter1 : ∀ k t, (sliceRest it1)[k]? = some t →
        synthetic.SPELLINGS.val[c1.val + k]? = some t := by
      intro k t hk
      have := hIter (k + 1) t (by rw [hrest]; exact hk)
      simpa [hc1Val, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    exact ih _ a names1 hInvA hIter1 h

/-- **Headline Theorem (`parse.views.Input.context` Soundness — Audit Item 2):**
works UNCONDITIONALLY on ANY `M4InputCoupled inp T` (inside OR outside an active module view,
poisoned OR unpoisoned, `context_reset = true` OR `false`), refreshes `inp'.context_reset = false`
with `inp'.context = ctxArc`, preserves `M4InputCoupled inp' T`, `EnvOK`, `KnownOK`, all `views`,
`env`, `t`, `transaction`, `transaction_failed`, and `EnvJournaled`! -/
theorem m4_views_context_coupled {inp inp' : parse.Input} {ctxArc : alloc.sync.Arc synthetic.Context}
    {T : M4Target}
    (hC : M4InputCoupled inp T)
    (h : parse.views.Input.context inp = Result.ok (ctxArc, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.root = inp.root ∧
    inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧
    inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
    inp'.jobs = inp.jobs ∧ inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧
    inp'.fingerprints = inp.fingerprints ∧
    inp'.context = ctxArc ∧
    inp'.context_reset = false ∧
    inp.generations.val ≤ inp'.generations.val ∧
    M4InputCoupled inp' T ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  obtain ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  unfold parse.views.Input.context at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    have hcrF : inp.context_reset = false ∧ p = (inp.context, inp) := by
      split at hs
      · cases Result.ok_injective hs
      · split at hs
        · cases Result.ok_injective hs
        · simp only [lift, alloc.sync.Arc.clone, bind_ok] at hs
          exact ⟨by cases hcr : inp.context_reset <;> simp_all, (Sum.inr.inj (Result.ok_injective hs)).symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hcrF, hpEq⟩ := hcrF
    rcases p with ⟨c0, i0⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpEq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcrF, Nat.le_refl _,
      ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
       hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩, fun _ hj => hj⟩
  | inl _ =>
    simp only [lift, bind_ok] at h
    obtain ⟨hit0, hiter0, h⟩ := bind_eq_ok h
    obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
    obtain ⟨names1, hloop, h⟩ := bind_eq_ok h
    have hNames1 : ∀ (i : Nat) n, names1.val[i]? = some (some n) →
        ∃ text, synthetic.SPELLINGS.val[i]? = some text ∧ nameGet inp.env text = Result.ok (some n) := by
      refine views_context_loop_ok_m4 inp hE iter (Array.repeat 120#usize none) names1 ?_ ?_ hloop
      · intro i n hi
        rw [Array.repeat_val, List.getElem?_replicate] at hi
        split at hi <;> cases hi
      · intro k t hkt
        unfold core.slice.Slice.iter at hiter0
        cases Result.ok_injective hiter0
        unfold core.iter.traits.iterator.Iterator.enumerate.trait_default at hiter
        cases Result.ok_injective hiter
        simpa [sliceRest, Array.to_slice] using hkt
    have mkNew : ∀ (i1 : U64) (c : synthetic.Context),
        inp.generations + 1#u64 = Result.ok i1 →
        synthetic.Context.new i1 names1 = Result.ok c →
        let inp1 : parse.Input := { inp with
          context := c,
          context_source := (inp.env.synthetic_installs, inp.views.current, inp.views.generation),
          context_reset := false,
          generations := i1 }
        inp.generations.val ≤ i1.val ∧ M4InputCoupled inp1 T := by
      intro i1 c hi1 hc
      have hlt : inp.generations.val < i1.val := by
        have ha := UScalar.add_equiv inp.generations 1#u64
        have h1 : (1#u64).val = 1 := rfl
        rw [hi1] at ha; simp only [Result.match.ok] at ha; omega
      obtain ⟨hcl, hcgen, hcn, hck⟩ := knownOK_of_context_new_m4 (ev := inp.env) hc
      have hResGet : ∀ text n, synthetic.resolve inp.env c text = Result.ok (some n) →
          nameGet inp.env text = Result.ok (some n) := by
        intro text n hres
        unfold synthetic.resolve at hres
        obtain ⟨o, ho, hres⟩ := bind_eq_ok hres
        rw [hcl] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        cases o with
        | none => unfold core.option.Option.and_then at hres; cases Result.ok_injective hres
        | some idx =>
          unfold core.option.Option.and_then
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
            synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once at hres
          dsimp only at hres
          rw [hcn] at hres
          have hget : names1.val[idx.val]? = some (some n) := by
            unfold Array.index_usize at hres
            split at hres
            · simp at hres
            · rename_i v hv; cases Result.ok_injective hres; exact hv
          obtain ⟨text', ht', hng⟩ := hNames1 idx.val n hget
          have hpos := synthetic_position_some_m4 ho
          rw [hpos] at ht'; cases Option.some.inj ht'; exact hng
      have hEc : EnvOK inp.t inp.env c rows :=
        { hE with reservedNamed := fun text n _ hres => hnt.2.2.2.2.2.1 text n (hResGet text n hres) }
      refine ⟨Nat.le_of_lt hlt, ⟨rows, c, hrt, hok, hlw, hinst, hnt,
        EffectiveCtx.of_eq _ hcl (by rw [hcgen]), hcl, by rw [hcgen], hEc, hck,
        hPmc, hVrc, hFp.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
        hNoPb, ?_, hChkInv, ?_, hJobsUniq, hCov⟩⟩
      · intro s hsm
        rcases hStores s hsm with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
        · exact .inl hNone
        · exact .inr ⟨ctx', G, a1, a2, Nat.le_trans a3 (Nat.le_of_lt hlt),
            (fun hgenEq => by
              dsimp only at hgenEq; rw [hcgen] at hgenEq
              have hv := congrArg UScalar.val hgenEq; omega),
            a5, a6, a7, a8, a9⟩
      · intro job hj
        obtain ⟨a1, a2, a3, a4, a5, _, a7, a8⟩ := hJobsInv job hj
        exact ⟨a1, a2, a3, a4, Nat.le_trans a5 (Nat.le_of_lt hlt),
          (fun hgenEq => by
            dsimp only at hgenEq; rw [hcgen] at hgenEq
            have hv := congrArg UScalar.val hgenEq; omega), a7, a8⟩
    cases hcr : inp.context_reset with
    | true =>
      simp only [hcr, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hle, hC'⟩ := mkNew i1 c hi1 hc
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hle, hC', fun _ hj => hj⟩
    | false =>
      simp only [hcr, Bool.false_eq_true, ↓reduceIte, alloc.sync.Arc.deref] at h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte, alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
          ⟨rows, ctx, hrt, hok, hlw, hinst, hnt, ⟨hEff.1, hEff.2.1, fun _ => hEff.2.2 hcr⟩,
           hlive, hgenLe, hE, hknOK, hPmc, hVrc,
           hFp.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
           hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩,
          fun _ hj => hj⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
        simp only [alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hle, hC'⟩ := mkNew i1 c1 hi1 hc1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hle, hC', fun _ hj => hj⟩

/-- **Coupled In-View `parse.Input.flush` on an Idle Input:**
works BOTH inside and outside an active module view (`inp.views` is untouched!), preserving
`M4InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem m4_flush_idle_coupled (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {T : M4Target}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.views = inp.views ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = false ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
    inp'.root = inp.root ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
    M4InputCoupled inp' T ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  obtain ⟨ht, he, hjb', hp', hpb', hv, htx, htf'⟩ := flush_idle hMapErr hMapErrOk hj hp hpb h
  have hExtra : inp'.root = inp.root ∧ inp'.context = inp.context ∧
      inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
      inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧ inp'.fingerprints = inp.fingerprints := by
    have hfl := h
    unfold parse.Input.flush at hfl
    obtain ⟨rdy, -, hfl⟩ := bind_eq_ok hfl
    cases rdy with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hfl)).1
    | Ok _ =>
      obtain ⟨_, -, hfl⟩ := bind_eq_ok hfl
      obtain ⟨⟨r1, self1⟩, hsub, hfl⟩ := bind_eq_ok hfl
      have hFinExtra : ∀ {a b : parse.Input} {r0},
          a.pending.val = [] → a.pending_batch = none → parse.Input.finish a = Result.ok (r0, b) →
          b.root = a.root ∧ b.context = a.context ∧ b.context_reset = a.context_reset ∧
          b.generations = a.generations ∧ b.stores = a.stores ∧ b.checks = a.checks ∧
          b.fingerprints = a.fingerprints := by
        intro a b r0 hap hapb hfa
        unfold parse.Input.finish at hfa
        simp only [core.mem.replace, Aeneas.Std.uncurry_apply_pair] at hfa
        obtain ⟨⟨_, s0⟩, hsb, hfa⟩ := bind_eq_ok hfa
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfa)
        unfold parse.Input.settle_batch at hsb
        simp only [core.option.Option.take, hapb, Aeneas.Std.uncurry_apply_pair,
          core.option.Option.as_ref, core.option.Option.map_or, bind_ok] at hsb
        obtain ⟨_, -, hsb⟩ := bind_eq_ok hsb
        obtain ⟨⟨v, _⟩, htk, hsb⟩ := bind_eq_ok hsb
        unfold core.mem.take at htk
        simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htk
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htk)
        obtain ⟨it, hit, hsb⟩ := bind_eq_ok hsb
        unfold alloc.vec.IntoIteratorVec.into_iter at hit
        cases Result.ok_injective hit
        obtain ⟨⟨_, _, _, _, _, _⟩, hlp, hsb⟩ := bind_eq_ok hsb
        cases settle_batch_loop_empty none _ _ _ _ _ _ _ _ hlp hap
        obtain ⟨⟨s2, b2, _⟩, hm, hsb⟩ := bind_eq_ok hsb
        iterate 3 obtain ⟨_, -, hm⟩ := bind_eq_ok hm
        have hmInj := Result.ok_injective hm
        simp only [Prod.mk.injEq] at hmInj
        obtain ⟨rfl, rfl, rfl⟩ := hmInj
        obtain ⟨⟨_, _⟩, -, hsb⟩ := bind_eq_ok hsb
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsb)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hSubExtra : self1.root = inp.root ∧ self1.context = inp.context ∧
          self1.context_reset = inp.context_reset ∧ self1.generations = inp.generations ∧
          self1.stores = inp.stores ∧ self1.checks = inp.checks ∧
          self1.fingerprints = inp.fingerprints ∧
          self1.pending.val = [] ∧ self1.pending_batch = none := by
        unfold parse.Input.submit at hsub
        obtain ⟨⟨r0, s1⟩, hf1, hsub⟩ := bind_eq_ok hsub
        obtain ⟨_, _, hp1, hpb1, _, hj1, _⟩ := finish_idle hMapErr hp hpb hf1
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hFinExtra hp hpb hf1
        cases r0 with
        | Err _ =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub)
          exact ⟨a1, a2, a3, a4, a5, a6, a7, hp1, hpb1⟩
        | Ok _ =>
          obtain ⟨b0, hb0, hsub⟩ := bind_eq_ok hsub
          have hb0T : b0 = true := by
            unfold alloc.vec.Vec.is_empty at hb0
            rw [hj1, hj] at hb0; exact (Result.ok_injective hb0).symm
          rw [hb0T] at hsub; simp only [↓reduceIte] at hsub
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hsub)
          exact ⟨a1, a2, a3, a4, a5, a6, a7, hp1, hpb1⟩
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, hp1, hpb1⟩ := hSubExtra
      obtain ⟨⟨r2, c⟩, hand, hfl⟩ := bind_eq_ok hfl
      have hCExtra : c.root = self1.root ∧ c.context = self1.context ∧
          c.context_reset = self1.context_reset ∧ c.generations = self1.generations ∧
          c.stores = self1.stores ∧ c.checks = self1.checks ∧ c.fingerprints = self1.fingerprints := by
        unfold core.result.Result.and_thenTupleErrorDiagnosticTupleflushclosure at hand
        obtain ⟨⟨_, _, _⟩, hinner, hand⟩ := bind_eq_ok hand
        cases r1 with
        | Err _ =>
          obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
          simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hand
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | Ok _ =>
          obtain ⟨⟨_, c2⟩, hcall, hinner⟩ := bind_eq_ok hinner
          unfold parse.Input.flush.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once at hcall
          obtain ⟨⟨_, s2⟩, hf2, hcall⟩ := bind_eq_ok hcall
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
          obtain ⟨rfl, h2'⟩ := Prod.mk.inj (Result.ok_injective hinner)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2'
          simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hand
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hand)
          exact hFinExtra hp1 hpb1 hf2
      obtain ⟨_, -, hfl⟩ := bind_eq_ok hfl
      unfold parse.transaction.Input.transaction_result at hfl
      obtain ⟨b0, -, hfl⟩ := bind_eq_ok hfl
      cases b0 with
      | true =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfl)
        exact ⟨hCExtra.1.trans e1, hCExtra.2.1.trans e2, hCExtra.2.2.1.trans e3,
          hCExtra.2.2.2.1.trans e4, hCExtra.2.2.2.2.1.trans e5, hCExtra.2.2.2.2.2.1.trans e6,
          hCExtra.2.2.2.2.2.2.trans e7⟩
      | false =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfl)
        exact ⟨hCExtra.1.trans e1, hCExtra.2.1.trans e2, hCExtra.2.2.1.trans e3,
          hCExtra.2.2.2.1.trans e4, hCExtra.2.2.2.2.1.trans e5, hCExtra.2.2.2.2.2.1.trans e6,
          hCExtra.2.2.2.2.2.2.trans e7⟩
  obtain ⟨hrt, hctx, hcr, hgen, hst, hchk, hfp⟩ := hExtra
  have htfInp : inp.transaction_failed = false := by
    have hfl := h
    unfold parse.Input.flush at hfl
    obtain ⟨rdy, hrdy, hfl⟩ := bind_eq_ok hfl
    cases rdy with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective hfl)).1
    | Ok _ =>
      unfold parse.transaction.Input.transaction_ready at hrdy
      cases h0 : inp.transaction_failed with
      | false => rfl
      | true =>
        rw [h0] at hrdy; simp only [↓reduceIte] at hrdy
        obtain ⟨_, -, hrdy⟩ := bind_eq_ok hrdy; cases Result.ok_injective hrdy
  have hC' : M4InputCoupled inp' T := by
    refine m4_coupled_reframe hC hrt ht he hctx hgen (fun h0 => by rw [← hcr]; exact h0)
      (htf'.trans htfInp.symm)
      (congrArg parse.views.ModuleViews.current hv)
      (congrArg parse.views.ModuleViews.«local» hv)
      (congrArg parse.views.ModuleViews.minted hv)
      (congrArg parse.views.ModuleViews.copies hv)
      (congrArg parse.views.ModuleViews.partial_definitions hv)
      (fun n hn => by unfold ViewVisible at hn ⊢; rw [hv]; exact hn)
      (fun orig _ cur owner _ how hinc => by rw [hv]; exact ⟨how, hinc⟩)
      (fun hf => by
        rw [hfp]
        exact hf.mono ⟨fun _ _ hx => by rw [ht]; exact hx, fun _ _ hx => by rw [ht]; exact hx,
          fun _ _ hx => by rw [he]; exact hx,
          fun q d hd => by rw [declaration_identity_congr q (congrArg env.Environment.decls he)
            (congrArg parse.views.ModuleViews.declaration_rows hv)
            (congrArg parse.views.ModuleViews.owner hv)
            (congrArg parse.views.ModuleViews.base hv)
            (congrArg parse.views.ModuleViews.identities hv)]; exact hd⟩)
      (hpb'.trans hpb.symm) hst hchk ?_
    exact alloc.vec.Vec.ext _ _ (hjb'.trans hj.symm)
  exact ⟨ht, he, hv, htx, htf', hp', hpb', hjb', hrt, hctx, hcr, hgen, hC',
    fun _ hje => by rw [he]; exact hje,
    fun {hE₀} {ctx} hWA => by
      have hL : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp hE₀ := by
        unfold M4Target.toLogicalWorld M1Target.toLogicalWorld; rw [ht]
      rw [ht, he, hL]; exact hWA⟩

/-- Generalization of `staticWorld_agree` allowing `ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache`
(so both `begin_transaction`, which clears `checking_cache`, and `commit_transaction`, which preserves it,
yield an identical `staticWorld` regardless of whether `ev.checking_cache` is `none`). -/
private theorem staticWorld_agree_gen {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hcN : arenaCell t'.scope.nodes = arenaCell t.scope.nodes)
    (hcL : arenaCell t'.u.levels = arenaCell t.u.levels)
    (hE : EnvAgrees ev' ev)
    (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache)
    (hrows : EnvRows ev rows)
    (hwN : InMemoryArenaWF ev.names) (hwN' : InMemoryArenaWF ev'.names)
    (hwK : InMemoryArenaWF ev.name_keys) (hwK' : InMemoryArenaWF ev'.name_keys) :
    staticWorld t' ev' ctx kn = staticWorld t ev ctx kn := by
  have hidx := arena_index_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcM := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  have hget : ∀ q, nameGet ev' q = nameGet ev q := nameGet_agree hE
  have hauth : ∀ n, (NativeMatch t' ev' ctx n ↔ NativeMatch t ev ctx n) := fun n =>
    ⟨NativeMatch.mono (arenaExtends_of_cells fun k => (congrFun hcN k).symm)
        (arenaExtends_of_cells fun k => (congrFun hcL k).symm)
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => (congrFun hcK k).symm))
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => (congrFun hcM k).symm))
        (fun text m h => (resolve_congr hget ctx text).symm.trans h)
        (fun m d h => (lookupDeclInMap_agree hE m).symm.trans h),
     NativeMatch.mono (arenaExtends_of_cells fun k => congrFun hcN k)
        (arenaExtends_of_cells fun k => congrFun hcL k)
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => congrFun hcK k))
        (IndexExtends.of_extends (arenaExtends_of_cells fun k => congrFun hcM k))
        (fun text m h => (resolve_congr hget ctx text).trans h)
        (fun m d h => (lookupDeclInMap_agree hE m).trans h)⟩
  have hrows' := hrows.agree hE hc
  have hdecl : ∀ n d, env.Environment.get ev' n = Result.ok (.Ok d) ↔
      env.Environment.get ev n = Result.ok (.Ok d) := fun n d => by
    rw [env_get_rows hrows', env_get_rows hrows]
  classical
  unfold staticWorld
  rw [hcN, hcL]
  congr 1
  · funext n
    refine dite_exists_congr (fun d => ⟨fun h => ?_, fun h => ?_⟩) declInfo
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v => cases Result.ok_injective h; exact bind_ok_of ((hdecl n d).mp hr) rfl
      | Err e => obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
    · obtain ⟨r, hr, h⟩ := bind_eq_ok h
      cases r with
      | Ok v => cases Result.ok_injective h; exact bind_ok_of ((hdecl n d).mpr hr) rfl
      | Err e => obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
  · funext n
    exact dite_exists_congr (fun op => exists_congr fun s => by
      simp only [env.Environment.impl.names, lift, bind_ok]
      constructor
      · intro ⟨h1, h2⟩
        obtain ⟨a, ha, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
        rw [hidx] at ha; exact ⟨by rw [ha, bind_ok], h2⟩
      · intro ⟨h1, h2⟩
        obtain ⟨a, ha, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
        rw [← hidx] at ha; exact ⟨by rw [ha, bind_ok], h2⟩) id
  · funext n
    apply propext
    constructor
    · rintro ⟨⟨op, s, h1, h2⟩, ha⟩
      simp only [env.Environment.impl.names, lift, bind_ok] at h1
      obtain ⟨a, ha1, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
      rw [hidx] at ha1
      exact ⟨⟨op, a.deref, by simp only [env.Environment.impl.names, lift, bind_ok, ha1], h2⟩, (hauth n).mp ha⟩
    · rintro ⟨⟨op, s, h1, h2⟩, ha⟩
      simp only [env.Environment.impl.names, lift, bind_ok] at h1
      obtain ⟨a, ha1, h1⟩ := bind_eq_ok h1; cases Result.ok_injective h1
      rw [← hidx] at ha1
      exact ⟨⟨op, a.deref, by simp only [env.Environment.impl.names, lift, bind_ok, ha1], h2⟩, (hauth n).mpr ha⟩

/-- **Coupled In-View `parse.transaction.Input.checkpoint`:**
works BOTH inside and outside an active module view! On an idle input, pushes `[inp.env]` onto
`EnvJournaled`, records `cp.views.current = inp.views.current`, `cp.names.val = arenaLen inp.env.names`,
`term.Terms.checkpoint inp'.t = ok cp.terms`, and preserves `M4InputCoupled` and `WorldAgreesC`! -/
theorem m4_checkpoint_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint} {T : M4Target}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp')) :
    M4InputCoupled inp' T ∧
    inp'.root = inp.root ∧ inp'.context = inp.context ∧
    inp'.context_reset = inp.context_reset ∧ inp'.generations = inp.generations ∧
    inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
    inp'.transaction = some cp.owner ∧ cp.parent = inp.transaction ∧
    inp'.transaction_failed = false ∧
    inp'.views.current = inp.views.current ∧ cp.views.current = inp.views.current ∧
    inp'.env.checking_cache = none ∧
    EnvAgrees inp'.env inp.env ∧
    cp.names.val = arenaLen inp.env.names ∧
    term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
    arenaVals inp'.t.scope.nodes = arenaVals inp.t.scope.nodes ∧
    arenaVals inp'.t.scope.«meta» = arenaVals inp.t.scope.«meta» ∧
    arenaVals inp'.t.u.levels = arenaVals inp.t.u.levels ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env (snaps ++ [inp.env])) ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      inp.env.checking_cache = none →
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  obtain ⟨inp1, hfl, hfr, hbg, htcp, hvb, hpar, htx', hp', hpb', htf', hjb'⟩ :=
    input_checkpoint_frame h
  obtain ⟨ht1, he1, hv1, htx1, htf1, hp1, hpb1, hjb1, hrt1, hctx1, hcr1, hgen1, hC1, _, _⟩ :=
    m4_flush_idle_coupled hMapErr hMapErrOk hj hp hpb hC hfl
  have hExtraCp : inp'.root = inp1.root ∧ inp'.context = inp1.context ∧
      inp'.context_reset = inp1.context_reset ∧ inp'.generations = inp1.generations ∧
      inp'.stores = inp1.stores ∧ inp'.checks = inp1.checks ∧ inp'.fingerprints = inp1.fingerprints := by
    have h0 := h
    unfold parse.transaction.Input.checkpoint at h0
    obtain ⟨⟨r0, s1⟩, hfl0, h0⟩ := bind_eq_ok h0
    have hs1 : r0 = .Ok () ∧ s1 = inp1 := by
      have := Result.ok_injective (hfl0.symm.trans hfl)
      exact Prod.mk.inj this
    obtain ⟨rfl, rfl⟩ := hs1
    iterate 2 obtain ⟨_, -, h0⟩ := bind_eq_ok h0
    obtain ⟨r1, -, h0⟩ := bind_eq_ok h0
    cases r1 with
    | Err _ => obtain ⟨_, -, h0⟩ := bind_eq_ok h0; cases (Prod.mk.inj (Result.ok_injective h0)).1
    | Ok _ =>
      obtain ⟨_, -, h0⟩ := bind_eq_ok h0
      obtain ⟨⟨r2, _⟩, -, h0⟩ := bind_eq_ok h0
      cases r2 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h0)).1
      | Ok _ =>
        iterate 6 obtain ⟨_, -, h0⟩ := bind_eq_ok h0
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h0)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hrt2, hctx2, hcr2, hgen2, hst2, hchk2, hfp2⟩ := hExtraCp
  obtain ⟨rows, ctx, hrtC, hok, hlw, hinst, hnt, hEff, hlive, hgenLe, hE, hknOK, hPmc, hVrc, hFp,
    _, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
  rw [ht1] at hfr hok hlw hinst hE
  rw [he1] at hbg hnt hE hknOK
  obtain ⟨hokF, hlwF, hinstF, hcnF, hcmF, hclF, hlLF⟩ :=
    terms_freeze_ok hok hlw hinst (fun x o0 back hg => hArc x o0 back hg) hfr
  have hvNF := arenaVals_eq_of_cells hok.terms.nodesWF hokF.terms.nodesWF hcnF
  have hvMF := arenaVals_eq_of_cells hok.terms.metasWF hokF.terms.metasWF hcmF
  have hvLF := arenaVals_eq_of_cells hlw.mem hlwF.mem hclF
  have hBeginBase : EnvAgrees inp'.env inp.env ∧ cp.names.val = arenaLen inp.env.names ∧
      InMemoryArenaWF inp'.env.names ∧ InMemoryArenaWF inp'.env.name_keys ∧
      inp'.env.checking_cache = none := by
    unfold env.Environment.begin_transaction at hbg
    obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg; cases Result.ok_injective hbg
    obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := bind_eq_ok hbg; cases Result.ok_injective hbg
    obtain ⟨⟨b2, a⟩, hfrN, hbg⟩ := bind_eq_ok hbg
    obtain ⟨_, hb2, hbg⟩ := bind_eq_ok hbg
    rw [Layered.Terms.massert_ok hb2] at hfrN
    obtain ⟨⟨b3, a1⟩, hfrK, hbg⟩ := bind_eq_ok hbg
    obtain ⟨_, hb3, hbg⟩ := bind_eq_ok hbg
    rw [Layered.Terms.massert_ok hb3] at hfrK
    obtain ⟨⟨m, back⟩, hex, hbg⟩ := bind_eq_ok hbg
    obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
    obtain ⟨md, hmd, hbg⟩ := bind_eq_ok hbg
    obtain ⟨⟨m2, back1⟩, hex1, hbg⟩ := bind_eq_ok hbg
    obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
    obtain ⟨mn, hmn, hbg⟩ := bind_eq_ok hbg
    obtain ⟨mi, hmi, hbg⟩ := bind_eq_ok hbg
    obtain ⟨i, hi, hbg⟩ := bind_eq_ok hbg
    obtain ⟨hcpn, hev'⟩ := Prod.mk.inj (Result.ok_injective hbg)
    cases hcpn
    obtain ⟨hwfA, hvA⟩ := arena_freeze_vals hArc hnt.1 hfrN
    obtain ⟨hwfA1, hvA1⟩ := arena_freeze_vals hArc hnt.2.1 hfrK
    have hMapBeginSnap : ∀ {K V : Type} [DecidableEq K] {H E S} {m0 m0' : storage.Map K V},
        storage.Map.begin H E S m0 = Result.ok m0' →
        mapSnap m0' = mapSnap m0 ∧ m0'.flat = m0.flat := by
      intro K V _ H E S m0 m0' hb0
      unfold storage.Map.begin at hb0
      cases hu : m0.undo with
      | none => rw [hu] at hb0; cases Result.ok_injective hb0; exact ⟨rfl, rfl⟩
      | some _ =>
        rw [hu] at hb0
        obtain ⟨_, -, hb0⟩ := bind_eq_ok hb0
        cases Result.ok_injective hb0
        exact ⟨rfl, rfl⟩
    obtain ⟨hsd, hfd⟩ := hMapBeginSnap hmd
    obtain ⟨hsn, hfn⟩ := hMapBeginSnap hmn
    obtain ⟨hsi, hfi⟩ := hMapBeginSnap hmi
    have hlen : cp.names.val = arenaLen inp.env.names := by
      rw [arena_len_spec hi, ← arenaVals_length hwfA, hvA, arenaVals_length hnt.1]
    have hD : inp'.env.decls = md := by rw [← hev', hback]
    have hM : inp'.env.name_map = mn := by rw [← hev', hback1]
    have hI : inp'.env.name_intern = mi := by rw [← hev']
    have hN : inp'.env.names = a := by rw [← hev']
    have hK : inp'.env.name_keys = a1 := by rw [← hev']
    have hCC' : inp'.env.checking_cache = none := by rw [← hev']
    exact ⟨⟨by rw [hD]; exact hsd, by rw [hD]; exact hfd,
      by rw [hM]; exact hsn, by rw [hM]; exact hfn,
      by rw [hI]; exact hsi, by rw [hI]; exact hfi,
      by rw [hN]; exact hvA, by rw [hK]; exact hvA1⟩,
      hlen, by rw [hN]; exact hwfA, by rw [hK]; exact hwfA1, hCC'⟩
  obtain ⟨hag', hcpn, hwN', hwK', hcc'⟩ := hBeginBase
  obtain ⟨hmkCur, hvCur, hvLoc, hvMint, hvPd, _, _, hvCl, hvBase, hvId, hvOw, hvCop, hvDr⟩ :=
    views_begin_spec hvb
  have hE' : EnvOK inp'.t inp'.env ctx rows :=
    hE.agree (funext hcnF) hlLF.2.1 hag' (.inl hcc') hwN'
  have hnt' : NameTablesOK inp'.env := NameTablesOK.agree hnt hag' hwN' hwK'
  have hknOK' : KnownOK inp'.env ctx ctx.known := fun o s hm =>
    (resolve_congr (fun k => nameGet_agree hag' k) ctx s).trans (hknOK o s hm)
  have hVisEq : ∀ n, ViewVisible inp1 n → ViewVisible inp' n := by
    intro n hn
    unfold ViewVisible parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hn ⊢
    unfold mapGetU32 at hvOw
    rw [hvCur, hvCl, hvOw]; exact hn
  have hFpa : FingerprintsAgree inp1 inp' := by
    refine ⟨fun k v hv => by
        rw [ht1] at hv
        rw [arena_try_get_eq_append _ hok.terms.nodesWF, ← arenaCell_eq_append hok.terms.nodesWF] at hv
        rw [arena_try_get_eq_append _ hokF.terms.nodesWF, ← arenaCell_eq_append hokF.terms.nodesWF, hcnF]
        exact hv,
      fun k v hv => by
        rw [ht1] at hv
        rw [arena_index_agree hlw.mem hlwF.mem hvLF]; exact hv,
      fun k v hv => by
        rw [he1] at hv
        unfold env.Environment.name_key at hv ⊢
        simp only [lift, bind_ok] at hv ⊢
        rw [arena_index_agree hnt.2.1 hwK' hag'.2.2.2.2.2.2.2]; exact hv,
      fun q d hd => by
        unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key at hd ⊢
        simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
        have hdm := lookupDeclInMap_agree hag' q
        unfold Leap.EndStatement.lookupDeclInMap at hdm
        unfold mapGetU32Pair at hvDr; unfold mapGetU32 at hvOw
        rw [he1] at hd
        rw [hdm, hvDr q, hvOw q, hvBase, hvId]
        exact hd⟩
  have hC' : M4InputCoupled inp' T := by
    refine ⟨rows, ctx, hrt2.trans hrtC, hokF, hlwF, hinstF, hnt',
      ⟨hEff.1, by rw [hgen2]; exact hEff.2.1, fun h0 => (hEff.2.2 (by rw [← hcr2]; exact h0)).trans hctx2.symm⟩,
      by rw [hctx2]; exact hlive, by rw [hctx2, hgen2]; exact hgenLe, hE', hknOK', ?_, ?_,
      by rw [hfp2]; exact hFp.mono hFpa, hpb'.trans hpb1, ?_, by rw [hchk2]; exact hChkInv,
      (fun job hj0 => by rw [hjb', hjb1] at hj0; cases hj0),
      (fun j1 hj1 => by rw [hjb', hjb1] at hj1; cases hj1), ?_⟩
    · refine ⟨fun h0 => by rw [hvPd]; exact hPmc.1 (hvCur ▸ h0),
        by rw [hvPd]; exact hPmc.2.1, fun orig hmem => ?_⟩
      rw [hvPd] at hmem
      obtain ⟨hp0, hrok, ⟨cur, owner, hcur0, how0, hne, hinc⟩, hmask⟩ := hPmc.2.2 orig hmem
      rw [ht1, he1] at hrok
      have hrok' : DeclRowOK inp'.t inp'.env orig :=
        DeclRowOK.mono hrok (fun k v hv => by rw [hcnF k]; exact hv) (by have := hlLF.2.1; omega)
          (fun k v hv => by
            have hcn := arenaCell_agree hnt.1 hwN' hag'.2.2.2.2.2.2.1
            rw [congrFun hcn k]; exact hv) hnt.1 hwN'
      exact ⟨hp0, hrok', ⟨cur, owner, hvCur.trans hcur0, by rw [hvOw]; exact how0, hne,
        by unfold parse.views.ModuleViews.includes at hinc ⊢; rw [hvCl]; exact hinc⟩, hmask⟩
    · refine ⟨fun h0 => by
          have ⟨h1, h2, h3⟩ := hVrc.1 (hvCur ▸ h0)
          exact ⟨by rw [hvLoc]; exact h1, by rw [hvMint]; exact h2, fun c => by rw [hvMint]; exact h3 c⟩,
        fun hne => ⟨fun d c hl => ?_, fun c d hm => ?_⟩⟩
      · have hne0 : inp1.views.current ≠ none := fun h0 => hne (hvCur.trans h0)
        rw [hvLoc] at hl
        rcases (hVrc.2 hne0).1 d c hl with ⟨hcd, hvis, copies, hcp, hcm⟩ | ⟨hm, hr⟩
        · exact .inl ⟨hcd, hVisEq c hvis, copies, by rw [hvCop]; exact hcp, hcm⟩
        · exact .inr ⟨by rw [hvMint]; exact hm, hr⟩
      · have hne0 : inp1.views.current ≠ none := fun h0 => hne (hvCur.trans h0)
        rw [hvMint] at hm
        obtain ⟨hr, hl⟩ := (hVrc.2 hne0).2 c d hm
        exact ⟨hr, by rw [hvLoc]; exact hl⟩
    · intro s hs
      rw [hst2] at hs
      rcases hStores s hs with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      · exact .inl hNone
      · have a7' : EnvOK inp'.t inp'.env ctx' rows := by
          rw [ht1, he1] at a7; exact a7.agree (funext hcnF) hlLF.2.1 hag' (.inl hcc') hwN'
        have hWSt : staticWorld inp'.t inp'.env ctx' ctx'.known = staticWorld inp1.t inp1.env ctx' ctx'.known := by
          rw [ht1, he1]
          exact staticWorld_agree_gen (funext hcnF) (funext hclF) hag' (.inl hcc') hE.table hnt.1 hwN' hnt.2.1 hwK'
        refine .inr ⟨ctx', G, a1, a2, by rw [hgen2]; exact a3, by rw [hctx2]; exact a4,
          (fun job hj0 => by rw [hjb', hjb1] at hj0; cases hj0),
          (fun o s0 hm0 => (resolve_congr (fun k => nameGet_agree hag' k) ctx' s0).trans (by rw [he1] at a6; exact a6 o s0 hm0)),
          a7',
          StoreInv.env_congr_rows (hWSt ▸ a8) a7 a7', a9⟩
    · rw [htf', htf1] at *
      simp only [↓reduceIte] at hCov ⊢
      intro n d hr hu hp0
      rcases hCov n d hr hu hp0 with hres | ⟨job, hjm, _⟩
      · exact .inl hres
      · rw [hjb1] at hjm; cases hjm
  exact ⟨hC', hrt2.trans hrt1, hctx2.trans hctx1, hcr2.trans hcr1, hgen2.trans hgen1,
    by rw [hp']; exact hp1, hpb'.trans hpb1, by rw [hjb']; exact hjb1,
    htx', hpar.trans htx1, htf'.trans htf1, hvCur.trans (congrArg parse.views.ModuleViews.current hv1),
    hmkCur.trans (congrArg parse.views.ModuleViews.current hv1), hcc', hag', hcpn, htcp,
    hvNF, hvMF, hvLF,
    fun snaps hje => (env_begin_journaled hArc hje hnt.1 hnt.2.1 hbg).1,
    fun {hE₀} {ctx0} _ hWA => by
      have hW : staticWorld inp'.t inp'.env ctx0 ctx0.known = staticWorld inp.t inp.env ctx0 ctx0.known :=
        staticWorld_agree_gen (funext hcnF) (funext hclF) hag' (.inl hcc') hE.table hnt.1 hwN' hnt.2.1 hwK'
      have hL : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp hE₀ := by
        unfold M4Target.toLogicalWorld M1Target.toLogicalWorld
        rw [funext hcnF, funext hclF]
      rw [hW, hL]; exact hWA⟩

/-- **Coupled In-View `parse.transaction.Input.commit_checkpoint`:**
handles BOTH nested in-view commits (`closes = false`, keeping `inp'.views.current = inp.views.current`)
AND closing-view commits (`closes = true`, restoring masked partial definitions and clearing
`inp'.views.current = none`, `local`/`minted` empty), PLUS root-view refusal (`inp.root = true ∧
cp.views.current = none ∧ inp.views.current.isSome = true → Err ∧ inp' = inp`)! -/
theorem m4_commit_checkpoint_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (r, inp')) :
    (parse.Input.in_root_view inp = Result.ok true → cp.views.current = none →
      inp.views.current.isSome = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (r = .Ok () →
      M4InputCoupled inp' T ∧
      inp'.t = inp.t ∧ inp'.root = inp.root ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      (cp.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
      (cp.views.current.isSome = true → inp'.views.current = inp.views.current) ∧
      (∀ snaps e0, EnvJournaled inp.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps) ∧
      (∀ {hE₀ : EnvWF T.base.E},
        inp.transaction_failed = false →
        inp.context_reset = false →
        WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp hE₀) →
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE₀))) := by
  constructor
  · intro hrv hcpN hcurS
    unfold parse.transaction.Input.commit_checkpoint at h
    obtain ⟨r0, -, h⟩ := bind_eq_ok h
    cases r0 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨⟨e, rfl⟩, rfl⟩
    | Ok _ =>
      obtain ⟨cm, hcm, h⟩ := bind_eq_ok h
      have hcmT : cm = true := by
        simp only [hcpN, core.option.Option.is_none, Option.isNone, ↓reduceIte,
          parse.views.Input.in_module] at hcm
        exact (Result.ok_injective hcm).symm.trans hcurS
      rw [hcmT] at h
      obtain ⟨sRoot, hsRoot, h⟩ := bind_eq_ok h
      simp only [↓reduceIte] at hsRoot
      obtain ⟨b1, hb1, hsRoot⟩ := bind_eq_ok hsRoot
      have hb1T : b1 = true := Result.ok_injective (hb1.symm.trans hrv)
      rw [hb1T] at hsRoot; simp only [↓reduceIte] at hsRoot
      obtain ⟨e, -, hsRoot⟩ := bind_eq_ok hsRoot
      cases Result.ok_injective hsRoot
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨⟨e, rfl⟩, rfl⟩
  · intro hOk
    subst hOk
    obtain ⟨inp1, inp2, closes, hfl, hcl, hclT, hclF, hcmE, hcmV, ht', hp', hpb', hjb', htx', htf'⟩ :=
      input_commit_frame h
    obtain ⟨ht1, he1, hv1, _, _, hp1, hpb1, hjb1, hrt1, hctx1, hcr1, hgen1, hC1, _, hWA1⟩ :=
      m4_flush_idle_coupled hMapErr hMapErrOk hj hp hpb hC hfl
    have hStep2 : M4InputCoupled inp2 T ∧
        inp2.t = inp.t ∧ inp2.root = inp.root ∧ inp2.context = inp.context ∧
        inp2.generations = inp.generations ∧
        inp2.pending.val = [] ∧ inp2.pending_batch = none ∧ inp2.jobs.val = [] ∧
        inp2.views.current = inp.views.current ∧
        (closes = true → inp2.views.partial_definitions.val = []) ∧
        (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp2.env snaps) ∧
        (∀ {hE₀ : EnvWF T.base.E},
          inp.transaction_failed = false → inp.context_reset = false →
          WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp2.t inp2.env inp2.context inp2.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp2 hE₀)) := by
      cases hcl0 : closes with
      | false =>
        have heq := hclF hcl0
        subst heq
        exact ⟨hC1, ht1, hrt1, hctx1, hgen1, hp1, hpb1, hjb1,
          congrArg parse.views.ModuleViews.current hv1, (fun hc => by cases hc),
          fun _ hje => by rw [he1]; exact hje,
          fun _ _ hWA => by rw [hctx1]; exact hWA1 hWA⟩
      | true =>
        have hrest := hclT hcl0
        obtain ⟨hpd2, ht2, hctx2, hrt2, hcur2, _, _, _, hjb2, _, _, _, hC2, hJ2, hWA2⟩ :=
          input_restore_partial_definitions_coupled hArc hjb1 hC1 hrest
        have hExtraRest : inp2.generations = inp1.generations ∧ inp2.pending = inp1.pending ∧
            inp2.pending_batch = inp1.pending_batch := by
          unfold parse.views.Input.restore_partial_definitions at hrest
          obtain ⟨b0, -, hrest⟩ := bind_eq_ok hrest
          cases b0 with
          | false => cases Result.ok_injective hrest; exact ⟨rfl, rfl, rfl⟩
          | true =>
            obtain ⟨⟨_, _⟩, -, hrest⟩ := bind_eq_ok hrest
            unfold parse.transaction.Input.clear_checking_stores at hrest
            iterate 2 obtain ⟨_, -, hrest⟩ := bind_eq_ok hrest
            cases Result.ok_injective hrest; exact ⟨rfl, rfl, rfl⟩
        exact ⟨hC2, ht2.trans ht1, hrt2.trans hrt1, hctx2.trans hctx1, hExtraRest.1.trans hgen1,
          by rw [hExtraRest.2.1]; exact hp1, hExtraRest.2.2.trans hpb1, by rw [hjb2]; exact hjb1,
          hcur2.trans (congrArg parse.views.ModuleViews.current hv1), fun _ => hpd2,
          fun snaps hje => hJ2 snaps (by rw [he1]; exact hje),
          fun htf0 hcr0 hWA => hWA2 (by
            have hfl0 := hfl
            unfold parse.Input.flush at hfl0
            obtain ⟨rdy, -, hfl0⟩ := bind_eq_ok hfl0
            cases rdy with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective hfl0)).1
            | Ok _ =>
              exact (flush_idle hMapErr hMapErrOk hj hp hpb hfl).2.2.2.2.2.2.2)
            (hcr1.trans hcr0) (by rw [hctx1]; exact hWA1 hWA)⟩
    obtain ⟨hC2, ht2, hrt2, hctx2, hgen2, hp2, hpb2, hjb2, hcur2, hpd2, hJ2, hWA2⟩ := hStep2
    -- Extract remaining fields unchanged between `inp2` and `inp'`:
    have hExtraCm : inp'.root = inp2.root ∧ inp'.context = inp2.context ∧
        inp'.context_reset = inp2.context_reset ∧ inp'.generations = inp2.generations ∧
        inp'.stores = inp2.stores ∧ inp'.checks = inp2.checks ∧ inp'.fingerprints = inp2.fingerprints := by
      have h0 := h
      unfold parse.transaction.Input.commit_checkpoint at h0
      obtain ⟨r0, -, h0⟩ := bind_eq_ok h0
      cases r0 with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective h0)).1
      | Ok _ =>
        obtain ⟨cm0, hcm0, h0⟩ := bind_eq_ok h0
        obtain ⟨sR, hsR, h0⟩ := bind_eq_ok h0
        cases sR with
        | inr p =>
          have hpErr : ∃ e, p.1 = .Err e := by
            split at hsR
            · obtain ⟨_, -, hsR⟩ := bind_eq_ok hsR
              split at hsR
              · obtain ⟨e, -, hsR⟩ := bind_eq_ok hsR
                cases Sum.inr.inj (Result.ok_injective hsR); exact ⟨e, rfl⟩
              · cases Result.ok_injective hsR
            · cases Result.ok_injective hsR
          obtain ⟨_, he⟩ := hpErr
          have hp1 := (Prod.mk.inj (Result.ok_injective h0)).1
          rw [he] at hp1; cases hp1
        | inl _ =>
          obtain ⟨⟨r1, s1⟩, hfl', h0⟩ := bind_eq_ok h0
          cases r1 with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective h0)).1
          | Ok _ =>
            have hs1Eq : s1 = inp1 := (Prod.mk.inj (Result.ok_injective (hfl'.symm.trans hfl))).2
            subst hs1Eq
            obtain ⟨s2, hs2, h0⟩ := bind_eq_ok h0
            have hcmEq : cm0 = closes := by
              by_cases hc : core.option.Option.is_none cp.views.current = true
              · simp only [hc, ↓reduceIte, parse.views.Input.in_module, core.option.Option.is_some] at hcm0
                have hv := Result.ok_injective hcm0
                cases hc2 : closes
                · have hF : inp.views.current.isSome = false := by
                    cases h3 : inp.views.current.isSome with
                    | false => rfl
                    | true => exact absurd (hcl.mpr ⟨hc, h3⟩) (by rw [hc2]; decide)
                  rw [hF] at hv; exact hv.symm
                · exact hv.symm.trans (hcl.mp hc2).2
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcm0
                have hv := Result.ok_injective hcm0
                cases hc2 : closes
                · exact hv.symm
                · exact absurd (hcl.mp hc2).1 hc
            have hs2Eq : s2 = inp2 := by
              rw [hcmEq] at hs2
              cases hcl0 : closes with
              | false => rw [hcl0] at hs2; simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                         exact (Result.ok_injective hs2).symm.trans (hclF hcl0).symm
              | true => rw [hcl0] at hs2; simp only [↓reduceIte] at hs2
                        exact Result.ok_injective (hs2.symm.trans (hclT hcl0))
            subst hs2Eq
            iterate 5 obtain ⟨_, -, h0⟩ := bind_eq_ok h0
            obtain ⟨s3, hs3, h0⟩ := bind_eq_ok h0
            have h3 : s3.root = s2.root ∧ s3.context = s2.context ∧
                s3.context_reset = s2.context_reset ∧ s3.generations = s2.generations ∧
                s3.stores = s2.stores ∧ s3.checks = s2.checks ∧ s3.fingerprints = s2.fingerprints := by
              split at hs3
              · unfold parse.Input.clear_dependencies at hs3
                iterate 2 obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
                cases Result.ok_injective hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              · cases Result.ok_injective hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            dsimp only at h0
            split at h0
            · obtain ⟨_, -, h0⟩ := bind_eq_ok h0
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h0)
              exact h3
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h0)
              exact h3
    obtain ⟨hrt3, hctx3, hcr3, hgen3, hst3, hchk3, hfp3⟩ := hExtraCm
    -- Extract `EnvAgrees inp'.env inp2.env` from `env.Environment.commit_transaction`:
    have hCommitEnv : EnvAgrees inp'.env inp2.env ∧ inp'.env.names = inp2.env.names ∧
        inp'.env.name_keys = inp2.env.name_keys ∧ inp'.env.checking_cache = inp2.env.checking_cache := by
      unfold env.Environment.commit_transaction at hcmE
      obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨⟨m, back⟩, hex, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨rfl, hback⟩ := arc_exclusive_mut_ok hArc hex
      obtain ⟨md, hmd, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨_, -, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨⟨m2, back1⟩, hex1, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨rfl, hback1⟩ := arc_exclusive_mut_ok hArc hex1
      obtain ⟨mn, hmn, hcmE⟩ := bind_eq_ok hcmE
      obtain ⟨mi, hmi, hcmE⟩ := bind_eq_ok hcmE
      have hev := Result.ok_injective hcmE
      have hMapCmSnap : ∀ {K V : Type} [DecidableEq K] {H E S} {m0 m0' : storage.Map K V},
          storage.Map.commit H E S m0 = Result.ok m0' →
          mapSnap m0' = mapSnap m0 ∧ m0'.flat = m0.flat := by
        intro K V _ H E S m0 m0' h0
        unfold storage.Map.commit at h0
        obtain ⟨_, -, h0⟩ := bind_eq_ok h0
        obtain ⟨_, -, h0⟩ := bind_eq_ok h0
        obtain ⟨⟨o1, v1⟩, -, h0⟩ := bind_eq_ok h0
        change (if core.option.Option.is_none o1 = true then _ else _) = _ at h0
        cases ho : core.option.Option.is_none o1 <;> rw [ho] at h0
        · simp only [Bool.false_eq_true, ↓reduceIte] at h0; cases Result.ok_injective h0; exact ⟨rfl, rfl⟩
        · simp only [↓reduceIte] at h0; cases Result.ok_injective h0; exact ⟨rfl, rfl⟩
      obtain ⟨hsd, hfd⟩ := hMapCmSnap hmd
      obtain ⟨hsn, hfn⟩ := hMapCmSnap hmn
      obtain ⟨hsi, hfi⟩ := hMapCmSnap hmi
      have hD : inp'.env.decls = md := by rw [← hev, hback]
      have hM : inp'.env.name_map = mn := by rw [← hev, hback1]
      have hI : inp'.env.name_intern = mi := by rw [← hev]
      have hN : inp'.env.names = inp2.env.names := by rw [← hev]
      have hK : inp'.env.name_keys = inp2.env.name_keys := by rw [← hev]
      have hCC' : inp'.env.checking_cache = inp2.env.checking_cache := by rw [← hev]
      exact ⟨⟨by rw [hD]; exact hsd, by rw [hD]; exact hfd,
        by rw [hM]; exact hsn, by rw [hM]; exact hfn,
        by rw [hI]; exact hsi, by rw [hI]; exact hfi,
        by rw [hN], by rw [hK]⟩, hN, hK, hCC'⟩
    obtain ⟨hag', hN', hK', hCC'⟩ := hCommitEnv
    obtain ⟨hvPd, hvCl, hvBase, hvId, hvOw, hvCop, hvDr, hvNone, hvSome⟩ := views_commit_spec hcmV
    obtain ⟨rows2, ctx2, hrtC2, hok2, hlw2, hinst2, hnt2, hEff2, hlive2, hgenLe2, hE2, hknOK2,
      hPmc2, hVrc2, hFp2, _, hStores2, hChkInv2, hJobsInv2, hJobsUniq2, hCov2⟩ := hC2
    have hE' : EnvOK inp'.t inp'.env ctx2 rows2 := by
      rw [ht']
      exact hE2.agree rfl rfl hag' (.inr hCC') (by rw [hN']; exact hnt2.1)
    have hnt' : NameTablesOK inp'.env := NameTablesOK.agree hnt2 hag' (by rw [hN']; exact hnt2.1) (by rw [hK']; exact hnt2.2.1)
    have hknOK' : KnownOK inp'.env ctx2 ctx2.known := fun o s hm =>
      (resolve_congr (fun k => nameGet_agree hag' k) ctx2 s).trans (hknOK2 o s hm)
    have hFpa : FingerprintsAgree inp2 inp' := by
      refine ⟨fun _ _ hx => by rw [ht']; exact hx, fun _ _ hx => by rw [ht']; exact hx,
        fun _ _ hx => by unfold env.Environment.name_key at hx ⊢; rw [hK']; exact hx,
        fun q d hd => by
          unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key at hd ⊢
          simp only [alloc.sync.Arc.deref, bind_ok] at hd ⊢
          have hdm := lookupDeclInMap_agree hag' q
          unfold Leap.EndStatement.lookupDeclInMap at hdm
          unfold mapGetU32Pair at hvDr; unfold mapGetU32 at hvOw
          rw [hdm, hvDr q, hvOw q, hvBase, hvId]; exact hd⟩
    have hPmcVrc' : PartialMaskCoherent inp' rows2 ∧ ViewRoutingCoherent inp' rows2 := by
      cases hcpv : cp.views.current with
      | none =>
        obtain ⟨hcur', hNoneCase, hSomeCase⟩ := hvNone hcpv
        have hpdEmpty : inp'.views.partial_definitions.val = [] := by
          rw [hvPd]
          cases h2c : inp2.views.current with
          | none => exact hPmc2.1 h2c
          | some _ =>
            have hclTrue : closes = true := hcl.mpr ⟨by rw [hcpv]; rfl, by rw [← hcur2, h2c]; rfl⟩
            exact hpd2 hclTrue
        refine ⟨⟨fun _ => hpdEmpty, by rw [hpdEmpty]; exact .nil,
          fun orig hm => by rw [hpdEmpty] at hm; cases hm⟩,
          ⟨fun _ => ?_, fun hne => (hne hcur').elim⟩⟩
        cases h2c : inp2.views.current with
        | none =>
          obtain ⟨hlocE, hmintE⟩ := hNoneCase h2c
          obtain ⟨h1, h2, h3⟩ := hVrc2.1 h2c
          exact ⟨by rw [hlocE]; exact h1, by rw [hmintE]; exact h2, fun c => by rw [hmintE]; exact h3 c⟩
        | some _ =>
          exact hSomeCase (by rw [h2c]; rfl)
      | some cur =>
        obtain ⟨hcur', hloc', hmint'⟩ := hvSome (by rw [hcpv]; rfl)
        have hVisEq : ∀ n, ViewVisible inp2 n → ViewVisible inp' n := fun n hn => by
          unfold ViewVisible parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hn ⊢
          unfold mapGetU32 at hvOw
          rw [hcur', hvCl, hvOw]; exact hn
        refine ⟨⟨fun h0 => by rw [hvPd]; exact hPmc2.1 (hcur' ▸ h0),
          by rw [hvPd]; exact hPmc2.2.1, fun orig hmem => by
            rw [hvPd] at hmem
            obtain ⟨hp0, hrok, ⟨c0, ow, hc0, how0, hne, hinc⟩, hmask⟩ := hPmc2.2.2 orig hmem
            exact ⟨hp0, by
              unfold DeclRowOK at hrok ⊢; rw [ht', hN']; exact hrok,
              ⟨c0, ow, hcur'.trans hc0, by rw [hvOw]; exact how0, hne,
               by unfold parse.views.ModuleViews.includes at hinc ⊢; rw [hvCl]; exact hinc⟩, hmask⟩⟩,
          ⟨fun h0 => by
            obtain ⟨h1, h2, h3⟩ := hVrc2.1 (hcur' ▸ h0)
            exact ⟨by rw [hloc']; exact h1, by rw [hmint']; exact h2, fun c => by rw [hmint']; exact h3 c⟩,
          fun hne => ⟨fun d c hl => ?_, fun c d hm => ?_⟩⟩⟩
        · have hne0 : inp2.views.current ≠ none := fun h0 => hne (hcur'.trans h0)
          rw [hloc'] at hl
          rcases (hVrc2.2 hne0).1 d c hl with ⟨hcd, hvis, copies, hcp0, hcm0⟩ | ⟨hm, hr⟩
          · exact .inl ⟨hcd, hVisEq c hvis, copies, by rw [hvCop]; exact hcp0, hcm0⟩
          · exact .inr ⟨by rw [hmint']; exact hm, hr⟩
        · have hne0 : inp2.views.current ≠ none := fun h0 => hne (hcur'.trans h0)
          rw [hmint'] at hm
          obtain ⟨hr, hl⟩ := (hVrc2.2 hne0).2 c d hm
          exact ⟨hr, by rw [hloc']; exact hl⟩
    have hC' : M4InputCoupled inp' T := by
      refine ⟨rows2, ctx2, hrt3.trans hrtC2, by rw [ht']; exact hok2, by rw [ht']; exact hlw2,
        by rw [ht']; exact hinst2, hnt',
        ⟨hEff2.1, by rw [hgen3]; exact hEff2.2.1, fun h0 => (hEff2.2.2 (by rw [← hcr3]; exact h0)).trans hctx3.symm⟩,
        by rw [hctx3]; exact hlive2, by rw [hctx3, hgen3]; exact hgenLe2, hE', hknOK',
        hPmcVrc'.1, hPmcVrc'.2, by rw [hfp3]; exact hFp2.mono hFpa, hpb'.trans hpb2, ?_,
        by rw [hchk3]; exact hChkInv2,
        (fun job hj0 => by rw [hjb', hjb2] at hj0; cases hj0),
        (fun j1 hj1 => by rw [hjb', hjb2] at hj1; cases hj1), ?_⟩
      · intro s hs
        rw [hst3] at hs
        rcases hStores2 s hs with hNone | ⟨ctx', G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
        · exact .inl hNone
        · have a7' : EnvOK inp'.t inp'.env ctx' rows2 := by
            rw [ht']; exact a7.agree rfl rfl hag' (.inr hCC') (by rw [hN']; exact hnt2.1)
          have hWSt : staticWorld inp'.t inp'.env ctx' ctx'.known = staticWorld inp2.t inp2.env ctx' ctx'.known := by
            rw [ht']
            exact staticWorld_agree_gen rfl rfl hag' (.inr hCC') hE2.table hnt2.1
              (by rw [hN']; exact hnt2.1) hnt2.2.1 (by rw [hK']; exact hnt2.2.1)
          refine .inr ⟨ctx', G, a1, a2, by rw [hgen3]; exact a3, by rw [hctx3]; exact a4,
            (fun job hj0 => by rw [hjb', hjb2] at hj0; cases hj0),
            (fun o s0 hm0 => (resolve_congr (fun k => nameGet_agree hag' k) ctx' s0).trans (a6 o s0 hm0)),
            a7',
            StoreInv.env_congr_rows (hWSt ▸ a8) a7 a7', a9⟩
      · simp only [htf', ↓reduceIte]
        have htf2 : inp2.transaction_failed = false := by
          cases hcl0 : closes with
          | false => rw [hclF hcl0]; exact (flush_idle hMapErr hMapErrOk hj hp hpb hfl).2.2.2.2.2.2.2
          | true =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, htfR, _, _, _, _⟩ :=
              input_restore_partial_definitions_coupled hArc hjb1 hC1 (hclT hcl0)
            exact htfR.trans (flush_idle hMapErr hMapErrOk hj hp hpb hfl).2.2.2.2.2.2.2
        simp only [htf2, ↓reduceIte] at hCov2
        intro n d hr hu hp0
        rcases hCov2 n d hr hu hp0 with hres | ⟨job, hjm, _⟩
        · exact .inl hres
        · rw [hjb2] at hjm; cases hjm
    refine ⟨hC', ht'.trans ht2, hrt3.trans hrt2, hctx3.trans hctx2, hgen3.trans hgen2,
      by rw [hp']; exact hp2, hpb'.trans hpb2, by rw [hjb']; exact hjb2, htx', htf',
      fun hcpN => ⟨(hvNone hcpN).1, by
        rw [hvPd]
        cases h2c : inp2.views.current with
        | none => exact hPmc2.1 h2c
        | some _ => exact hpd2 (hcl.mpr ⟨by rw [hcpN]; rfl, by rw [← hcur2, h2c]; rfl⟩)⟩,
      fun hcpS => (hvSome hcpS).1.trans hcur2,
      fun snaps e0 hje => (env_commit_journaled hArc (hJ2 (snaps ++ [e0]) hje) hcmE).1,
      fun {hE₀} htf0 hcr0 hWA => ?_⟩
    have hWA2' := hWA2 htf0 hcr0 hWA
    have hW : staticWorld inp'.t inp'.env inp'.context inp'.context.known =
        staticWorld inp2.t inp2.env inp2.context inp2.context.known := by
      rw [ht', hctx3]
      exact staticWorld_agree_gen rfl rfl hag' (.inr hCC') hE2.table hnt2.1
        (by rw [hN']; exact hnt2.1) hnt2.2.1 (by rw [hK']; exact hnt2.2.1)
    have hL : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp2 hE₀ := by
      unfold M4Target.toLogicalWorld M1Target.toLogicalWorld; rw [ht']
    rw [hW, hL]; exact hWA2'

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

/-- **Coupled `parse.artifact.Input.commit_artifact_checkpoint` Soundness (Audit Item 2):**
lifts `commit_artifact_checkpoint_frame` to full `M4InputCoupled`, `WorldAgreesC`, and `EnvJournaled`
preservation on `.Ok ()`, and exact `commit_checkpoint` + `rollback` delegation on `.Err e`. -/
theorem commit_artifact_checkpoint_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.commit_artifact_checkpoint inp cp = Result.ok (r, inp')) :
    (r = .Ok () →
      M4InputCoupled inp' T ∧
      inp'.t = inp.t ∧ inp'.root = inp.root ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧
      inp'.pending.val = [] ∧ inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      (cp.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
      (cp.views.current.isSome = true → inp'.views.current = inp.views.current) ∧
      (∀ snaps e0, EnvJournaled inp.env (snaps ++ [e0]) → EnvJournaled inp'.env snaps) ∧
      (∀ {hE₀ : EnvWF T.base.E},
        inp.transaction_failed = false → inp.context_reset = false →
        WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp hE₀) →
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE₀))) ∧
    (∀ e, r = .Err e →
      ∃ self1 e1 r1,
        parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Err e1, self1) ∧
        parse.transaction.Input.rollback self1 cp = Result.ok (r1, inp')) := by
  unfold parse.artifact.Input.commit_artifact_checkpoint at h
  obtain ⟨⟨rc, self1⟩, hcc, h⟩ := bind_eq_ok h
  cases rc with
  | Ok _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => (m4_commit_checkpoint_coupled hArc hMapErr hMapErrOk hj hp hpb hC hcc).2 rfl,
      fun _ hc => by cases hc⟩
  | Err e1 =>
    obtain ⟨⟨r1, self2⟩, hrb, h⟩ := bind_eq_ok h
    cases r1 with
    | Ok _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Ok (), hcc, hrb⟩⟩
    | Err e2 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨(fun hc => by cases hc), fun _ _ => ⟨self1, e1, .Err e2, hcc, hrb⟩⟩

/-! ### 3. Artifact Entry & Registration (`open_module_artifact`, `begin_module_artifact`,
`commit_hashed_artifact`, `import_hashed_artifact`) -/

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
                            obtain ⟨hmv2Eq, _, _⟩ := select_all_views_frame hselAll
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

/-- **Coupled `parse.artifact.Input.open_module_artifact` Soundness (Audit Item 2):**
on `.Ok cp` from an idle `M4InputCoupled inp T` state, composes `m4_checkpoint_coupled` (twice:
`publication` then `module`) and `enter_module_view_coupled` to prove:
- `M4InputCoupled inp' T` with active view `inp'.views.current.isSome = true`,
- exact `SelectWinner` routing on every routed entry of `inp'.views.local`,
- two journal frames pushed (`EnvJournaled inp'.env ((snaps ++ [inp.env]) ++ [self1.env])`), and
- `WorldAgreesC` preserved (when unpoisoned, non-reset, `checking_cache = none`). -/
theorem open_module_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {imports : parse.artifact.ResolvedImports} {T : M4Target}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.open_module_artifact inp module imports = Result.ok (r, inp')) :
    (inp.transaction_failed = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (inp.views.current.isSome = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      ∃ self1 self2,
        M4InputCoupled inp' T ∧
        inp'.root = inp.root ∧ inp'.context = inp.context ∧
        inp'.generations = inp.generations ∧
        inp'.pending_batch = none ∧ inp'.jobs.val = [] ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.transaction_failed = false ∧
        inp'.views.current.isSome = true ∧
        cp.toolchain = module.toolchain ∧
        cp.publication.views.current = none ∧ cp.module.views.current = none ∧
        cp.publication.parent = inp.transaction ∧ cp.module.parent = some cp.publication.owner ∧
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        parse.views.Input.enter_module_view self2 module.index module.name
          (alloc.vec.Vec.deref imports.direct) module.partial_axioms = Result.ok (.Ok (), inp') ∧
        (∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
          c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
        (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env ((snaps ++ [inp.env]) ++ [self1.env])) ∧
        (∀ {hE₀ : EnvWF T.base.E},
          inp.env.checking_cache = none → inp.context_reset = false →
          WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp' hE₀))) ∧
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
  obtain ⟨hFail, hCur, hOk, hErr⟩ := open_module_artifact_frame h
  refine ⟨hFail, hCur, fun cp hcp => ?_, hErr⟩
  obtain ⟨self1, self2, htfF, hcurN, htc, hcp1, hcp2, hemv, hpv, hmv, hpp, hmp, htx', hcur'⟩ := hOk cp hcp
  obtain ⟨hC1, hrt1, hctx1, hcr1, hgen1, hp1, hpb1, hjb1, _, _, _, _, _, hcc1, _, _, _, _, _, _, hJ1, hWA1⟩ :=
    m4_checkpoint_coupled hArc hMapErr hMapErrOk hj hp hpb hC hcp1
  obtain ⟨hC2, hrt2, hctx2, hcr2, hgen2, _, hpb2, hjb2, _, _, htf2, _, _, _, _, _, _, _, _, _, hJ2, hWA2⟩ :=
    m4_checkpoint_coupled hArc hMapErr hMapErrOk hjb1 hp1 hpb1 hC1 hcp2
  obtain ⟨_, hctx3, hgen3, hrt3, _, htf3, hpb3, hjb3, _, _, _, _, hemvOk, hC3, hJ3, hWA3⟩ :=
    enter_module_view_coupled hArc hC2 hemv
  obtain ⟨_, _, _, hWin⟩ := hemvOk rfl
  refine ⟨self1, self2, hC3, hrt3.trans (hrt2.trans hrt1), hctx3.trans (hctx2.trans hctx1),
    hgen3.trans (hgen2.trans hgen1), hpb3.trans hpb2, by rw [hjb3]; exact hjb2,
    htx', htf3.trans htf2, hcur', htc, hpv, hmv, hpp, hmp, hcp1, hcp2, hemv, hWin,
    fun snaps hje => hJ3 _ (hJ2 _ (hJ1 snaps hje)),
    fun hcc0 hcr0 hWA0 => ?_⟩
  have h1 := hWA1 (ctx := inp.context) hcc0 hWA0
  have h2 := hWA2 (ctx := self1.context) hcc1 (by rw [hctx1]; exact h1)
  exact hWA3 htf2 (hcr2.trans (hcr1.trans hcr0)) (by rw [hctx2]; exact h2)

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

/-- **Coupled `parse.artifact.Input.begin_module_artifact` Soundness (Audit Item 2):**
combines root refusal (`inp.root = true → Err ∧ inp' = inp`) with `open_module_artifact_coupled`. -/
theorem begin_module_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {inp inp' : parse.Input} {module : parse.artifact.Module} {T : M4Target}
    {r : core.result.Result parse.artifact.ModuleCheckpoint (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.begin_module_artifact inp module = Result.ok (r, inp')) :
    (inp.root = true → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ cp, r = .Ok cp →
      inp.root = false ∧
      ∃ imports self1 self2,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        M4InputCoupled inp' T ∧
        inp'.transaction = some cp.module.owner ∧
        inp'.transaction_failed = false ∧
        inp'.views.current.isSome = true ∧
        cp.toolchain = module.toolchain ∧
        cp.publication.views.current = none ∧ cp.module.views.current = none ∧
        parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp.publication, self1) ∧
        parse.transaction.Input.checkpoint self1 = Result.ok (.Ok cp.module, self2) ∧
        (∀ d c, mapGetU32 inp'.views.«local» d = Result.ok (some c) →
          c ≠ d ∧ SelectWinner inp'.views inp'.t inp'.env d c) ∧
        (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env ((snaps ++ [inp.env]) ++ [self1.env])) ∧
        (∀ {hE₀ : EnvWF T.base.E},
          inp.env.checking_cache = none → inp.context_reset = false →
          WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp' hE₀))) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      ∃ imports,
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Err e, inp')) := by
  obtain ⟨hRoot, hOk, hErr⟩ := begin_module_artifact_frame h
  refine ⟨hRoot, fun cp hcp => ?_, hErr⟩
  obtain ⟨hrtF, imports, hres, hopen, _, _, _, _, _, _, _, _, _⟩ := hOk cp hcp
  obtain ⟨self1, self2, hC', _, _, _, _, _, htx', htf', hcur', htc, hpv, hmv, _, _, hcp1, hcp2, _, hWin, hJ, hWA⟩ :=
    (open_module_artifact_coupled hArc hMapErr hMapErrOk hj hp hpb hC hopen).2.2.1 cp rfl
  exact ⟨hrtF, imports, self1, self2, hres, hC', htx', htf', hcur', htc, hpv, hmv, hcp1, hcp2, hWin, hJ, hWA⟩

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

/-- Lookup helper for `views.artifacts : storage.Map U32 (Arc Installed)`. -/
noncomputable abbrev mapGetInstalled (m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)) (k : U32) :
    Result (Option (alloc.sync.Arc parse.artifact.Installed)) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) m k

/-- Inserting an installed artifact entry into `inp.views.artifacts` via `storage.Map.insert`
registers `installed` at `modIdx`, leaves every other key unchanged, and preserves `M4InputCoupled`,
`WorldAgreesC`, `FingerprintsValidFor`, and `EnvJournaled`. -/
theorem views_insert_artifact_coupled {inp : parse.Input} {T : M4Target}
    {modIdx : U32} {installed : alloc.sync.Arc parse.artifact.Installed}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      inp.views.artifacts modIdx installed = Result.ok m)
    (hC : M4InputCoupled inp T) :
    let inp' := { inp with views := { inp.views with artifacts := m } }
    mapGetInstalled inp'.views.artifacts modIdx = Result.ok (some installed) ∧
    (∀ k, k ≠ modIdx → mapGetInstalled inp'.views.artifacts k = mapGetInstalled inp.views.artifacts k) ∧
    M4InputCoupled inp' T ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  dsimp only
  have hLookup := fun q => map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
    core.clone.CloneU32 lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hins q
  have hFpa : FingerprintsAgree inp { inp with views := { inp.views with artifacts := m } } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  refine ⟨by simpa [mapGetInstalled] using hLookup modIdx,
    fun k hne => by simpa [mapGetInstalled, hne] using hLookup k,
    m4_coupled_reframe hC rfl rfl rfl rfl rfl (fun h => h) rfl rfl rfl rfl rfl rfl
      (fun _ hv => hv) (fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩) (fun hf => hf.mono hFpa) rfl rfl rfl rfl,
    fun hWA => hWA, fun _ hj => hj⟩

/-- Taking `inp.views.installed_blocks` preserves `M4InputCoupled`, `WorldAgreesC`,
`FingerprintsValidFor`, and `EnvJournaled`. -/
theorem views_take_installed_blocks_coupled {inp : parse.Input} {T : M4Target}
    {v : alloc.vec.Vec (alloc.vec.Vec U32)}
    (hC : M4InputCoupled inp T) :
    let inp' := { inp with views := { inp.views with installed_blocks := v } }
    M4InputCoupled inp' T ∧
    (∀ {hE₀ : EnvWF T.base.E} {ctx : synthetic.Context},
      WorldAgreesC (staticWorld inp.t inp.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      WorldAgreesC (staticWorld inp'.t inp'.env ctx ctx.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  dsimp only
  have hFpa : FingerprintsAgree inp { inp with views := { inp.views with installed_blocks := v } } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl rfl]; exact hd⟩
  exact ⟨m4_coupled_reframe hC rfl rfl rfl rfl rfl (fun h => h) rfl rfl rfl rfl rfl rfl
      (fun _ hv => hv) (fun _ _ _ _ _ h1 h2 => ⟨h1, h2⟩) (fun hf => hf.mono hFpa) rfl rfl rfl rfl,
    fun hWA => hWA, fun _ hj => hj⟩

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

/-- **Headline Theorem (`parse.artifact.Input.commit_hashed_artifact` Framing — Audit Items 2 & 5):**
pins EVERY step on BOTH `.Ok` and `.Err` (with NO unconstrained existentials):
1. If `inp.transaction ≠ some cp.module.owner`, refuses immediately with `inp' = inp`.
2. On `.Ok sec`: `inp.transaction = some cp.module.owner`, **`module.toolchain = cp.toolchain`**,
   `commit_artifact_checkpoint` succeeded on `cp.module`, `parse.artifact.encode` produced
   `(sec, rows, addresses)`, **`storage.Map.insert` registered the EXACT `Installed` record at
   `module.index` in `self1.views.artifacts`** (so `mapGetInstalled m module.index = ok (some installed)`),
   and `commit_artifact_checkpoint` succeeded on `cp.publication`.
3. On `.Err e`: EVERY intermediate state (`self1`, `m`, `blocks`, `v`, `imports`) is pinned to its
   exact preceding operation! -/
theorem commit_hashed_artifact_frame (hArc : ArcGetMutLaw)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (h : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher = Result.ok (r, inp')) :
    (inp.transaction ≠ some cp.module.owner → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ sec, r = .Ok sec →
      ∃ imports blocks v self1 rows addresses nameArc m,
        inp.transaction = some cp.module.owner ∧
        module.toolchain = cp.toolchain ∧
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
          Result.ok (.Ok (sec, rows, addresses)) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        let installed : parse.artifact.Installed := {
          «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
          provenance := prov, direct := imports.direct,
          rows := parse.artifact.InstalledRows.Owned rows addresses }
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self1.views.artifacts module.index installed = Result.ok m ∧
        mapGetInstalled m module.index = Result.ok (some installed) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self1 with views := { self1.views with artifacts := m } } cp.publication = Result.ok (.Ok (), inp') ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        (cp.publication.views.current = none → inp'.views.current = none)) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ r1, parse.artifact.Input.rollback_module_artifact inp cp = Result.ok (r1, inp')) ∨
      (∃ imports blocks v self1 e2 r2,
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Err e2, self1) ∧
        parse.transaction.Input.rollback self1 cp.publication = Result.ok (r2, inp')) ∨
      (∃ imports blocks v self1 e3 r2,
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher = Result.ok (.Err e3) ∧
        parse.transaction.Input.rollback self1 cp.publication = Result.ok (r2, inp')) ∨
      (∃ imports blocks v self1 sec rows addresses nameArc m e4,
        parse.artifact.Input.artifact_commit_imports inp module = Result.ok (.Ok imports) ∧
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec U32))
          inp.views.installed_blocks = Result.ok (blocks, v) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { inp with views := { inp.views with installed_blocks := v } } cp.module = Result.ok (.Ok (), self1) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
          Result.ok (.Ok (sec, rows, addresses)) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self1.views.artifacts module.index
          ({ «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
             provenance := prov, direct := imports.direct,
             rows := parse.artifact.InstalledRows.Owned rows addresses } : parse.artifact.Installed) = Result.ok m ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self1 with views := { self1.views with artifacts := m } } cp.publication = Result.ok (.Err e4, inp'))) := by
  unfold parse.artifact.Input.commit_hashed_artifact at h
  obtain ⟨ro, hro, h⟩ := bind_eq_ok h
  obtain ⟨hNotOwn, hOwnOk⟩ := owns_checkpoint_spec inp cp.module hro
  cases ro with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ => ⟨⟨e, rfl⟩, rfl⟩, (fun _ hc => by cases hc), fun _ _ => .inl rfl⟩
  | Ok _ =>
    have hOwn := hOwnOk rfl
    rw [u8_array_ne, bind_ok] at h
    by_cases htcNe : module.toolchain ≠ cp.toolchain
    · rw [decide_eq_true htcNe] at h; simp only [↓reduceIte] at h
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
    · have htcEq : module.toolchain = cp.toolchain := Classical.not_not.mp htcNe
      rw [decide_eq_false htcNe] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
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
              fun _ _ => .inr (.inr (.inl ⟨imports, blocks, v, self1, e2, .Ok (), hr1, htake, hcmMod, hrb3⟩))⟩
          | Err e3 =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
              fun _ _ => .inr (.inr (.inl ⟨imports, blocks, v, self1, e2, .Err e3, hr1, htake, hcmMod, hrb3⟩))⟩
        | Ok _ =>
          obtain ⟨r3, henc, h⟩ := bind_eq_ok h
          cases r3 with
          | Err e3 =>
            obtain ⟨⟨r4, self2⟩, hrb4, h⟩ := bind_eq_ok h
            cases r4 with
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inr (.inl ⟨imports, blocks, v, self1, e3, .Ok (), hr1, htake, hcmMod, henc, hrb4⟩)))⟩
            | Err e4 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inr (.inl ⟨imports, blocks, v, self1, e3, .Err e4, hr1, htake, hcmMod, henc, hrb4⟩)))⟩
          | Ok encoded =>
            rcases encoded with ⟨sec, rows, addresses⟩
            obtain ⟨nameArc, hnameArc, h⟩ := bind_eq_ok h
            simp only [lift, alloc.sync.Arc.new, bind_ok] at h
            obtain ⟨m, hins, h⟩ := bind_eq_ok h
            obtain ⟨⟨r4, self2⟩, hcmPub, h⟩ := bind_eq_ok h
            cases r4 with
            | Err e4 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨fun hne => (hne hOwn).elim, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inr (.inr ⟨imports, blocks, v, self1, sec, rows, addresses,
                  nameArc, m, e4, hr1, htake, hcmMod, henc, hnameArc, hins, hcmPub⟩)))⟩
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              obtain ⟨_, _, _, _, _, _, _, _, hcmV, _, _, _, _, htx', htf', _⟩ :=
                (commit_artifact_checkpoint_frame hArc hcmPub).1 rfl
              have hLookup := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
                core.clone.CloneU32 lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hins module.index
              refine ⟨fun hne => (hne hOwn).elim, fun s hs => ?_, fun _ hc => by cases hc⟩
              cases core.result.Result.Ok.inj hs
              exact ⟨imports, blocks, v, self1, rows, addresses, nameArc, m, hOwn, htcEq, hr1, htake,
                hcmMod, henc, hnameArc, hins, by simpa [mapGetInstalled] using hLookup, hcmPub, htx', htf',
                fun hcur => ((views_commit_spec hcmV).2.2.2.2.2.2.2.1 hcur).1⟩

/-- **Coupled `parse.artifact.Input.commit_hashed_artifact` Soundness (Audit Item 2):**
composes `commit_hashed_artifact_frame`, `views_take_installed_blocks_coupled`,
`commit_artifact_checkpoint_coupled`, and `views_insert_artifact_coupled` to prove full
`M4InputCoupled`, `WorldAgreesC`, two-frame `EnvJournaled` pop (`(snaps ++ [ePub]) ++ [eMod] → snaps`),
and exact `views.artifacts` registration on `.Ok sec`! -/
theorem commit_hashed_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {T : M4Target}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher = Result.ok (r, inp')) :
    (inp.transaction ≠ some cp.module.owner → (∃ e, r = .Err e) ∧ inp' = inp) ∧
    (∀ sec, r = .Ok sec →
      ∃ imports blocks self1 rows addresses nameArc m,
        M4InputCoupled inp' T ∧
        inp.transaction = some cp.module.owner ∧
        module.toolchain = cp.toolchain ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        (cp.publication.views.current = none → inp'.views.current = none ∧ inp'.views.partial_definitions.val = []) ∧
        parse.artifact.encode inst self1 module prov imports (alloc.vec.Vec.deref blocks) hasher =
          Result.ok (.Ok (sec, rows, addresses)) ∧
        let installed : parse.artifact.Installed := {
          «name» := nameArc, hash := sec.hash, toolchain := module.toolchain,
          provenance := prov, direct := imports.direct,
          rows := parse.artifact.InstalledRows.Owned rows addresses }
        mapGetInstalled m module.index = Result.ok (some installed) ∧
        (∀ snaps ePub eMod, EnvJournaled inp.env ((snaps ++ [ePub]) ++ [eMod]) → EnvJournaled inp'.env snaps) ∧
        (∀ {hE₀ : EnvWF T.base.E},
          inp.transaction_failed = false → inp.context_reset = false →
          self1.context_reset = false →
          WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp hE₀) →
          WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
            (T.toLogicalWorld inp' hE₀))) := by
  obtain ⟨hNotOwn, hOk, _⟩ := commit_hashed_artifact_frame hArc inst h
  refine ⟨hNotOwn, fun sec hsec => ?_⟩
  obtain ⟨imports, blocks, v, self1, rows, addresses, nameArc, m, hOwn, htcEq, _, _,
    hcmMod, henc, _, hins, hLookup, hcmPub, htx', htf', _⟩ := hOk sec hsec
  obtain ⟨hCTake, hWATake, hJTake⟩ := views_take_installed_blocks_coupled (v := v) hC
  obtain ⟨hC1, _, _, _, _, hp1, hpb1, hjb1, _, htf1, _, _, hJ1, hWA1⟩ :=
    (commit_artifact_checkpoint_coupled (inp := { inp with views := { inp.views with installed_blocks := v } })
      hArc hMapErr hMapErrOk hj hp hpb hCTake hcmMod).1 rfl
  obtain ⟨_, _, hCIns, hWAIns, hJIns⟩ := views_insert_artifact_coupled hins hC1
  obtain ⟨hC2, _, _, _, _, _, _, _, _, _, hCur2, _, hJ2, hWA2⟩ :=
    (commit_artifact_checkpoint_coupled (inp := { self1 with views := { self1.views with artifacts := m } })
      hArc hMapErr hMapErrOk hjb1 hp1 hpb1 hCIns hcmPub).1 rfl
  exact ⟨imports, blocks, self1, rows, addresses, nameArc, m, hC2, hOwn, htcEq, htx', htf', hCur2,
    henc, hLookup,
    fun snaps ePub eMod hje => hJ2 snaps ePub (hJIns _ (hJ1 (snaps ++ [ePub]) eMod (hJTake _ hje))),
    fun htf0 hcr0 hcr1 hWA0 => hWA2 htf1 hcr1 (hWAIns (hWA1 htf0 hcr0 (hWATake hWA0)))⟩

/-! ### 4. `parse.artifact.encode` Specification & Theorem II.A Writer-Slice Fidelity -/

private theorem append_references_loop_spec (block : Slice U32) :
    ∀ (refs : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names : alloc.vec.Vec U32) (i : Usize)
      (refs' : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names' : alloc.vec.Vec U32),
      parse.artifact.append_references_loop block refs names i = Result.ok (.Ok (), refs', names') →
      names'.val = names.val ++ block.val.drop i.val := by
  partial_induct parse.artifact.append_references_loop
  intro loop ih refs names i refs' names' h
  dsimp only at h
  by_cases hlt : i.val < block.val.length
  · have hltU : i < Slice.len block := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨nm, hnm, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      obtain ⟨⟨_, refs1⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨names1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      have hRec := ih refs1 names1 i3 refs' names' h
      have hi3Val : i3.val = i.val + 1 := by
        have ha := UScalar.add_equiv i 1#usize
        have h1 : (1#usize).val = 1 := rfl
        rw [hi3] at ha; simp only [Result.match.ok] at ha; omega
      have hnmEq : block.val[i.val]? = some nm := by
        unfold Slice.index_usize at hnm
        split at hnm
        · simp at hnm
        · rename_i v hv; cases Result.ok_injective hnm; exact hv
      have hpushEq := vec_push_val_eq_m4 hpush
      rw [hRec, hpushEq, hi3Val, List.append_assoc, List.singleton_append]
      congr 1
      have hdrop : block.val.drop i.val = nm :: block.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have hget : block.val[i.val] = nm :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hnmEq)
        exact congrArg (· :: _) hget
      exact hdrop.symm
  · have hgeU : ¬ (i < Slice.len block) := hlt
    simp only [hgeU, ↓reduceIte] at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, _, rfl⟩ := hinj
    have hd : block.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hlt)
    rw [hd, List.append_nil]

private theorem append_addresses_loop_len (block : Slice U32) (addr : Array U8 32#usize) :
    ∀ (known : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (addrs : alloc.vec.Vec ((Array U8 32#usize) × U32)) (row : Usize)
      (known' : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (addrs' : alloc.vec.Vec ((Array U8 32#usize) × U32)),
      parse.artifact.append_addresses_loop block addr known addrs row = Result.ok (.Ok (), known', addrs') →
      addrs'.val.length = addrs.val.length + (block.val.length - row.val) := by
  partial_induct parse.artifact.append_addresses_loop
  intro loop ih known addrs row known' addrs' h
  dsimp only at h
  by_cases hlt : row.val < block.val.length
  · have hltU : row < Slice.len block := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, known1⟩, -, h⟩ := bind_eq_ok h
      obtain ⟨addrs1, hpush, h⟩ := bind_eq_ok h
      obtain ⟨row1, hrow1, h⟩ := bind_eq_ok h
      have hRec := ih known1 addrs1 row1 known' addrs' h
      have hrow1Val : row1.val = row.val + 1 := by
        have ha := UScalar.add_equiv row 1#usize
        have h1 : (1#usize).val = 1 := rfl
        rw [hrow1] at ha; simp only [Result.match.ok] at ha; omega
      have hpushEq := vec_push_val_eq_m4 hpush
      rw [hRec, hpushEq, List.length_append, List.length_singleton, hrow1Val]
      omega
  · have hgeU : ¬ (row < Slice.len block) := hlt
    simp only [hgeU, ↓reduceIte] at h
    have hinj := Result.ok_injective h
    simp only [Prod.mk.injEq] at hinj
    obtain ⟨_, _, rfl⟩ := hinj
    omega

private theorem encode_loop0_loop0_spec {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (blocks : Slice (alloc.vec.Vec U32))
    (directory : parse.artifact.wire.Writer) :
    ∀ (input : parse.Input) (i : U32)
      (a : Array U8 32#usize) (prov : parse.artifact.manifest.Provenance)
      (imports : parse.artifact.ResolvedImports) (hasher : H)
      (known : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names : alloc.vec.Vec U32) (i1 : Usize) (enc : parse.artifact.arena.Encoder)
      (dir1 pay : parse.artifact.wire.Writer)
      (addrs : alloc.vec.Vec ((Array U8 32#usize) × U32)) (i2 : parse.Input)
      (sec : parse.artifact.Section) (rows : parse.artifact.arena.Rows)
      (addrsOut : alloc.vec.Vec ((Array U8 32#usize) × U32)),
      parse.artifact.encode_loop0_loop0 inst module blocks directory input i a prov imports hasher
        known names i1 enc dir1 pay addrs i2 = Result.ok (.inr (sec, rows, addrsOut)) →
      rows.declarations = names ∧
      addrsOut.val.length = addrs.val.length + ((blocks.val.drop i1.val).map (·.val)).flatten.length ∧
      inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash := by
  partial_induct parse.artifact.encode_loop0_loop0
  intro loop ih input i a prov imports hasher known names i1 enc dir1 pay addrs i2 sec rows addrsOut h
  dsimp only at h
  by_cases hlt : i1.val < blocks.val.length
  · have hltU : i1 < Slice.len blocks := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨blk, hblk, h⟩ := bind_eq_ok h
    obtain ⟨r, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inl _ => cases Result.ok_injective h
    | inr tup =>
      cases r with
      | Err _ => cases Result.ok_injective hs1
      | Ok addr =>
        obtain ⟨⟨r1, enc1, dir2, pay1⟩, -, hs1⟩ := bind_eq_ok hs1
        cases r1 with
        | Err _ => cases Result.ok_injective hs1
        | Ok _ =>
          obtain ⟨⟨r2, known1, addrs1⟩, happ, hs1⟩ := bind_eq_ok hs1
          cases r2 with
          | Err _ => cases Result.ok_injective hs1
          | Ok _ =>
            obtain ⟨i4, hi4, hs1⟩ := bind_eq_ok hs1
            cases Sum.inr.inj (Result.ok_injective hs1)
            obtain ⟨hDec, hLen, hHash⟩ := ih input i a prov imports hasher
              known1 names i4 enc1 dir2 pay1 addrs1 i2 sec rows addrsOut h
            have hAppLen := append_addresses_loop_len (alloc.vec.Vec.deref blk) addr known addrs 0#usize known1 addrs1 happ
            have hi4Val : i4.val = i1.val + 1 := by
              have ha := UScalar.add_equiv i1 1#usize
              have h1 : (1#usize).val = 1 := rfl
              rw [hi4] at ha; simp only [Result.match.ok] at ha; omega
            have hblkEq : blocks.val[i1.val]? = some blk := by
              unfold Slice.index_usize at hblk
              split at hblk
              · simp at hblk
              · rename_i v hv; cases Result.ok_injective hblk; exact hv
            have hdrop : blocks.val.drop i1.val = blk :: blocks.val.drop (i1.val + 1) := by
              rw [List.drop_eq_getElem_cons hlt]
              have hget : blocks.val[i1.val] = blk :=
                Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hblkEq)
              exact congrArg (· :: _) hget
            refine ⟨hDec, ?_, hHash⟩
            rw [hLen, hAppLen, hi4Val, hdrop, List.map_cons, List.flatten_cons, List.length_append]
            have h0v : (0#usize).val = 0 := rfl
            have hdv : (alloc.vec.Vec.deref blk).val = blk.val := by simp [alloc.vec.Vec.deref]
            rw [hdv, h0v]
            omega
  · have hgeU : ¬ (i1 < Slice.len blocks) := hlt
    simp only [hgeU, ↓reduceIte] at h
    obtain ⟨⟨r0, w0⟩, -, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨⟨r1, w1⟩, -, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => cases Result.ok_injective h
      | Ok _ =>
        obtain ⟨v, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨r2, w2⟩, -, h⟩ := bind_eq_ok h
        cases r2 with
        | Err _ => cases Result.ok_injective h
        | Ok _ =>
          obtain ⟨v1, -, h⟩ := bind_eq_ok h
          obtain ⟨hsh, hhsh, h⟩ := bind_eq_ok h
          have hinj := Sum.inr.inj (Result.ok_injective h)
          simp only [Prod.mk.injEq] at hinj
          obtain ⟨rfl, rfl, rfl⟩ := hinj
          have hd : blocks.val.drop i1.val = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hlt)
          refine ⟨rfl, by rw [hd]; simp, hhsh⟩

private theorem encode_loop0_spec {H : Type} (inst : parse.artifact.SectionHasher H)
    (module : parse.artifact.Module) (blocks : Slice (alloc.vec.Vec U32))
    (input : parse.Input) (i : U32) (a : Array U8 32#usize)
    (prov : parse.artifact.manifest.Provenance) (imports : parse.artifact.ResolvedImports)
    (hasher : H)
    (known : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ∀ (refs : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names : alloc.vec.Vec U32) (i1 : Usize)
      (sec : parse.artifact.Section) (rows : parse.artifact.arena.Rows)
      (addrsOut : alloc.vec.Vec ((Array U8 32#usize) × U32)),
      parse.artifact.encode_loop0 inst module blocks input i a prov imports hasher refs known names i1 =
        Result.ok (.Ok (sec, rows, addrsOut)) →
      rows.declarations.val = names.val ++ ((blocks.val.drop i1.val).map (·.val)).flatten ∧
      addrsOut.val.length = (blocks.val.map (·.val)).flatten.length ∧
      inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash := by
  partial_induct parse.artifact.encode_loop0
  intro loop ih refs names i1 sec rows addrsOut h
  dsimp only at h
  by_cases hlt : i1.val < blocks.val.length
  · have hltU : i1 < Slice.len blocks := hlt
    simp only [hltU, ↓reduceIte] at h
    obtain ⟨blk, hblk, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, refs1, names1⟩, happ, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨hDec, hLen, hHash⟩ := ih refs1 names1 i3 sec rows addrsOut h
      have hApp := append_references_loop_spec (alloc.vec.Vec.deref blk) refs names 0#usize refs1 names1 happ
      have hi3Val : i3.val = i1.val + 1 := by
        have ha := UScalar.add_equiv i1 1#usize
        have h1 : (1#usize).val = 1 := rfl
        rw [hi3] at ha; simp only [Result.match.ok] at ha; omega
      have hblkEq : blocks.val[i1.val]? = some blk := by
        unfold Slice.index_usize at hblk
        split at hblk
        · simp at hblk
        · rename_i v hv; cases Result.ok_injective hblk; exact hv
      have hdrop : blocks.val.drop i1.val = blk :: blocks.val.drop (i1.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have hget : blocks.val[i1.val] = blk :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hblkEq)
        exact congrArg (· :: _) hget
      refine ⟨?_, hLen, hHash⟩
      rw [hDec, hApp, hi3Val, hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
      have h0v : (0#usize).val = 0 := rfl
      have hdv : (alloc.vec.Vec.deref blk).val = blk.val := by simp [alloc.vec.Vec.deref]
      rw [hdv, h0v, List.drop_zero]
  · have hgeU : ¬ (i1 < Slice.len blocks) := hlt
    simp only [hgeU, ↓reduceIte] at h
    obtain ⟨enc, -, h⟩ := bind_eq_ok h
    obtain ⟨dir, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, dir1⟩, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inl _ =>
        -- Wait: `Sum.inl r1` could theoretically be `.Ok` if `encode_loop0_loop0` returned `.inl (.Ok _)`,
        -- which is unreachable because `encode_loop0_loop0` only ever wraps `.Err` in `Sum.inl`!
        -- Prove directly by noting `encode_loop0_loop0` never returns `.inl (.Ok _)`!
        have hNoInlOk : ∀ (input' : parse.Input) (i' : U32) (a' : Array U8 32#usize)
            (prov' : parse.artifact.manifest.Provenance) (imports' : parse.artifact.ResolvedImports)
            (hasher' : H)
            (known' : std.collections.hash.map.HashMap U32 ((Array U8 32#usize) × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
            (names' : alloc.vec.Vec U32) (i1' : Usize) (enc' : parse.artifact.arena.Encoder)
            (dir1' pay' : parse.artifact.wire.Writer)
            (addrs' : alloc.vec.Vec ((Array U8 32#usize) × U32)) (i2' : parse.Input) (res : _),
            parse.artifact.encode_loop0_loop0 inst module blocks dir input' i' a' prov' imports' hasher'
              known' names' i1' enc' dir1' pay' addrs' i2' = Result.ok (.inl (.Ok res)) → False := by
          partial_induct parse.artifact.encode_loop0_loop0
          intro loop2 ih2 input' i' a' prov' imports' hasher' known' names' i1' enc' dir1' pay' addrs' i2' res h2
          dsimp only at h2
          split at h2
          · obtain ⟨_, -, h2⟩ := bind_eq_ok h2
            obtain ⟨r0, -, h2⟩ := bind_eq_ok h2
            obtain ⟨s2, hs2, h2⟩ := bind_eq_ok h2
            cases s2 with
            | inl p =>
              cases r0 with
              | Err _ => cases Sum.inl.inj (Result.ok_injective hs2); cases Sum.inl.inj (Result.ok_injective h2)
              | Ok _ =>
                obtain ⟨⟨r1, _, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err _ => cases Sum.inl.inj (Result.ok_injective hs2); cases Sum.inl.inj (Result.ok_injective h2)
                | Ok _ =>
                  obtain ⟨⟨r2, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                  cases r2 with
                  | Err _ => cases Sum.inl.inj (Result.ok_injective hs2); cases Sum.inl.inj (Result.ok_injective h2)
                  | Ok _ => obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2; cases Result.ok_injective hs2
            | inr t =>
              cases r0 with
              | Err _ => cases Result.ok_injective hs2
              | Ok _ =>
                obtain ⟨⟨r1, _, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err _ => cases Result.ok_injective hs2
                | Ok _ =>
                  obtain ⟨⟨r2, _, _⟩, -, hs2⟩ := bind_eq_ok hs2
                  cases r2 with
                  | Err _ => cases Result.ok_injective hs2
                  | Ok _ =>
                    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
                    cases Sum.inr.inj (Result.ok_injective hs2)
                    exact ih2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ res h2
          · obtain ⟨⟨r0, _⟩, -, h2⟩ := bind_eq_ok h2
            cases r0 with
            | Err _ => cases Sum.inl.inj (Result.ok_injective h2)
            | Ok _ =>
              obtain ⟨⟨r1, _⟩, -, h2⟩ := bind_eq_ok h2
              cases r1 with
              | Err _ => cases Sum.inl.inj (Result.ok_injective h2)
              | Ok _ =>
                obtain ⟨_, -, h2⟩ := bind_eq_ok h2
                obtain ⟨⟨r2, _⟩, -, h2⟩ := bind_eq_ok h2
                cases r2 with
                | Err _ => cases Sum.inl.inj (Result.ok_injective h2)
                | Ok _ =>
                  iterate 2 obtain ⟨_, -, h2⟩ := bind_eq_ok h2
                  cases Result.ok_injective h2
        cases Result.ok_injective h
        exact (hNoInlOk input i a prov imports hasher known names 0#usize enc dir1 dir (alloc.vec.Vec.new _) enc.input (sec, rows, addrsOut) hs).elim
      | inr t =>
        cases core.result.Result.Ok.inj (Result.ok_injective h)
        obtain ⟨hDec, hLen, hHash⟩ := encode_loop0_loop0_spec inst module blocks dir input i a prov
          imports hasher known names 0#usize enc dir1 dir (alloc.vec.Vec.new _) enc.input sec rows addrsOut hs
        have hd : blocks.val.drop i1.val = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hlt)
        refine ⟨by rw [hDec, hd]; simp, ?_, hHash⟩
        simpa [alloc.vec.Vec.new] using hLen

/-- **Headline Theorem (`parse.artifact.encode` Specification — Audit Item 2):**
proves directly on the extracted `parse.artifact.encode` that:
1. `rows.declarations.val = (blocks.val.map (·.val)).flatten` (every installed block declaration
   is recorded in `rows.declarations` in exact block order),
2. `addresses.val.length = rows.declarations.val.length` (one `(block_addr, row_idx)` entry per
   encoded declaration), and
3. `inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash` (the returned section
   hash is the exact `SectionHasher.hash` of `sec.bytes`). -/
theorem encode_rows_and_hash_spec {H : Type} (inst : parse.artifact.SectionHasher H)
    {input : parse.Input} {module : parse.artifact.Module}
    {prov : parse.artifact.manifest.Provenance} {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)} {hasher : H}
    {sec : parse.artifact.Section} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec ((Array U8 32#usize) × U32)}
    (h : parse.artifact.encode inst input module prov imports blocks hasher =
      Result.ok (.Ok (sec, rows, addresses))) :
    rows.declarations.val = (blocks.val.map (·.val)).flatten ∧
    addresses.val.length = rows.declarations.val.length ∧
    inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash := by
  unfold parse.artifact.encode at h
  obtain ⟨refs, -, h⟩ := bind_eq_ok h
  obtain ⟨known, -, h⟩ := bind_eq_ok h
  obtain ⟨hDec, hLen, hHash⟩ := encode_loop0_spec inst module blocks input module.index
    module.toolchain prov imports hasher known refs (alloc.vec.Vec.new U32) 0#usize sec rows addresses h
  have hDec' : rows.declarations.val = (blocks.val.map (·.val)).flatten := by
    simpa [alloc.vec.Vec.new] using hDec
  exact ⟨hDec', hLen.trans (congrArg List.length hDec'.symm), hHash⟩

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

/-- **Headline Theorem (End-to-End `commit_hashed_artifact` → `encode` → Theorem II.A Writer-Slice
Fidelity — Audit Item 2):**
connects a successful `parse.artifact.Input.commit_hashed_artifact` call directly to
`encode_rows_and_hash_spec` and Theorem II.A (`footprint_structural_restriction` +
`footprint_target_entry_and_body`):
1. `sec.hash` equals `inst.hash hasher (Vec.deref sec.bytes)` and is registered in `views.artifacts`
   at `module.index`,
2. `rows.declarations.val = (blocks.val.map (·.val)).flatten` with `addresses.val.length = rows.declarations.val.length`,
3. for every safe declaration `th ∈ rows.declarations.val` resolved in the writer cut `R.B` and kept
   in the pre-erasure dependency-closed slice `Keep`, `R.B'` resolves `th` to the same occurrence,
   and `R.E'` contains its exact transported `RoleCoord`, well-typed signature `T'`, and pre-erasure
   body (with `sorryAx` and all unrelated modules excluded from `R.E'`). -/
theorem commit_hashed_artifact_writer_slice_sound (hArc : ArcGetMutLaw)
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance} {hasher : H}
    {sec : parse.artifact.Section}
    (hCommit : parse.artifact.Input.commit_hashed_artifact inst inp cp module prov hasher =
      Result.ok (.Ok sec, inp'))
    {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep) :
    let R := footprint_structural_restriction tr Keep seed' hClosed
    inst.hash hasher (alloc.vec.Vec.deref sec.bytes) = Result.ok sec.hash ∧
    ∃ (blocks : alloc.vec.Vec (alloc.vec.Vec U32)) (rows : parse.artifact.arena.Rows)
      (addresses : alloc.vec.Vec ((Array U8 32#usize) × U32)),
      rows.declarations.val = (blocks.val.map (·.val)).flatten ∧
      addresses.val.length = rows.declarations.val.length ∧
      EnvSub R.E' R.E R.ι ∧
      EnvMap R.E' R.E R.ι.toHeadRen ∧
      ∀ th ∈ rows.declarations.val, ∀ d occ,
        S₁.W.decl th = some d →
        R.B.resolve th = some occ →
        Keep occ = true →
        ∃ (rc' : RoleCoord (ζ := R.ζ')) (rc : RoleCoord (ζ := R.ζ))
          (hnd : d.params.Nodup) (u : Level d.params.length)
          (T' e_th' : Expr R.ζ' d.params.length 0),
          R.B'.resolve th = some occ ∧
          R.B'.coord occ = some rc' ∧ R.B.coord occ = some rc ∧
          roleCoordMapHead R.ι.toHeadRen rc' = rc ∧
          ExprDenotes R.E' .all R.B' S₁.nodes S₁.srcLevels d.params hnd .nil (fun _ => none) d.ty T' ∧
          (R.E'[.nil] ⊢ T' : .sort u) ∧
          denoteCoord R.E' R.B' rc' (List.ofFn Level.param) = some e_th' ∧
          (R.E'[.nil] ⊢ e_th' : T') := by
  obtain ⟨_, blocks, _, _, rows, addresses, _, _, _, _, _, _, _, henc, _, _, _, _, _, _, _⟩ :=
    (commit_hashed_artifact_frame hArc inst hCommit).2.1 sec rfl
  obtain ⟨hDec, hAddrLen, hHash⟩ := encode_rows_and_hash_spec inst henc
  have hdv : (alloc.vec.Vec.deref blocks).val = blocks.val := by simp [alloc.vec.Vec.deref]
  rw [hdv] at hDec
  refine ⟨hHash, blocks, rows, addresses, hDec, hAddrLen,
    (footprint_structural_restriction tr Keep seed' hClosed).hSub,
    EnvSub.toEnvMap (footprint_structural_restriction tr Keep seed' hClosed).hSub,
    fun th _ d occ hDecl hRes hKeep => ?_⟩
  obtain ⟨rc', rc, hnd, u, T', e_th', hR1, hR2, hR3, hR4, hR5, _, hR7, _, hR9, hR10, _⟩ :=
    footprint_target_entry_and_body tr Keep seed' hClosed th d occ hDecl hRes hKeep
  exact ⟨rc', rc, hnd, u, T', e_th', hR1, hR2, hR3, hR4, hR5, hR7, hR9, hR10⟩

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

/-- Injectivity predicate on an arbitrary head renaming `r : HeadRen ζ₁ ζ₂` (preserved across
`liftSelf`, prefixes, and `DeltaEntries.transport`; Audit Item 2). -/
def _root_.Metalean.HeadRen.Injective {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) : Prop :=
  ∀ {sig : Sig} {η₁ η₂ : Head ζ₁ sig}, r.apply η₁ = r.apply η₂ → η₁ = η₂

theorem _root_.Metalean.HeadRen.Injective.liftSelf {ζ₁ ζ₂ : Sigs} {r : HeadRen ζ₁ ζ₂}
    (hr : r.Injective) (sig : Sig) : (r.liftSelf sig).Injective := by
  intro sig0 η₁ η₂ h
  cases η₁ <;> cases η₂
  · rfl
  · cases h
  · cases h
  · exact congrArg Head.there (hr (Head.there.inj h))

theorem _root_.Metalean.HeadRen.Injective.ofPrefix {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) : p.toHeadRen.Injective := by
  intro sig η₁ η₂ h
  induction p with
  | refl => exact h
  | step p ih => exact ih (Head.there.inj h)

theorem DeltaEntries.transport_inj {ζ₀ ζ₁ ζ' : Sigs} {ρ : HeadRen ζ₀ ζ'}
    (hInj : ρ.Injective) (δ : DeltaEntries ζ₀ ζ₁) :
    (δ.transport ρ).2.2.Injective := by
  induction δ with
  | nil => exact hInj
  | snoc δ _ ih => exact ih.liftSelf _

/-- Every head in the replayed signature `(δ.transport ρ).1` that is in the image of BOTH
`ρ' := (δ.transport ρ).2.2` and `pre_out := (δ.transport ρ).2.1.prefixEnv E_recv` comes from a
dependency head `η_d : Head ζ₀ sig` in the base signature `ζ₀`. -/
theorem DeltaEntries.transport_fresh {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁)
    {sig : Sig} {η_s : Head ζ₁ sig} {η_r : Head ζ' sig}
    (h : (δ.transport ρ).2.2.apply η_s = η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) :
    ∃ η_d : Head ζ₀ sig, η_s = η_d.map δ.prefixSigs ∧ ρ.apply η_d = η_r := by
  induction δ with
  | nil => exact ⟨η_s, rfl, h⟩
  | snoc δ e ih =>
    cases η_s with
    | here => cases h
    | there η_s' =>
      obtain ⟨η_d, h1, h2⟩ := ih (Head.there.inj h)
      exact ⟨η_d, congrArg Head.there h1, h2⟩

/-- Every head in the replayed signature `(δ.transport ρ).1` is either a pre-existing receiver head
(`η_r.map pre_out.sigs`) or a freshly added section head (`ρ'.apply η_s` with `η_s` outside `ζ₀`). -/
theorem DeltaEntries.transport_head_dichotomy {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig}
    (η : Head (δ.transport ρ).1 sig) :
    (∃ η_r : Head ζ' sig, η = η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) ∨
    (∃ η_s : Head ζ₁ sig, η = (δ.transport ρ).2.2.apply η_s ∧
      ∀ η_d : Head ζ₀ sig, η_s ≠ η_d.map δ.prefixSigs) := by
  induction δ with
  | nil => exact .inl ⟨η, rfl⟩
  | snoc δ e ih =>
    cases η with
    | here =>
      exact .inr ⟨.here, rfl, fun _ hc => by cases hc⟩
    | there η' =>
      rcases ih η' with ⟨η_r, rfl⟩ | ⟨η_s, rfl, hFresh⟩
      · exact .inl ⟨η_r, rfl⟩
      · exact .inr ⟨.there η_s, rfl, fun η_d hc => hFresh η_d (Head.there.inj hc)⟩

private theorem head_position_lt_length {ζ : Sigs} {sig : Sig} (η : Head ζ sig) :
    η.position < ζ.length := by
  induction η with
  | here => simp [Head.position, Sigs.length]
  | there η ih => simp [Head.position, Sigs.length]; omega

private theorem head_position_map_eq {ζ₁ ζ₂ : Sigs} {sig : Sig}
    (p : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) : (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step p ih => exact ih

private theorem sigs_length_le_of_prefix {ζ₁ ζ₂ : Sigs} (p : ζ₁ ⟶ ζ₂) :
    ζ₁.length ≤ ζ₂.length := by
  induction p with
  | refl => exact Nat.le_refl _
  | step p ih => simp [Sigs.length]; omega

/-- Any freshly added head in `(δ.transport ρ).1` (not coming from the receiver `ζ'`) has
`position ≥ ζ'.length`, so it is automatically distinct from the private `PUnit` seed head
(whose position is `< ζ'.length`). -/
theorem DeltaEntries.transport_fresh_position {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig}
    {η : Head (δ.transport ρ).1 sig}
    (hNotRecv : ∀ η_r : Head ζ' sig, η ≠ η_r.map ((δ.transport ρ).2.1.prefixEnv E').sigs) :
    ζ'.length ≤ η.position := by
  induction δ with
  | nil => exact (hNotRecv η rfl).elim
  | snoc δ e ih =>
    cases η with
    | here =>
      change ζ'.length ≤ (δ.transport ρ).1.length
      exact sigs_length_le_of_prefix ((δ.transport ρ).2.1.prefixEnv E').sigs
    | there η' =>
      exact ih (fun η_r hc => hNotRecv η_r (congrArg Head.there hc))

/-- **Headline Theorem (Non-Order-Preserving Replay Transport via `EnvMap`, `DefeqR.mapHead`,
`TypeEqR.mapHead`, and `RecAllowed` Preservation — Audit Item 2):**
given ANY well-formed dependency environment `E_dep`, ANY well-formed receiver environment `E_recv`,
an arbitrary (possibly non-order-preserving!) `EnvMap E_dep E_recv ρ` (handling opposite import
orders `A; B` vs `B; A`), and a well-formed section delta `δ : DeltaEntries ζ_dep ζ_src` with
`DeltaWF E_dep δ` (producing `E_src := δ.apply E_dep`), replaying `δ` via `δ.transport ρ` yields:
1. a well-formed receiver delta `δ'` (`DeltaWF E_recv δ'`) producing `E_out := δ'.apply E_recv`
   with `EnvWF E_out` and genuine prefix `pre := δ'.prefixEnv E_recv : E_recv.as ⟶ E_out.as`,
2. an extended `EnvMap E_src E_out ρ'`,
3. **injectivity preservation**: `ρ.Injective → ρ'.Injective`,
4. exact commutation on all dependency heads:
   `∀ {sig} (η : Head ζ_dep sig), ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map pre.sigs`,
5. **`MapsToHeadRen`-general `DefeqR` transport** (`defeqR_mapHead`),
6. **`MapsToHeadRen`-general `TypeEqR` transport** (`typeEqR_mapHead`),
7. **exact `RecAllowed` preservation** (`inductive_recAllowed_mapHead`). -/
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
    (ρ.Injective → ρ'.Injective) ∧
    (∀ {sig : Sig} (η : Head ζ_dep sig),
      ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv E_recv).sigs) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {e₁ e₂ t : Expr ζ_src ℓ n},
        DefeqR E_src K₁ Γ e₁ e₂ t →
        DefeqR E_out K₂ (Γ.mapHead ρ') (e₁.mapHead ρ') (e₂.mapHead ρ') (t.mapHead ρ')) ∧
    (∀ {K₁ : HeadRuleSet ζ_src} {K₂ : HeadRuleSet res.1},
      MapsToHeadRen K₁ ρ' K₂ →
      ∀ {ℓ n} {Γ : Metalean.Ctx ζ_src ℓ 0 n} {A B : Expr ζ_src ℓ n},
        TypeEqR E_src K₁ Γ A B →
        TypeEqR E_out K₂ (Γ.mapHead ρ') (A.mapHead ρ') (B.mapHead ρ')) ∧
    (∀ {ι : IndSig} (η : Head ζ_src (.«inductive» ι)) {ℓ : Nat}
      (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ),
      (E_out.get (ρ'.apply η)).block.RecAllowed ls v ↔
        (E_src.get η).block.RecAllowed ls v) := by
  have hCore :
      let res := δ.transport ρ
      let δ' := res.2.1
      let ρ' := res.2.2
      let E_src := δ.apply E_dep
      let E_out := δ'.apply E_recv
      DeltaWF E_recv δ' ∧
      EnvWF E_out ∧
      EnvMap E_src E_out ρ' ∧
      (∀ {sig : Sig} (η : Head ζ_dep sig),
        ρ'.apply (η.map δ.prefixSigs) = (ρ.apply η).map (δ'.prefixEnv E_recv).sigs) := by
    induction δ with
    | nil =>
      exact ⟨trivial, hRecvWF, hMap, fun _ => rfl⟩
    | snoc δ e ih =>
      obtain ⟨hWF', hOutWF, hMap', hComm'⟩ := ih hδ.1
      have hEntry' : EntryWF ((δ.transport ρ).2.1.apply E_recv) (entryMapHead (δ.transport ρ).2.2 e) :=
        entryWF_mapHead hMap' hδ.2
      have hMapSnoc : EnvMap ((δ.apply E_dep).snoc e)
          (((δ.transport ρ).2.1.apply E_recv).snoc (entryMapHead (δ.transport ρ).2.2 e))
          ((δ.transport ρ).2.2.liftSelf _) :=
        EnvMap.snoc hMap' rfl
      refine ⟨⟨hWF', hEntry'⟩, EnvWF.snoc hOutWF hEntry', hMapSnoc, ?_⟩
      intro sig0 η
      have hc := hComm' η
      change ((δ.transport ρ).2.2.apply (η.map δ.prefixSigs)).there =
        ((ρ.apply η).map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs).there
      rw [hc]
  obtain ⟨hWF', hOutWF, hMap', hComm'⟩ := hCore
  refine ⟨hWF', hOutWF, hMap', fun hInj => δ.transport_inj hInj, hComm',
    fun {_ _} hK {_ _ _ _ _ _} hd => defeqR_mapHead hMap' hK hd,
    fun {_ _} hK {_ _ _ _ _} ht => typeEqR_mapHead hMap' hK ht,
    fun η ls v => ?_⟩
  simp [hMap'.get_block]

/-- **Replay `BindingTable` Construction (`replayBindingTable` — Audit Item 2):**
given an injective `EnvMap E_dep E_recv ρ`, a receiver binding table `B_recv : BindingTable E_recv pre_recv`,
a source section binding table `B_src : BindingTable E_src pre_src`, and the fresh local section
occurrence predicate `FreshOcc : Occurrence → Prop` (disjoint from `B_recv.coord` and carrying
fresh section heads not in `ζ_dep`), constructs a genuine `BindingTable E_out (pre_recv ≫ pre_out)`
preserving every receiver binding (`BindingTableExtends B_recv _ pre_out`) and transporting every
fresh section role coordinate and inductive decoration along `ρ' := (δ.transport ρ).2.2`, with
`coordInj` and `seedPriv` discharged automatically from `ρ.Injective` and `transport_fresh`. -/
noncomputable def replayBindingTable {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    {pre_recv : Metalean.Checker.Value.punitEnv.as ⟶ E_recv.as}
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_recv : BindingTable E_recv pre_recv)
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (hInj : ρ.Injective)
    (FreshOcc : Occurrence → Prop)
    (_hFreshDisj : ∀ occ, FreshOcc occ → B_recv.coord occ = none)
    (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      ∀ rc_r : RoleCoord (ζ := ζ_recv),
        roleCoordMapHead (δ.transport ρ).2.2 rc ≠
          rc_r.map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs) :
    BindingTable ((δ.transport ρ).2.1.apply E_recv)
      (pre_recv ≫ (δ.transport ρ).2.1.prefixEnv E_recv) := by
  classical
  let res := δ.transport ρ
  let δ' := res.2.1
  let ρ' := res.2.2
  let E_out := δ'.apply E_recv
  let pre_out : E_recv.as ⟶ E_out.as := δ'.prefixEnv E_recv
  have hInj' : ρ'.Injective := δ.transport_inj hInj
  have hPreInj : pre_out.sigs.toHeadRen.Injective := HeadRen.Injective.ofPrefix pre_out.sigs
  have hMapEq : ∀ rc_r : RoleCoord (ζ := ζ_recv),
      rc_r.map pre_out.sigs = roleCoordMapHead pre_out.sigs.toHeadRen rc_r := fun rc_r => by
    cases rc_r <;> rfl
  have hCoordEntryIdx : ∀ rc : RoleCoord (ζ := res.1),
      (∀ rc_r : RoleCoord (ζ := ζ_recv), rc ≠ rc_r.map pre_out.sigs) →
      ζ_recv.length ≤ rc.entryIndex := fun rc hNe => by
    cases rc with
    | const k nl η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.const k nl η_r) (congrArg _ h))
    | ind η s =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.ind η_r s) (congrArg (fun x => RoleCoord.ind x s) h))
    | ctor η s c =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.ctor η_r s c) (congrArg (fun x => RoleCoord.ctor x s c) h))
    | recr η s =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.recr η_r s) (congrArg (fun x => RoleCoord.recr x s) h))
    | quotTy η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotTy η_r) (congrArg RoleCoord.quotTy h))
    | quotMk η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotMk η_r) (congrArg RoleCoord.quotMk h))
    | quotLift η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotLift η_r) (congrArg RoleCoord.quotLift h))
    | quotInd η =>
      exact δ.transport_fresh_position (fun η_r h => hNe (.quotInd η_r) (congrArg RoleCoord.quotInd h))
  refine
    { resolve := fun n =>
        match B_recv.resolve n with
        | some occ => some occ
        | none =>
          match B_src.resolve n with
          | some occ => if FreshOcc occ then some occ else none
          | none => none
      coord := fun occ =>
        match B_recv.coord occ with
        | some rc => some (rc.map pre_out.sigs)
        | none => if FreshOcc occ then (B_src.coord occ).map (roleCoordMapHead ρ') else none
      indDecor := fun {ι} η =>
        if h : ∃ η_r : Head ζ_recv (.inductive ι), η = η_r.map pre_out.sigs then
          (B_recv.indDecor h.choose).map (fun d => h.choose_spec.symm ▸ d.map pre_out)
        else if h2 : ∃ η_s : Head ζ_src (.inductive ι), η = ρ'.apply η_s then
          (B_src.indDecor h2.choose).map (fun d => h2.choose_spec.symm ▸ indBlockDecorMapHead ρ' d)
        else none
      coordInj := fun o₁ o₂ rc h1 h2 => by
        cases hr1 : B_recv.coord o₁ with
        | some rc1 =>
          rw [hr1] at h1
          cases Option.some.inj h1
          cases hr2 : B_recv.coord o₂ with
          | some rc2 =>
            rw [hr2] at h2
            have heq := Option.some.inj h2
            rw [hMapEq rc1, hMapEq rc2] at heq
            exact B_recv.coordInj o₁ o₂ rc1 hr1 ((roleCoordMapHead_inj hPreInj heq) ▸ hr2)
          | none =>
            rw [hr2] at h2
            by_cases hf2 : FreshOcc o₂
            · simp only [hf2, ↓reduceIte, Option.map_eq_some_iff] at h2
              obtain ⟨rc2, hsrc2, heq⟩ := h2
              exact (hFreshHead o₂ rc2 hf2 hsrc2 rc1 heq).elim
            · simp only [hf2, ↓reduceIte] at h2; cases h2
        | none =>
          rw [hr1] at h1
          by_cases hf1 : FreshOcc o₁
          · simp only [hf1, ↓reduceIte, Option.map_eq_some_iff] at h1
            obtain ⟨rc1, hsrc1, rfl⟩ := h1
            cases hr2 : B_recv.coord o₂ with
            | some rc2 =>
              rw [hr2] at h2
              exact (hFreshHead o₁ rc1 hf1 hsrc1 rc2 (Option.some.inj h2).symm).elim
            | none =>
              rw [hr2] at h2
              by_cases hf2 : FreshOcc o₂
              · simp only [hf2, ↓reduceIte, Option.map_eq_some_iff] at h2
                obtain ⟨rc2, hsrc2, heq⟩ := h2
                exact B_src.coordInj o₁ o₂ rc1 hsrc1 ((roleCoordMapHead_inj hInj' heq.symm) ▸ hsrc2)
              · simp only [hf2, ↓reduceIte] at h2; cases h2
          · simp only [hf1, ↓reduceIte] at h1; cases h1
      seedPriv := fun o rc ho => by
        have hSeedPos :
            ((Head.here : Head Metalean.Checker.Value.punitSigs
              (.inductive Metalean.Checker.Value.PUnit.sig)).map
              (pre_recv ≫ pre_out).sigs).position =
            ((Head.here : Head Metalean.Checker.Value.punitSigs
              (.inductive Metalean.Checker.Value.PUnit.sig)).map pre_recv.sigs).position := by
          rw [head_position_map_eq, head_position_map_eq]
        rw [hSeedPos]
        cases hr : B_recv.coord o with
        | some rc_r =>
          rw [hr] at ho
          cases Option.some.inj ho
          have hIdx : (rc_r.map pre_out.sigs).entryIndex = rc_r.entryIndex := by
            cases rc_r <;> exact head_position_map_eq pre_out.sigs _
          rw [hIdx]
          exact B_recv.seedPriv o rc_r hr
        | none =>
          rw [hr] at ho
          by_cases hf : FreshOcc o
          · simp only [hf, ↓reduceIte, Option.map_eq_some_iff] at ho
            obtain ⟨rc_s, hsrc, rfl⟩ := ho
            have hGe : ζ_recv.length ≤ (roleCoordMapHead ρ' rc_s).entryIndex :=
              hCoordEntryIdx (roleCoordMapHead ρ' rc_s) (hFreshHead o rc_s hf hsrc)
            have hLt : ((Head.here : Head Metalean.Checker.Value.punitSigs
                (.inductive Metalean.Checker.Value.PUnit.sig)).map pre_recv.sigs).position <
                ζ_recv.length := head_position_lt_length _
            omega
          · simp only [hf, ↓reduceIte] at ho; cases ho
      support := fun sp =>
        match B_recv.support sp with
        | some occ => some occ
        | none =>
          match B_src.support sp with
          | some occ => if FreshOcc occ then some occ else none
          | none => none }

/-- Pure syntactic commutation of `DeltaEntries.transport` on base heads (requiring no `EnvWF`). -/
theorem DeltaEntries.transport_comm {ζ₀ ζ₁ ζ' : Sigs} {E' : Env ζ'}
    {ρ : HeadRen ζ₀ ζ'} (δ : DeltaEntries ζ₀ ζ₁) {sig : Sig} (η : Head ζ₀ sig) :
    (δ.transport ρ).2.2.apply (η.map δ.prefixSigs) =
      (ρ.apply η).map ((δ.transport ρ).2.1.prefixEnv E').sigs := by
  induction δ with
  | nil => rfl
  | snoc δ _ ih => exact congrArg Head.there ih

/-- **`replayBindingTable` Specification (`BindingTableExtends` + `BindingTableMap` +
`ExprDenotes` Transport — Audit Item 2):**
proves that `replayBindingTable`:
1. extends `B_recv` along `pre_out` (`BindingTableExtends B_recv B_out pre_out`),
2. maps every fresh section occurrence's `B_src.coord` via `roleCoordMapHead ρ'`, and
3. forms a `BindingTableMap B_src B_out ρ'` whenever `B_src` agrees with `B_recv` via `ρ` on
   non-fresh dependency bindings and the private `PUnit` seed head — immediately enabling
   `exprDenotes_mapHead` for every replayed section expression! -/
private theorem env_prefix_sigs_trans {ζ₀ ζ₁ ζ₂ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (p₁ : E₀.as ⟶ E₁.as) (p₂ : E₁.as ⟶ E₂.as) :
    (p₁ ≫ p₂).sigs = Sigs.Prefix.trans p₁.sigs p₂.sigs := by
  induction p₂ with
  | refl => rfl
  | step _ ih =>
    simp only [CategoryTheory.CategoryStruct.comp, Env.Prefix.trans, Env.Prefix.sigs, Sigs.Prefix.trans] at ih ⊢
    rw [ih]

private theorem option_map_cast_eq {α β : Type} {P : α → Type} {Q : β → Type}
    {f : α → β} (F : ∀ a, P a → Q (f a)) {x y : α} {z : β}
    (hxy : x = y) (hxz : f x = z) (hyz : f y = z)
    {B : ∀ a, Option (P a)} {d : P y} {q : Q z}
    (hb : B y = some d) (hq : hyz ▸ F y d = q) :
    Option.map (fun v => hxz ▸ F x v) (B x) = some q := by
  subst hxy; rw [hb]; exact congrArg some hq

theorem replayBindingTable_spec {ζ_dep ζ_src ζ_recv : Sigs}
    {E_dep : Env ζ_dep} {E_recv : Env ζ_recv} {ρ : HeadRen ζ_dep ζ_recv}
    (δ : DeltaEntries ζ_dep ζ_src)
    {pre_recv : Metalean.Checker.Value.punitEnv.as ⟶ E_recv.as}
    {pre_src : Metalean.Checker.Value.punitEnv.as ⟶ (δ.apply E_dep).as}
    (B_recv : BindingTable E_recv pre_recv)
    (B_src : BindingTable (δ.apply E_dep) pre_src)
    (hInj : ρ.Injective)
    (FreshOcc : Occurrence → Prop)
    (hFreshDisj : ∀ occ, FreshOcc occ → B_recv.coord occ = none)
    (hFreshHead : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      ∀ rc_r : RoleCoord (ζ := ζ_recv),
        roleCoordMapHead (δ.transport ρ).2.2 rc ≠
          rc_r.map ((δ.transport ρ).2.1.prefixEnv E_recv).sigs) :
    let res := δ.transport ρ
    let pre_out := res.2.1.prefixEnv E_recv
    let ρ' := res.2.2
    let B_out := replayBindingTable δ B_recv B_src hInj FreshOcc hFreshDisj hFreshHead
    BindingTableExtends B_recv B_out pre_out ∧
    (∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      B_out.coord occ = some (roleCoordMapHead ρ' rc)) ∧
    ((ρ'.apply ((Head.here : Head Metalean.Checker.Value.punitSigs
        (.inductive Metalean.Checker.Value.PUnit.sig)).map pre_src.sigs) =
      (Head.here : Head Metalean.Checker.Value.punitSigs
        (.inductive Metalean.Checker.Value.PUnit.sig)).map (pre_recv ≫ pre_out).sigs) →
     (∀ n occ rc, B_src.resolve n = some occ → B_src.coord occ = some rc → ¬ FreshOcc occ →
       ∃ occ_r rc_r, B_recv.resolve n = some occ_r ∧ B_recv.coord occ_r = some rc_r ∧
         rc_r.map pre_out.sigs = roleCoordMapHead ρ' rc) →
     (∀ n occ rc, B_src.resolve n = some occ → B_src.coord occ = some rc → FreshOcc occ →
       B_recv.resolve n = none) →
     (∀ {ι} (η_d : Head ζ_dep (.inductive ι)) d,
       B_src.indDecor (η_d.map δ.prefixSigs) = some d →
       ∃ d_r, B_recv.indDecor (ρ.apply η_d) = some d_r ∧
         ((δ.transport_comm (E' := E_recv) η_d).symm ▸ d_r.map pre_out) =
           indBlockDecorMapHead ρ' d) →
     (∀ sp occ rc, B_src.support sp = some occ → B_src.coord occ = some rc → ¬ FreshOcc occ →
       ∃ occ_r rc_r, B_recv.support sp = some occ_r ∧ B_recv.coord occ_r = some rc_r ∧
         rc_r.map pre_out.sigs = roleCoordMapHead ρ' rc) →
     (∀ sp occ rc, B_src.support sp = some occ → B_src.coord occ = some rc → FreshOcc occ →
       B_recv.support sp = none) →
     BindingTableMap B_src B_out ρ') := by
  dsimp only
  let res := δ.transport ρ
  let pre_out := res.2.1.prefixEnv E_recv
  let ρ' := res.2.2
  have hPreInj : pre_out.sigs.toHeadRen.Injective := HeadRen.Injective.ofPrefix pre_out.sigs
  have hInj' : ρ'.Injective := δ.transport_inj hInj
  have hExt : BindingTableExtends B_recv
      (replayBindingTable δ B_recv B_src hInj FreshOcc hFreshDisj hFreshHead) pre_out :=
    { pre_sigs := env_prefix_sigs_trans pre_recv pre_out
      resolve_mono := fun n occ hr => by dsimp only [replayBindingTable]; rw [hr]
      coord_mono := fun occ rc hc => by dsimp only [replayBindingTable]; rw [hc]
      support_mono := fun sp occ hs => by dsimp only [replayBindingTable]; rw [hs]
      indDecor_mono := fun {ι} η d hd => by
        dsimp only [replayBindingTable]
        split
        · rename_i hex
          have hch : hex.choose = η := hPreInj hex.choose_spec.symm
          exact option_map_cast_eq (fun _ d => IndBlockDecor.map pre_out d) hch _ rfl hd rfl
        · rename_i hneg
          exact (hneg ⟨η, rfl⟩).elim }
  have hFreshCoord : ∀ occ rc, FreshOcc occ → B_src.coord occ = some rc →
      (replayBindingTable δ B_recv B_src hInj FreshOcc hFreshDisj hFreshHead).coord occ =
        some (roleCoordMapHead ρ' rc) := fun occ rc hf hsrc => by
    dsimp only [replayBindingTable]
    rw [hFreshDisj occ hf]
    simp only [hf, ↓reduceIte, hsrc, Option.map_some]
    rfl
  refine ⟨hExt, hFreshCoord, fun hSeed hResDep hResFresh hIndDep hSuppDep hSuppFresh =>
    ⟨hSeed, ?_, ?_, ?_⟩⟩
  · intro n occ rc hres hco
    by_cases hf : FreshOcc occ
    · refine ⟨occ, ?_, hFreshCoord occ rc hf hco⟩
      dsimp only [replayBindingTable]
      rw [hResFresh n occ rc hres hco hf, hres]
      simp only [hf, ↓reduceIte]
    · obtain ⟨occ_r, rc_r, hr1, hr2, hr3⟩ := hResDep n occ rc hres hco hf
      exact ⟨occ_r, hExt.resolve_mono n occ_r hr1, hr3 ▸ hExt.coord_mono occ_r rc_r hr2⟩
  · intro ι η d hd
    dsimp only [replayBindingTable]
    split
    · rename_i hex
      obtain ⟨η_d, hηs, hηr⟩ := δ.transport_fresh (E' := E_recv) hex.choose_spec
      subst hηs
      have hch : hex.choose = ρ.apply η_d := hηr.symm
      obtain ⟨d_r, hdr, hdeq⟩ := hIndDep η_d d hd
      exact option_map_cast_eq
        (P := fun x => IndBlockDecor E_recv x)
        (Q := fun x => IndBlockDecor (res.2.1.apply E_recv) x)
        (f := Head.map pre_out.sigs)
        (B := fun x => B_recv.indDecor x)
        (fun _ d => IndBlockDecor.map pre_out d) hch _
        (δ.transport_comm (E' := E_recv) η_d).symm hdr hdeq
    · split
      · rename_i _ hex2
        have hch : hex2.choose = η := hInj' hex2.choose_spec.symm
        exact option_map_cast_eq (fun _ d => indBlockDecorMapHead ρ' d) hch _ rfl hd rfl
      · rename_i _ hneg2
        exact (hneg2 ⟨η, rfl⟩).elim
  · intro sp occ rc hsp hco
    by_cases hf : FreshOcc occ
    · refine ⟨occ, ?_, hFreshCoord occ rc hf hco⟩
      dsimp only [replayBindingTable]
      rw [hSuppFresh sp occ rc hsp hco hf, hsp]
      simp only [hf, ↓reduceIte]
    · obtain ⟨occ_r, rc_r, hr1, hr2, hr3⟩ := hSuppDep sp occ rc hsp hco hf
      exact ⟨occ_r, hExt.support_mono sp occ_r hr1, hr3 ▸ hExt.coord_mono occ_r rc_r hr2⟩

/-- **Headline Corollary (Non-Order-Preserving Isomorphism for Independent Imports `A; B` vs `B; A`
— Audit Item 2):**
given two independent well-formed module deltas `δA` and `δB` built atop a common base `E₀`,
constructing both installation orders `E_AB := (E₀ + δA) + δB` and `E_BA := (E₀ + δB) + δA`
yields well-formed environments `EnvWF E_AB` and `EnvWF E_BA` connected by **mutually inverse,
injective, non-order-preserving `EnvMap` homomorphisms** `ρ_AB_BA : HeadRen _ _` and
`ρ_BA_AB : HeadRen _ _` (`ρ_BA_AB ∘ ρ_AB_BA = id` and `ρ_AB_BA ∘ ρ_BA_AB = id`, hence both
`HeadRen.Injective`) that preserve every base head identically and transport every `DefeqR`/`TypeEqR`
judgment in both directions! -/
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
    ∃ (ρ_AB_BA : HeadRen resB_on_A.1 resA_on_B.1) (ρ_BA_AB : HeadRen resA_on_B.1 resB_on_A.1),
      EnvMap E_AB E_BA ρ_AB_BA ∧
      ρ_AB_BA.Injective ∧
      EnvMap E_BA E_AB ρ_BA_AB ∧
      ρ_BA_AB.Injective ∧
      (∀ {sig} (η : Head resB_on_A.1 sig), ρ_BA_AB.apply (ρ_AB_BA.apply η) = η) ∧
      (∀ {sig} (η : Head resA_on_B.1 sig), ρ_AB_BA.apply (ρ_BA_AB.apply η) = η) ∧
      (∀ {sig} (η : Head ζ₀ sig),
        ρ_AB_BA.apply ((η.map δA.prefixSigs).map resB_on_A.2.1.prefixSigs) =
          (η.map δB.prefixSigs).map resA_on_B.2.1.prefixSigs) ∧
      (∀ {sig} (η : Head ζ₀ sig),
        ρ_BA_AB.apply ((η.map δB.prefixSigs).map resA_on_B.2.1.prefixSigs) =
          (η.map δA.prefixSigs).map resB_on_A.2.1.prefixSigs) := by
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
        (∀ {sig} (η : Head ζ_1 sig), ρ.apply (η.map r21.2.1.prefixSigs) = r12.2.2.apply η) ∧
        (∀ {sig} (η : Head ζ_2 sig), ρ.apply (r21.2.2.apply η) = η.map r12.2.1.prefixSigs) ∧
        ∀ {sig} (η : Head ζ_0 sig),
          ρ.apply ((η.map d1.prefixSigs).map r21.2.1.prefixSigs) =
            (η.map d2.prefixSigs).map r12.2.1.prefixSigs := by
    intro ζ_0 ζ_1 ζ_2 E_0 d1 hd1 d2 hd2 h0
    have hE1 : EnvWF (d1.apply E_0) := hd1.envWF h0
    have hE2 : EnvWF (d2.apply E_0) := hd2.envWF h0
    have hM1 : EnvMap E_0 (d1.apply E_0) (d1.prefixEnv E_0).sigs.toHeadRen := EnvMap.ofPrefix (d1.prefixEnv E_0)
    have hM2 : EnvMap E_0 (d2.apply E_0) (d2.prefixEnv E_0).sigs.toHeadRen := EnvMap.ofPrefix (d2.prefixEnv E_0)
    obtain ⟨_, hE12, hMap2_12, _, hComm2_12, _, _, _⟩ := replay_delta_envMap_sound hE1 hM1 d2 hd2
    obtain ⟨_, hE21, hMap1_21, _, hComm1_21, _, _, _⟩ := replay_delta_envMap_sound hE2 hM2 d1 hd1
    let pre12 : (d2.apply E_0).as ⟶ ((d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.apply (d2.apply E_0)).as :=
      (d1.transport (d2.prefixEnv E_0).sigs.toHeadRen).2.1.prefixEnv (d2.apply E_0)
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
    obtain ⟨ρ, hMap_12_21, hOn1, hOn2⟩ := hLift hMap1_21 d2 hMap2_into_21 hAgree
    refine ⟨hE12, hE21, ρ, hMap_12_21, hOn1, fun η => ?_, fun η => ?_⟩
    · simpa [pre12, DeltaEntries.prefixEnv_sigs] using hOn2 η
    · rw [hOn1 (η.map d1.prefixSigs)]
      have hc := hAgree η
      simpa [pre12, DeltaEntries.prefixEnv_sigs] using hc
  obtain ⟨hEAB, hEBA, ρ1, hM1, hOnA1, hOnB1, hC1⟩ := hSwapAux δA hA δB hB hE₀
  obtain ⟨_, _, ρ2, hM2, hOnB2, hOnA2, hC2⟩ := hSwapAux δB hB δA hA hE₀
  have hInv1 : ∀ {sig} (η : Head (δB.transport (δA.prefixEnv E₀).sigs.toHeadRen).1 sig),
      ρ2.apply (ρ1.apply η) = η := fun η => by
    rcases δB.transport_head_dichotomy (E' := δA.apply E₀) η with ⟨ηA, rfl⟩ | ⟨ηB, rfl, _⟩
    · have h1 := hOnA1 ηA
      rw [← DeltaEntries.prefixEnv_sigs (E₀ := δA.apply E₀)] at h1
      rw [h1]
      simpa [DeltaEntries.prefixEnv_sigs] using hOnA2 ηA
    · rw [hOnB1, hOnB2]
  have hInv2 : ∀ {sig} (η : Head (δA.transport (δB.prefixEnv E₀).sigs.toHeadRen).1 sig),
      ρ1.apply (ρ2.apply η) = η := fun η => by
    rcases δA.transport_head_dichotomy (E' := δB.apply E₀) η with ⟨ηB, rfl⟩ | ⟨ηA, rfl, _⟩
    · have h2 := hOnB2 ηB
      rw [← DeltaEntries.prefixEnv_sigs (E₀ := δB.apply E₀)] at h2
      rw [h2]
      simpa [DeltaEntries.prefixEnv_sigs] using hOnB1 ηB
    · rw [hOnA2, hOnA1]
  exact ⟨hEAB, hEBA, ρ1, ρ2, hM1,
    fun h => by simpa [hInv1] using congrArg ρ2.apply h,
    hM2,
    fun h => by simpa [hInv2] using congrArg ρ1.apply h,
    hInv1, hInv2, hC1, hC2⟩

/-! ### 5. `parse.artifact.replay` Decomposition & `import_hashed_artifact` Coupling (Audit Item 2) -/

/-- Exact loop invariant for `parse.artifact.replay_loop`: appends each imported `Installed.rows`
in slice order. -/
theorem replay_loop_spec
    (imports : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)) :
    ∀ (acc : alloc.vec.Vec parse.artifact.InstalledRows) (i : Usize)
      (out : alloc.vec.Vec parse.artifact.InstalledRows),
      parse.artifact.replay_loop imports acc i = Result.ok out →
      out.val = acc.val ++ (imports.val.drop i.val).map (·.rows) := by
  partial_induct parse.artifact.replay_loop
  intro loop ih acc i out h
  dsimp only at h
  by_cases hlt : i < alloc.vec.Vec.len imports
  · simp only [hlt, ↓reduceIte] at h
    have hltNat : i.val < imports.val.length := by
      have h1 : i.val < (alloc.vec.Vec.len imports).val := hlt
      have h2 : (alloc.vec.Vec.len imports).val = imports.val.length := by simp [alloc.vec.Vec.len]
      omega
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hrec := ih acc1 i1 out h
    have haEq : imports.val[i.val] = a := by
      rw [alloc.vec.Vec.index_slice_index] at ha
      unfold alloc.vec.Vec.index_usize at ha
      cases hg : imports.val[i.val]? with
      | none =>
        rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at ha
        exact absurd ha (by simp)
      | some y =>
        rw [alloc.vec.Vec.getElem?_Nat_eq, hg] at ha
        cases Result.ok_injective ha
        exact Option.some.inj ((List.getElem?_eq_getElem hltNat).symm.trans hg)
    have hi1Val : i1.val = i.val + 1 := by
      have hadd := UScalar.add_equiv i 1#usize
      rw [hi1] at hadd; simp only [Result.match.ok] at hadd
      have h1v : (1#usize).val = 1 := rfl; omega
    have hacc1 : acc1.val = acc.val ++ [a.rows] := vec_push_val_eq_m4 hpush
    rw [hrec, hacc1, hi1Val, List.append_assoc, List.singleton_append, ← haEq]
    congr 1
    rw [List.drop_eq_getElem_cons hltNat]
    rfl
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    have hge : imports.val.length ≤ i.val := by
      have h1 : ¬ (i.val < (alloc.vec.Vec.len imports).val) := hlt
      have h2 : (alloc.vec.Vec.len imports).val = imports.val.length := by simp [alloc.vec.Vec.len]
      omega
    rw [List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]

/-- **Structural Replay Decomposition (`parse.artifact.replay` — Audit Item 2):**
every successful `parse.artifact.replay` executes the full seven-stage wire pipeline:
1. `manifest.read_references`,
2. `replay_loop` extracting `imported.val = refs.val.map (·.rows)`,
3. `arena.read_tables`,
4. `decls.read_directory`,
5. `arena.read_terms`,
6. `decls.read_blocks`,
7. `wire.Reader.end` proving exact wire consumption (`reader5.remaining.val = []`),
   plus `literal_dependencies` validation when string or nat literals were used! -/
theorem replay_steps_spec
    {inp inp' : parse.Input} {reader : parse.artifact.wire.Reader}
    {module : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec ((Array U8 32#usize) × U32)}
    (h : parse.artifact.replay inp reader module prov = Result.ok (.Ok (rows, addresses), inp')) :
    ∃ refs reader1 imported rows0 input1 reader2 rows1 input2 reader3 rows2 dir
      input3 reader4 needs literals reader5,
      parse.artifact.manifest.read_references reader inp module = Result.ok (.Ok refs, reader1) ∧
      imported.val = refs.val.map (·.rows) ∧
      parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = Result.ok rows0 ∧
      parse.artifact.arena.read_tables inp reader1 (alloc.vec.Vec.deref imported) rows0 =
        Result.ok (.Ok (), input1, reader2, rows1) ∧
      parse.artifact.decls.read_directory input1 reader2 (alloc.vec.Vec.deref imported) rows1 prov =
        Result.ok (.Ok dir, input2, reader3, rows2) ∧
      parse.artifact.arena.read_terms input2 reader3 (alloc.vec.Vec.deref imported) rows2
        (alloc.vec.Vec.deref dir.blocks) (alloc.vec.Vec.deref dir.arities) =
        Result.ok (.Ok (needs, literals), input3, reader4, rows) ∧
      parse.artifact.decls.read_blocks input3 reader4 (alloc.vec.Vec.deref imported) rows dir
        (alloc.vec.Vec.deref needs) = Result.ok (.Ok (), inp', reader5) ∧
      reader5.remaining.val = [] ∧
      addresses = dir.addresses ∧
      (literals.string = true →
        ∃ s7, lift (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok s7 ∧
          parse.Input.literal_dependencies inp' s7 = Result.ok (.Ok ())) ∧
      (literals.string = false → literals.nat = true →
        ∃ s7, lift (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok s7 ∧
          parse.Input.literal_dependencies inp' s7 = Result.ok (.Ok ())) := by
  unfold parse.artifact.replay at h
  obtain ⟨⟨r0, reader1⟩, hr0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok refs =>
    obtain ⟨imported, himp, h⟩ := bind_eq_ok h
    have himpVal : imported.val = refs.val.map (·.rows) := by
      have hrl := replay_loop_spec refs (alloc.vec.Vec.with_capacity _ _) 0#usize imported himp
      simpa [alloc.vec.Vec.with_capacity] using hrl
    obtain ⟨rows0, hrows0, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, input1, reader2, rows1⟩, hr1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok _ =>
      obtain ⟨⟨r2, input2, reader3, rows2⟩, hr2, h⟩ := bind_eq_ok h
      cases r2 with
      | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok dir =>
        obtain ⟨⟨r3, input3, reader4, rows3⟩, hr3, h⟩ := bind_eq_ok h
        cases r3 with
        | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok val2 =>
          rcases val2 with ⟨needs, literals⟩
          obtain ⟨⟨r4, input4, reader5⟩, hr4, h⟩ := bind_eq_ok h
          cases r4 with
          | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
          | Ok _ =>
            obtain ⟨r5, hr5, h⟩ := bind_eq_ok h
            cases r5 with
            | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
            | Ok _ =>
              have hEnd : reader5.remaining.val = [] := by
                unfold parse.artifact.wire.Reader.end at hr5
                obtain ⟨b, hb, hr5⟩ := bind_eq_ok hr5
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hr5
                  obtain ⟨_, -, hr5⟩ := bind_eq_ok hr5; cases Result.ok_injective hr5
                | true =>
                  unfold core.slice.Slice.is_empty at hb
                  simpa using Result.ok_injective hb
              cases hstr : literals.string with
              | true =>
                simp only [hstr, ↓reduceIte] at h
                obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
                obtain ⟨r6, hr6, h⟩ := bind_eq_ok h
                cases r6 with
                | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok _ =>
                  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hpair)
                  exact ⟨refs, reader1, imported, rows0, input1, reader2, rows1, input2, reader3,
                    rows2, dir, input3, reader4, needs, literals, reader5,
                    hr0, himpVal, hrows0, hr1, hr2, hr3, hr4, hEnd, rfl,
                    (fun _ => ⟨s7, hs7, hr6⟩), fun hc => by rw [hstr] at hc; cases hc⟩
              | false =>
                simp only [hstr, Bool.false_eq_true, ↓reduceIte] at h
                cases hnat : literals.nat with
                | true =>
                  simp only [hnat, ↓reduceIte] at h
                  obtain ⟨s7, hs7, h⟩ := bind_eq_ok h
                  obtain ⟨r6, hr6, h⟩ := bind_eq_ok h
                  cases r6 with
                  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hpair)
                    exact ⟨refs, reader1, imported, rows0, input1, reader2, rows1, input2, reader3,
                      rows2, dir, input3, reader4, needs, literals, reader5,
                      hr0, himpVal, hrows0, hr1, hr2, hr3, hr4, hEnd, rfl,
                      (fun hc => by rw [hstr] at hc; cases hc), fun _ _ => ⟨s7, hs7, hr6⟩⟩
                | false =>
                  simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hpair)
                  exact ⟨refs, reader1, imported, rows0, input1, reader2, rows1, input2, reader3,
                    rows2, dir, input3, reader4, needs, literals, reader5,
                    hr0, himpVal, hrows0, hr1, hr2, hr3, hr4, hEnd, rfl,
                    (fun hc => by rw [hstr] at hc; cases hc), fun _ hc => by rw [hnat] at hc; cases hc⟩

/-- **Headline Theorem (`parse.artifact.Input.import_hashed_artifact` Tight Framing — Audit Items 2 & 5):**
verifies:
1. Hash mismatch refuses immediately with `inp' = inp` before touching any state.
2. `resolve_imports` or `manifest.read` failures refuse with `inp' = inp`.
3. On `.Ok prov`, the hash matches `expected_hash`, `open_module_artifact` opened nested
   `publication` and `module` checkpoints, `parse.artifact.replay` replayed the section,
   `commit_artifact_checkpoint` committed `cp.module`, `views.artifacts` registered the exact
   `Installed` record at `module.index` via `storage.Map.insert` (verified via `mapGetInstalled`),
   and `commit_artifact_checkpoint` committed `cp.publication` (settling `inp'.transaction = cp.publication.parent`,
   `inp'.transaction_failed = false`, and `inp'.views.current = none`).
4. On `.Err e`, every branch carries its exact preceding witness chain (zero unconstrained existentials!). -/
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
      ∃ actual_hash imports reader1 cp self1 self2, ∃ (self3 : parse.Input), ∃ rows addresses nameArc m,
        inst.hash hasher bytes = Result.ok actual_hash ∧
        actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        parse.artifact.Input.commit_artifact_checkpoint self2 cp.module = Result.ok (.Ok (), self3) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        let installed : parse.artifact.Installed :=
          { «name» := nameArc, hash := expected_hash, toolchain := module.toolchain,
            provenance := prov, direct := imports.direct,
            rows := parse.artifact.InstalledRows.Owned rows addresses }
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self3.views.artifacts module.index installed = Result.ok m ∧
        mapGetInstalled m module.index = Result.ok (some installed) ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self3 with views := { self3.views with artifacts := m } } cp.publication = Result.ok (.Ok (), inp') ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        inp'.views.current = none) ∧
    (∀ e, r = .Err e →
      inp' = inp ∨
      (∃ actual_hash imports prov reader1 e2,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Err e2, inp')) ∨
      (∃ actual_hash imports prov reader1 cp self1 self2 eRep rRb,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Err eRep, self2) ∧
        parse.artifact.Input.rollback_module_artifact self2 cp = Result.ok (rRb, inp')) ∨
      (∃ actual_hash imports prov reader1 cp self1 self2 rows addresses self3 e3 rRb,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        parse.artifact.Input.commit_artifact_checkpoint self2 cp.module = Result.ok (.Err e3, self3) ∧
        parse.transaction.Input.rollback self3 cp.publication = Result.ok (rRb, inp')) ∨
      (∃ actual_hash imports prov reader1 cp self1 self2 rows addresses self3 nameArc m e4,
        inst.hash hasher bytes = Result.ok actual_hash ∧ actual_hash = expected_hash ∧
        parse.artifact.Module.resolve_imports module inp = Result.ok (.Ok imports) ∧
        parse.artifact.manifest.read ⟨bytes⟩ module (alloc.vec.Vec.deref imports.modules) =
          Result.ok (.Ok prov, reader1) ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        parse.artifact.Input.commit_artifact_checkpoint self2 cp.module = Result.ok (.Ok (), self3) ∧
        alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from module.name = Result.ok nameArc ∧
        let installed : parse.artifact.Installed :=
          { «name» := nameArc, hash := expected_hash, toolchain := module.toolchain,
            provenance := prov, direct := imports.direct,
            rows := parse.artifact.InstalledRows.Owned rows addresses }
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
          self3.views.artifacts module.index installed = Result.ok m ∧
        parse.artifact.Input.commit_artifact_checkpoint
          { self3 with views := { self3.views with artifacts := m } } cp.publication = Result.ok (.Err e4, inp'))) := by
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
            fun _ _ => .inr (.inl ⟨a, imports, prov, reader1, e2, ha, haEq, hr0, hr1, hopen⟩)⟩
        | Ok cp =>
          obtain ⟨⟨rRep, self2⟩, hrep, h⟩ := bind_eq_ok h
          cases rRep with
          | Err eRep =>
            obtain ⟨⟨rRb, self3⟩, hrb, h⟩ := bind_eq_ok h
            cases rRb with
            | Ok _ =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2, eRep, .Ok (),
                  ha, haEq, hr0, hr1, hopen, hrep, hrb⟩))⟩
            | Err eRb =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                fun _ _ => .inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2, eRep, .Err eRb,
                  ha, haEq, hr0, hr1, hopen, hrep, hrb⟩))⟩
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
                  fun _ _ => .inr (.inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2,
                    rows, addresses, self3, e3, .Ok (), ha, haEq, hr0, hr1, hopen, hrep, hcmMod, hrb⟩)))⟩
              | Err eRb =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inl ⟨a, imports, prov, reader1, cp, self1, self2,
                    rows, addresses, self3, e3, .Err eRb, ha, haEq, hr0, hr1, hopen, hrep, hcmMod, hrb⟩)))⟩
            | Ok _ =>
              obtain ⟨nameArc, hnameArc, h⟩ := bind_eq_ok h
              simp only [lift, alloc.sync.Arc.new, bind_ok] at h
              obtain ⟨m, hins, h⟩ := bind_eq_ok h
              obtain ⟨⟨r4, self4⟩, hcmPub, h⟩ := bind_eq_ok h
              cases r4 with
              | Err e4 =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                exact ⟨hNoMismatch, (fun _ hc => by cases hc),
                  fun _ _ => .inr (.inr (.inr (.inr ⟨a, imports, prov, reader1, cp, self1, self2,
                    rows, addresses, self3, nameArc, m, e4, ha, haEq, hr0, hr1, hopen, hrep,
                    hcmMod, hnameArc, hins, hcmPub⟩)))⟩
              | Ok _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                obtain ⟨_, _, _, _, _, _, _, _, hPubCur, _, _, _, _, _⟩ :=
                  (open_module_artifact_frame hopen).2.2.1 cp rfl
                obtain ⟨_, _, _, _, _, _, _, _, hcmV, _, _, _, _, htx', htf', _⟩ :=
                  (commit_artifact_checkpoint_frame hArc hcmPub).1 rfl
                let installed : parse.artifact.Installed :=
                  parse.artifact.Installed.mk nameArc expected_hash module.toolchain prov imports.direct
                    (parse.artifact.InstalledRows.Owned rows addresses)
                have hLook : mapGetInstalled m module.index = Result.ok (some installed) := by
                  have hmg := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
                    core.clone.CloneU32 lawfulEq_u32 (fun _ => rfl) lawfulEq_u32 hins module.index
                  simpa [mapGetInstalled] using hmg
                refine ⟨hNoMismatch, fun p hp => ?_, fun _ hc => by cases hc⟩
                cases core.result.Result.Ok.inj hp
                exact ⟨a, imports, reader1, cp, self1, self2, self3, rows, addresses, nameArc, m,
                  ha, haEq, hr0, hr1, hopen, hrep, hcmMod, hnameArc, hins, hLook, hcmPub, htx', htf',
                  ((views_commit_spec hcmV).2.2.2.2.2.2.2.1 hPubCur).1⟩

/-- **End-to-End `M4InputCoupled` Theorem for `parse.artifact.Input.import_hashed_artifact`
(Audit Item 2):**
connects `import_hashed_artifact` directly to `open_module_artifact_coupled`, `replay_steps_spec`,
`commit_artifact_checkpoint_coupled`, and `views_insert_artifact_coupled`:
- Hash mismatch, `resolve_imports` failure, and `manifest.read` failure preserve `inp' = inp`
  (and `M4InputCoupled inp T`).
- On `.Ok prov`, given that the wire replay step `parse.artifact.replay` produces a coupled
  idle target `(self2, T_after)` (whose logical extension is established by `replay_delta_envMap_sound`
  + `replayBindingTable_spec` in M4 Part II), `import_hashed_artifact` commits `cp.module`,
  registers the exact `Installed` record at `module.index` (verified via `mapGetInstalled`),
  commits `cp.publication`, and delivers `M4InputCoupled inp' T_after` with `inp'.views.current = none`,
  `inp'.transaction = cp.publication.parent`, `inp'.transaction_failed = false`, and exact
  7-stage wire consumption (`reader5.remaining.val = []`). -/
theorem import_hashed_artifact_coupled (hArc : ArcGetMutLaw) (hMapErr : MapErrOkLaw)
    (hMapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {H : Type} (inst : parse.artifact.SectionHasher H)
    {inp inp' : parse.Input} {module : parse.artifact.Module}
    {bytes : Slice U8} {expected_hash : Array U8 32#usize} {hasher : H}
    {T : M4Target}
    {r : core.result.Result parse.artifact.manifest.Provenance (error_ast.Error error.Diagnostic)}
    (hj : inp.jobs.val = []) (hp : inp.pending.val = []) (hpb : inp.pending_batch = none)
    (hC : M4InputCoupled inp T)
    (h : parse.artifact.Input.import_hashed_artifact inst inp module bytes expected_hash hasher =
      Result.ok (r, inp')) :
    (∀ actual_hash, inst.hash hasher bytes = Result.ok actual_hash →
      actual_hash ≠ expected_hash → (∃ e, r = .Err e) ∧ inp' = inp ∧ M4InputCoupled inp' T) ∧
    (∀ prov, r = .Ok prov →
      ∃ actual_hash imports reader1 cp self1 self2, ∃ (self3 : parse.Input), ∃ rows addresses nameArc m,
        inst.hash hasher bytes = Result.ok actual_hash ∧
        actual_hash = expected_hash ∧
        parse.artifact.Input.open_module_artifact inp module imports = Result.ok (.Ok cp, self1) ∧
        M4InputCoupled self1 T ∧
        parse.artifact.replay self1 reader1 module prov = Result.ok (.Ok (rows, addresses), self2) ∧
        (∃ refs rdr1 imported rows0 i1 rdr2 rws1 i2 rdr3 rws2 dir i3 rdr4 needs literals rdr5,
          parse.artifact.manifest.read_references reader1 self1 module = Result.ok (.Ok refs, rdr1) ∧
          imported.val = refs.val.map (·.rows) ∧
          parse.artifact.decls.read_blocks i3 rdr4 (alloc.vec.Vec.deref imported) rows dir
            (alloc.vec.Vec.deref needs) = Result.ok (.Ok (), self2, rdr5) ∧
          rdr5.remaining.val = [] ∧
          addresses = dir.addresses ∧
          (literals.string = true →
            ∃ s7, lift (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok s7 ∧
              parse.Input.literal_dependencies self2 s7 = Result.ok (.Ok ())) ∧
          (literals.string = false → literals.nat = true →
            ∃ s7, lift (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok s7 ∧
              parse.Input.literal_dependencies self2 s7 = Result.ok (.Ok ())) ∧
          parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = Result.ok rows0 ∧
          parse.artifact.arena.read_tables self1 rdr1 (alloc.vec.Vec.deref imported) rows0 =
            Result.ok (.Ok (), i1, rdr2, rws1) ∧
          parse.artifact.decls.read_directory i1 rdr2 (alloc.vec.Vec.deref imported) rws1 prov =
            Result.ok (.Ok dir, i2, rdr3, rws2) ∧
          parse.artifact.arena.read_terms i2 rdr3 (alloc.vec.Vec.deref imported) rws2
            (alloc.vec.Vec.deref dir.blocks) (alloc.vec.Vec.deref dir.arities) =
            Result.ok (.Ok (needs, literals), i3, rdr4, rows)) ∧
        let installed : parse.artifact.Installed :=
          { «name» := nameArc, hash := expected_hash, toolchain := module.toolchain,
            provenance := prov, direct := imports.direct,
            rows := parse.artifact.InstalledRows.Owned rows addresses }
        mapGetInstalled m module.index = Result.ok (some installed) ∧
        inp'.transaction = cp.publication.parent ∧
        inp'.transaction_failed = false ∧
        inp'.views.current = none ∧
        (∀ T_after : M4Target,
          self2.jobs.val = [] → self2.pending.val = [] → self2.pending_batch = none →
          M4InputCoupled self2 T_after →
          M4InputCoupled inp' T_after ∧
          (∀ snaps ePub eMod, EnvJournaled self2.env (snaps ++ [ePub, eMod]) → EnvJournaled inp'.env snaps))) := by
  obtain ⟨hMis, hOk, _⟩ := import_hashed_artifact_frame hArc inst h
  refine ⟨fun actual_hash hact hne => by
    obtain ⟨he, heq⟩ := hMis actual_hash hact hne
    exact ⟨he, heq, heq ▸ hC⟩, fun prov hprov => ?_⟩
  obtain ⟨a, imports, reader1, cp, self1, self2, self3, rows, addresses, nameArc, m,
    ha, haEq, _, _, hopen, hrep, hcmMod, hnameArc, hins, hLook, hcmPub, htx', htf', hcur'⟩ := hOk prov hprov
  obtain ⟨_, _, hC1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    (open_module_artifact_coupled hArc hMapErr hMapErrOk hj hp hpb hC hopen).2.2.1 cp rfl
  obtain ⟨refs, rdr1, imported, rows0, i1, rdr2, rws1, i2, rdr3, rws2, dir, i3, rdr4, needs,
    literals, rdr5, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := replay_steps_spec hrep
  refine ⟨a, imports, reader1, cp, self1, self2, self3, rows, addresses, nameArc, m,
    ha, haEq, hopen, hC1, hrep,
    ⟨refs, rdr1, imported, rows0, i1, rdr2, rws1, i2, rdr3, rws2, dir, i3, rdr4, needs,
      literals, rdr5, s1, s2, s7, s8, s9, s10, s11, s3, s4, s5, s6⟩,
    hLook, htx', htf', hcur', fun T_after hj2 hp2 hpb2 hC2 => ?_⟩
  obtain ⟨hC3, _, _, _, _, hp3, hpb3, hj3, _, _, _, _, hJ3, _⟩ :=
    (commit_artifact_checkpoint_coupled hArc hMapErr hMapErrOk hj2 hp2 hpb2 hC2 hcmMod).1 rfl
  obtain ⟨_, _, hC3m, _, hJ3m⟩ := views_insert_artifact_coupled hins hC3
  obtain ⟨hC4, _, _, _, _, _, _, _, _, _, _, _, hJ4, _⟩ :=
    (commit_artifact_checkpoint_coupled (inp := { self3 with views := { self3.views with artifacts := m } })
      hArc hMapErr hMapErrOk hj3 hp3 hpb3 hC3m hcmPub).1 rfl
  refine ⟨hC4, fun snaps ePub eMod hJ2 => ?_⟩
  have hAssoc : snaps ++ [ePub, eMod] = (snaps ++ [ePub]) ++ [eMod] := by simp
  rw [hAssoc] at hJ2
  exact hJ4 snaps ePub (hJ3m (snaps ++ [ePub]) (hJ3 (snaps ++ [ePub]) eMod hJ2))

#print axioms views_clear_view_spec
#print axioms views_begin_spec
#print axioms views_commit_spec
#print axioms views_rollback_general
#print axioms views_rollback_no_mod
#print axioms finish_any_result_preserves
#print axioms m4_input_rollback_coupled
#print axioms rollback_module_artifact_coupled
#print axioms m4_views_context_coupled
#print axioms m4_flush_idle_coupled
#print axioms m4_checkpoint_coupled
#print axioms m4_commit_checkpoint_coupled
#print axioms commit_artifact_checkpoint_frame
#print axioms commit_artifact_checkpoint_coupled
#print axioms open_module_artifact_frame
#print axioms open_module_artifact_coupled
#print axioms begin_module_artifact_frame
#print axioms begin_module_artifact_coupled
#print axioms views_insert_artifact_coupled
#print axioms views_take_installed_blocks_coupled
#print axioms commit_hashed_artifact_frame
#print axioms commit_hashed_artifact_coupled
#print axioms encode_rows_and_hash_spec
#print axioms artifact_writer_slice_envMap
#print axioms commit_hashed_artifact_writer_slice_sound
#print axioms replay_delta_envMap_sound
#print axioms replayBindingTable_spec
#print axioms replay_swap_independent_modules
#print axioms replay_steps_spec
#print axioms import_hashed_artifact_frame
#print axioms import_hashed_artifact_coupled

end Layered.Check
