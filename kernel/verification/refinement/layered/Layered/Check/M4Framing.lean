import Layered.Check.EntryPointsSoundness
import Layered.Check.M2EnvJournaled
import Layered.Check.NdjsonCouple
import Layered.Check.MapSpec

/-!
# M4 Part I (Step 2): View-Parameterized Coupling (`M4InputCoupled`) and Entry-Point Framing

Implements Step 2 of `ideas/m4-entry-points-and-footprint.md` Part I:

1. **View-parameterized coupling (`M4Target`, `M4InputCoupled`):** generalizes `M1InputCoupled`
   with explicit root-input tracking (`inp.root = T.isRoot`), view/poisoning parameterization
   (`inp.views.current`, `inp.transaction_failed`), partial-axiom mask coherence
   (`PartialMaskCoherent`), copy/routing coherence (`ViewRoutingCoherent`), and structural
   fingerprint cache validity (`FingerprintsValidFor`). Proves bidirectional bridges
   `M4InputCoupled.toM1` / `M4InputCoupled.ofM1` and `M4InputCoupled.settled_coverage`.
2. **Root inputs & publication/read refusal:** `input_new_root_sound`, `input_into_root_sound`,
   `input_is_root_spec`, `ensure_publishes_root_err`, `ensure_publishes_nonroot_ok`,
   `ensure_reads_root_err`, `ensure_reads_nonroot_ok`.
3. **Pure physical & view inspections:** `get_decl_spec`, `name_key_spec`, `name_text_spec`,
   `name_count_spec`, `get_level_spec`, `get_node_spec`, `term_counts_spec`, `count_spec`,
   `visible_constant_empty_local`, `declared_spec`, `view_generation_spec`.
4. **Memory release (`take_large_checking_release`, `release_checking_memory`):**
   - `take_large_checking_release_coupled`: frames every coupled field and preserves
     `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`.
   - `trim_decoded_pages_in_memory`: exact identity (`=`) on in-memory arenas/maps (`flat = none`),
     requiring zero `Pages.trim` assumption.
   - `release_checking_memory_coupled`: proves exact refusal when poisoned or with pending/queued
     work, and on `.Ok ()` clears ONLY `inp.stores` (leaving `inp.checks` untouched), preserving
     `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`.
5. **Structural fingerprints (`fingerprint_of`, `forget_fingerprints`):**
   - `fingerprint_of_coupled`: frames every field except `fingerprints` on BOTH `.Ok` and `.Err`,
     preserving `FingerprintsValidFor`, `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`,
     and `EnvJournaled`.
   - `forget_fingerprints_coupled`: resets `fingerprints` to default and preserves all invariants.
6. **View metadata & display/routing framing:**
   - `name_native_module_coupled`, `base_modules_coupled`, `base_owner_coupled` (proving
     `declaration_identity` invariance for base ordinals `< views.base`),
   - `display_name_coupled` and `declaration_name_coupled` (preserving `NameTablesOK`, `EnvOK`,
     `EnvJournaled`, `FingerprintsValidFor`, `M4InputCoupled`, and `WorldAgreesC`).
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

/-! ### 1. `M4Target`, `FingerprintsValidFor`, View Coherence, and `M4InputCoupled` -/

/-- Pure logical target data paired with a Rust `parse.Input` across M4 operations.
Extends `M1Target` with the permanent `isRoot` flag (no `Prop`-valued fields). -/
structure M4Target where
  base : M1Target
  isRoot : Bool

/-- Initial M4 logical target for `parse.Input.new` (`isRoot = false`). -/
def M4Target.init (K₀ : U32 → Prop) : M4Target where
  base := M1Target.init K₀
  isRoot := false

/-- Initial M4 logical target for `parse.Input.new_root` (`isRoot = true`). -/
def M4Target.initRoot (K₀ : U32 → Prop) : M4Target where
  base := M1Target.init K₀
  isRoot := true

/-- Lift an `M1Target` to an `M4Target` with an explicit root flag. -/
def M4Target.ofM1 (T : M1Target) (isRoot : Bool) : M4Target where
  base := T
  isRoot := isRoot

/-- Materialize the `LogicalWorld` of `T : M4Target` against `inp`'s live arenas. -/
noncomputable abbrev M4Target.toLogicalWorld (T : M4Target) (inp : parse.Input) (hE : EnvWF T.base.E) :
    LogicalWorld :=
  T.base.toLogicalWorld inp hE

/-- Materialize the `CheckedWorld` of `T : M4Target` pinned to `inp.context`. -/
noncomputable abbrev M4Target.toCheckedWorld (T : M4Target) (inp : parse.Input) (hE : EnvWF T.base.E) :
    CheckedWorld :=
  T.base.toCheckedWorld inp hE

/-- Structural fingerprint agreement: `inp₂` extends `inp₁`'s term/level/name/name-key arenas
and preserves every defined `declaration_identity` in `inp₁`. -/
def FingerprintsAgree (inp₁ inp₂ : parse.Input) : Prop :=
  ArenaExtends inp₁.t.scope.nodes inp₂.t.scope.nodes ∧
  ArenaExtends inp₁.t.u.levels inp₂.t.u.levels ∧
  ArenaExtends inp₁.env.names inp₂.env.names ∧
  ArenaExtends inp₁.env.name_keys inp₂.env.name_keys ∧
  ∀ n d, parse.views.Input.declaration_identity inp₁ n = Result.ok (some d) →
    parse.views.Input.declaration_identity inp₂ n = Result.ok (some d)

theorem FingerprintsAgree.refl (inp : parse.Input) : FingerprintsAgree inp inp :=
  ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, fun _ _ h => h⟩

theorem FingerprintsAgree.trans {a b c : parse.Input}
    (h1 : FingerprintsAgree a b) (h2 : FingerprintsAgree b c) : FingerprintsAgree a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
   fun n d hd => h2.2.2.2.2 n d (h1.2.2.2.2 n d hd)⟩

/-- Validity of the memoized `declaration.identical.Fingerprints` cache `f` with respect to `inp`:
`f` was built from `Fingerprints.default` by `Fingerprints.expr` steps over states agreeing
with `inp` on arenas and declaration identities. -/
inductive FingerprintsValidFor : parse.Input → declaration.identical.Fingerprints → Prop where
  | empty {inp : parse.Input} {f : declaration.identical.Fingerprints}
      (hdef : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = Result.ok f) :
      FingerprintsValidFor inp f
  | step_expr {inp inp₀ : parse.Input} {f f' : declaration.identical.Fingerprints}
      {e : U32} {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
      (hf : FingerprintsValidFor inp f)
      (hexpr : declaration.identical.Fingerprints.expr f inp₀ e = Result.ok (r, f'))
      (hagree : FingerprintsAgree inp₀ inp) :
      FingerprintsValidFor inp f'
  | mono {inp₁ inp₂ : parse.Input} {f : declaration.identical.Fingerprints}
      (hf : FingerprintsValidFor inp₁ f)
      (hagree : FingerprintsAgree inp₁ inp₂) :
      FingerprintsValidFor inp₂ f

/-- Per-row environment well-formedness (plain `Prop` conjunction, no `structure`),
capturing the exact row-local obligations of `EnvOK` so masked partial definitions
can be restored into `env.decls` while preserving `EnvOK`. -/
def DeclRowOK (t : term.Terms) (ev : env.Environment) (d : env.Decl) : Prop :=
  TermClosed t d.ty ∧
  (∀ val hints, d.kind = .Definition val hints → TermClosed t val) ∧
  (∀ np ni nm nmin rules k ind r,
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val → TermClosed t r.rhs) ∧
  (∀ np ni ctors rec refl nst all res idx,
    d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < arenaLen t.u.levels) ∧
  (∀ parent cparams fields,
    d.kind = .Constructor parent cparams fields → fields.val ≤ 2 ^ 32) ∧
  (∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
    d.unsafe_ = false ∧ d.«partial» = false) ∧
  d.name.val < arenaLen ev.names ∧
  (∀ q, d.kind = .Quot q → ∃ x, StdModel.strOfString q = Result.ok x)

theorem DeclRowOK.ofEnvOK {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) {n : U32} {d : env.Decl}
    (hr : rows n = some d) : DeclRowOK t ev d := by
  have hdn : d.name = n := hE.table.names n d hr
  refine ⟨hE.tyClosed n d hr, fun v h hk => hE.valueClosed n d v h hr hk,
    fun np ni nm nmin rules k ind r hk hmem => hE.rhsClosed n d np ni nm nmin rules k ind r hr hk hmem,
    fun np ni ctors rec refl nst all res idx hk => hE.resLevel n d np ni ctors rec refl nst all res idx hr hk,
    fun parent cparams fields hk => hE.ctorFields n d parent cparams fields hr hk,
    fun text hc ht => hE.reservedSafe n d text hr (by rw [← hdn]; exact hc) ht,
    by rw [hdn]; exact hE.rowsNamed n d hr,
    fun q hk => hE.quotKind n d q hr hk⟩

theorem DeclRowOK.mono {t t' : term.Terms} {ev ev' : env.Environment} {d : env.Decl}
    (h : DeclRowOK t ev d)
    (hxN : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hLenL : arenaLen t.u.levels ≤ arenaLen t'.u.levels)
    (hxNm : ArenaExtends ev.names ev'.names)
    (hwf : InMemoryArenaWF ev.names) (hwf' : InMemoryArenaWF ev'.names) :
    DeclRowOK t' ev' d := by
  obtain ⟨hty, hval, hrhs, hres, hctor, hresSafe, hlt, hquot⟩ := h
  have hTc : ∀ {e}, TermClosed t e → TermClosed t' e := fun h => termClosed_mono h hxN
  have hlt' : d.name.val < arenaLen ev'.names := by
    obtain ⟨s, hs⟩ := arenaCell_of_lt hwf hlt
    exact arenaCell_some_lt hwf' (hxNm d.name.val s hs)
  refine ⟨hTc hty, fun v hi hk => hTc (hval v hi hk),
    fun np ni nm nmin rules k ind r hk hm => hTc (hrhs np ni nm nmin rules k ind r hk hm),
    fun np ni ctors rec refl nst all res idx hk => Nat.lt_of_lt_of_le (hres np ni ctors rec refl nst all res idx hk) hLenL,
    hctor, fun text hc ht => ?_, hlt', hquot⟩
  obtain ⟨s, hs⟩ := arenaCell_of_lt hwf hlt
  have hs' := hxNm d.name.val s hs
  rw [hc] at hs'
  cases Option.some.inj hs'
  exact hresSafe text hs ht

/-- Partial-axiom mask coherence: every saved declaration in `inp.views.partial_definitions`
is a well-formed partial declaration whose current masked row in `rows` is marked `unsafe_ = true`
(so neither presentation is safe or holds a coordinate in `T.base.B`), and no masks remain
active outside a module view (`views.current = none`). -/
def PartialMaskCoherent (inp : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  (inp.views.current = none → inp.views.partial_definitions.val = []) ∧
  ∀ orig ∈ inp.views.partial_definitions.val,
    orig.«partial» = true ∧
    DeclRowOK inp.t inp.env orig ∧
    ∃ masked, rows orig.name = some masked ∧ masked.name = orig.name ∧ masked.unsafe_ = true

/-- Local-view routing coherence: outside an active module view (`views.current = none`),
`views.local` is empty (`len = 0`). -/
def ViewRoutingCoherent (inp : parse.Input) : Prop :=
  inp.views.current = none →
    storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize

/-- **M4 View-Parameterized Input-to-Metalean Coupling (`ideas/m4-entry-points-and-footprint.md` §2.1):**
generalizes `M1InputCoupled` by:
- tracking `inp.root = T.isRoot`,
- allowing active module views (`inp.views.current = some _`) and poisoned transactions
  (`inp.transaction_failed = true`, e.g. `enter_module`),
- requiring `PartialMaskCoherent` on `inp.views.partial_definitions`,
- requiring `ViewRoutingCoherent` on `inp.views.local`, and
- requiring `FingerprintsValidFor inp inp.fingerprints` on the structural fingerprint memo cache. -/
def M4InputCoupled (inp : parse.Input) (T : M4Target) : Prop :=
  ∃ rows : U32 → Option env.Decl,
    inp.root = T.isRoot ∧
    StoreOK inp.t.u.levels inp.t.scope ∧
    LevelArenaWF inp.t.u.levels ∧
    InstOK inp.t ∧
    NameTablesOK inp.env ∧
    EnvOK inp.t inp.env inp.context rows ∧
    inp.context.live = false ∧
    inp.context.generation.val ≤ inp.generations.val ∧
    KnownOK inp.env inp.context inp.context.known ∧
    PartialMaskCoherent inp rows ∧
    ViewRoutingCoherent inp ∧
    FingerprintsValidFor inp inp.fingerprints ∧
    inp.pending_batch = none ∧
    (∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) ∧
    (∀ W' ev', StoreInv W' Ghost.init inp.checks ev') ∧
    (∀ job ∈ inp.jobs.val,
      job.decl.unsafe_ = false ∧ job.decl.«partial» = false ∧
      rows job.decl.name = some job.decl ∧
      job.context.live = false ∧
      job.context.generation.val ≤ inp.generations.val ∧
      (job.context.generation = inp.context.generation → job.context = inp.context) ∧
      KnownOK inp.env job.context job.context.known ∧
      EnvOK inp.t inp.env job.context rows) ∧
    (∀ j1 ∈ inp.jobs.val, ∀ j2 ∈ inp.jobs.val,
      j1.context.generation = j2.context.generation → j1.context = j2.context) ∧
    (∀ n d, rows n = some d → d.unsafe_ = false → d.«partial» = false →
      (∃ occ, T.base.B.resolve n = some occ) ∨ (∃ job ∈ inp.jobs.val, job.decl.name = n))

/-- Restricting `M4InputCoupled` to no active view and unpoisoned state yields `M1InputCoupled`. -/
theorem M4InputCoupled.toM1 {inp : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T)
    (hNoMod : inp.views.current = none)
    (hNotFail : inp.transaction_failed = false) :
    M1InputCoupled inp T.base := by
  obtain ⟨rows, _, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, _, hVrc, _,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  exact ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hNoMod, hVrc hNoMod,
    hNotFail, hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩

/-- Lifting `M1InputCoupled` to `M4InputCoupled` when `partial_definitions` is empty and
`fingerprints` is valid. -/
theorem M4InputCoupled.ofM1 {inp : parse.Input} {T₁ : M1Target}
    (hC : M1InputCoupled inp T₁)
    (hNoPart : inp.views.partial_definitions.val = [])
    (hFp : FingerprintsValidFor inp inp.fingerprints) :
    M4InputCoupled inp (M4Target.ofM1 T₁ inp.root) := by
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hNoMod, hLoc0,
    _, hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  refine ⟨rows, rfl, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK,
    ⟨fun _ => hNoPart, fun orig hmem => by rw [hNoPart] at hmem; cases hmem⟩,
    fun _ => hLoc0, hFp, hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩

/-- **Settled safe declaration coverage under `M4InputCoupled`:** whenever `inp.jobs.val = []`,
every safe declaration stored in `inp.env` resolves in `T.base.B.resolve`. -/
theorem M4InputCoupled.settled_coverage {inp : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T) (hEmpty : inp.jobs.val = [])
    {n : U32} {d : env.Decl}
    (hGet : env.Environment.get inp.env n = Result.ok (.Ok d))
    (hUns : d.unsafe_ = false) (hPart : d.«partial» = false) :
    ∃ occ, T.base.B.resolve n = some occ := by
  obtain ⟨rows, _, _, _, _, _, hE, _, _, _, _, _, _, _, _, _, _, _, hCov⟩ := hC
  have hrow : rows n = some d := (env_get_rows hE.table n d).mp hGet
  rcases hCov n d hrow hUns hPart with hRes | ⟨job, hmem, _⟩
  · exact hRes
  · rw [hEmpty] at hmem; cases hmem

/-- `declaration_identity` depends only on `env.decls` and `views.{declaration_rows, owner, base, identities}`. -/
theorem declaration_identity_congr {a b : parse.Input} (n : U32)
    (hd : a.env.decls = b.env.decls)
    (hdr : a.views.declaration_rows = b.views.declaration_rows)
    (how : a.views.owner = b.views.owner)
    (hba : a.views.base = b.views.base)
    (hid : a.views.identities = b.views.identities) :
    parse.views.Input.declaration_identity a n = parse.views.Input.declaration_identity b n := by
  unfold parse.views.Input.declaration_identity env.Environment.impl.decls
  rw [hd, hdr, how, hba, hid]

/-- Convenience helper: a `parse.Input` change that preserves `t`, `env`, `context`, `generations`,
`pending_batch`, `stores`, `checks`, `jobs`, `root`, `views.{current, local, partial_definitions}`,
and `FingerprintsValidFor` preserves `M4InputCoupled` and `WorldAgreesC`. -/
theorem m4_coupled_reframe {inp inp' : parse.Input} {T : M4Target}
    (hC : M4InputCoupled inp T)
    (hroot : inp'.root = inp.root)
    (ht : inp'.t = inp.t) (hev : inp'.env = inp.env)
    (hctx : inp'.context = inp.context) (hgen : inp'.generations = inp.generations)
    (hcur : inp'.views.current = inp.views.current)
    (hloc : inp'.views.«local» = inp.views.«local»)
    (hpdef : inp'.views.partial_definitions = inp.views.partial_definitions)
    (hfp : FingerprintsValidFor inp inp.fingerprints → FingerprintsValidFor inp' inp'.fingerprints)
    (hpb : inp'.pending_batch = inp.pending_batch)
    (hst : inp'.stores = inp.stores) (hchk : inp'.checks = inp.checks)
    (hjb : inp'.jobs = inp.jobs) :
    M4InputCoupled inp' T := by
  obtain ⟨rows, hrt, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hPmc, hVrc, hFp0,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  refine ⟨rows, hroot.trans hrt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfp hFp0,
    hpb.trans hNoPb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; exact hok
  · rw [ht]; exact hlw
  · rw [ht]; exact hinst
  · rw [hev]; exact hnt
  · rw [ht, hev, hctx]; exact hE
  · rw [hctx]; exact hlive
  · rw [hctx, hgen]; exact hgenLe
  · rw [hev, hctx]; exact hknOK
  · exact ⟨fun h => by rw [hpdef]; exact hPmc.1 (hcur ▸ h),
           fun orig hmem => by rw [hpdef] at hmem; rw [ht, hev]; exact hPmc.2 orig hmem⟩
  · intro h; rw [hloc]; exact hVrc (hcur ▸ h)
  · intro s hs
    rw [hst] at hs
    rcases hStores s hs with hNone | ⟨ctx, G, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · exact Or.inl hNone
    · refine Or.inr ⟨ctx, G, h1, h2, by rw [hgen]; exact h3,
        by rw [hctx]; exact h4, by rw [hjb]; exact h5,
        by rw [hev]; exact h6, by rw [ht, hev]; exact h7,
        by rw [ht, hev]; exact h8, h9⟩
  · rw [hchk]; exact hChkInv
  · intro job hj
    rw [hjb] at hj
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
    exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
      by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩
  · rw [hjb]; exact hJobsUniq
  · intro n d hr hu hp; rw [hjb]; exact hCov n d hr hu hp

/-- `WorldAgreesC` reframing when `t`, `env`, and `context` are unchanged. -/
theorem worldAgreesC_reframe_same {inp inp' : parse.Input} {T : M4Target} {hE : EnvWF T.base.E}
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE))
    (ht : inp'.t = inp.t) (hev : inp'.env = inp.env) (hctx : inp'.context = inp.context) :
    WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE) := by
  simpa [M4Target.toLogicalWorld, M1Target.toLogicalWorld, ht, hev, hctx] using hWA

/-! ### 2. `parse.Input.new_root`, `into_root`, `is_root`, and Publication/Read Refusal -/

/-- `parse.Input.into_root` flips `root := true` and preserves every other field, `M4InputCoupled`
(updating `isRoot := true`), `WorldAgreesC`, and `EnvJournaled`. -/
theorem input_into_root_sound {inp inp' : parse.Input} {T : M4Target}
    (h : parse.Input.into_root inp = Result.ok inp') :
    inp' = { inp with root := true } ∧
    (M4InputCoupled inp T → M4InputCoupled inp' { T with isRoot := true }) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        ({ T with isRoot := true }.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold parse.Input.into_root at h
  cases Result.ok_injective h
  have hFpa : FingerprintsAgree inp { inp with root := true } := by
    refine ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
      fun n d hd => ?_⟩
    rw [declaration_identity_congr n rfl rfl rfl rfl rfl]
    exact hd
  refine ⟨rfl, fun hC => ?_, fun hWA => hWA, fun _ hj => hj⟩
  obtain ⟨rows, _, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hPmc, hVrc, hFp0,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  exact ⟨rows, rfl, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hPmc, hVrc,
    hFp0.mono hFpa, hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩

/-- `parse.Input.is_root` returns `inp.root` without mutating `inp`. -/
theorem input_is_root_spec (inp : parse.Input) :
    parse.Input.is_root inp = Result.ok inp.root := rfl

/-- `parse.Input.new` produces empty `partial_definitions`, `root = false`, and valid default
`fingerprints`, yielding `M4InputCoupled inp (M4Target.init K)`. -/
theorem input_new_m4_coupled
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.root = false ∧
    inp.views.partial_definitions.val = [] ∧
    FingerprintsValidFor inp inp.fingerprints ∧
    M4InputCoupled inp (M4Target.init K) ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known)
      (M4Target.init K).base.g (M4Target.init K).base.K
      ((M4Target.init K).toLogicalWorld inp Metalean.Checker.Value.punitEnv_wf) := by
  have hS := input_new_entry_sound (K := K) hnew hkn
  have hMeta : inp.root = false ∧ inp.views.partial_definitions.val = [] ∧
      FingerprintsValidFor inp inp.fingerprints := by
    unfold parse.Input.new at hnew
    obtain ⟨t, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨e, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨im, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨im1, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨dg, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨s, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨c, _, hnew⟩ := bind_eq_ok hnew
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hnew
    obtain ⟨hm, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨hm1, _, hnew⟩ := bind_eq_ok hnew
    obtain ⟨mv, hmv, hnew⟩ := bind_eq_ok hnew
    obtain ⟨f, hf, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    have hpd : mv.partial_definitions.val = [] := by
      unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at hmv
      iterate 14 obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
      obtain ⟨v2, hv2, hmv⟩ := bind_eq_ok hmv
      obtain ⟨_, _, hmv⟩ := bind_eq_ok hmv
      cases Result.ok_injective hmv
      unfold alloc.vec.Vec.Insts.CoreDefaultDefault.default at hv2
      cases Result.ok_injective hv2
      rfl
    exact ⟨rfl, hpd, FingerprintsValidFor.empty hf⟩
  obtain ⟨hroot, hpd, hfp⟩ := hMeta
  obtain ⟨hjobs, _, hpb, hstores, _, _, hcur, hloc, hlive, hgen, hcgen,
    hok, hlw, hinst, hE, _, hknOK, hnt, hchk, hWA, hnd, hsl, _⟩ := hS
  have hC : M4InputCoupled inp (M4Target.init K) := by
    refine ⟨fun _ => none, hroot, hok, hlw, hinst, hnt, hE, hlive,
      (by rw [hcgen, hgen]), hknOK,
      ⟨fun _ => hpd, fun orig hm => by rw [hpd] at hm; cases hm⟩,
      fun _ => hloc, hfp, hpb,
      (fun s hs => by rw [hstores] at hs; cases hs),
      hchk,
      (fun job hj => by rw [hjobs] at hj; cases hj),
      (fun j1 hj1 => by rw [hjobs] at hj1; cases hj1),
      (fun n d hr => by cases hr)⟩
  have hknEq : kn = inp.context.known := by
    have hknCtx : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
      unfold nbe.Known.new synthetic.known
      simp only [hlive, Bool.false_eq_true, ↓reduceIte]
    exact Result.ok_injective (hkn.symm.trans hknCtx)
  refine ⟨hroot, hpd, hfp, hC, ?_⟩
  rw [← hknEq]
  have hL : (M4Target.init K).toLogicalWorld inp Metalean.Checker.Value.punitEnv_wf =
      initLogicalWorld inputNewSrcLevels := by
    unfold M4Target.toLogicalWorld M1Target.toLogicalWorld M4Target.init M1Target.init
      initLogicalWorld
    rw [← hnd, ← hsl]
    rfl
  rw [hL]
  exact hWA

/-- **Headline Theorem (`parse.Input.new_root` Entry-Point Soundness):**
`parse.Input.new_root threads = Result.ok inp` produces a drained root input (`inp.root = true`)
coupled to `M4Target.initRoot K` with `WorldAgreesC` and `ForallEnv (StepOK Entry.SetSupported)`. -/
theorem input_new_root_sound
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} {kn : nbe.Known} {K : U32 → Prop}
    (hnew : parse.Input.new_root threads = Result.ok inp)
    (hkn : nbe.Known.new inp.env inp.context = Result.ok kn) :
    inp.root = true ∧
    inp.jobs.val = [] ∧
    inp.pending.val = [] ∧
    inp.transaction = none ∧
    inp.transaction_failed = false ∧
    inp.views.current = none ∧
    M4InputCoupled inp (M4Target.initRoot K) ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known)
      (M4Target.initRoot K).base.g (M4Target.initRoot K).base.K
      ((M4Target.initRoot K).toLogicalWorld inp Metalean.Checker.Value.punitEnv_wf) ∧
    Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
      (Env.Prefix.refl : (M4Target.initRoot K).base.E.as ⟶ (M4Target.initRoot K).base.E.as) := by
  unfold parse.Input.new_root at hnew
  obtain ⟨inp0, h0, hinto⟩ := bind_eq_ok hnew
  obtain ⟨heq, hCmap, hWAmap, _⟩ := input_into_root_sound (T := M4Target.init K) hinto
  have hkn0 : nbe.Known.new inp0.env inp0.context = Result.ok kn := by
    rw [heq] at hkn; exact hkn
  have hS0 := input_new_entry_sound (K := K) h0 hkn0
  have hM0 := input_new_m4_coupled (K := K) h0 hkn0
  refine ⟨by rw [heq], by rw [heq]; exact hS0.1, by rw [heq]; exact hS0.2.1,
    by rw [heq]; exact hS0.2.2.2.2.2.1, by rw [heq]; exact hS0.2.2.2.2.1,
    by rw [heq]; exact hS0.2.2.2.2.2.2.1,
    hCmap hM0.2.2.2.1, hWAmap hM0.2.2.2.2, .refl⟩

/-- Root inputs refuse publication (`ensure_publishes` never returns `.Ok`). -/
theorem ensure_publishes_root_err {inp : parse.Input} (hroot : inp.root = true)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.ensure_publishes inp = Result.ok r) :
    ∃ e, r = .Err e := by
  unfold parse.Input.ensure_publishes at h
  rw [hroot] at h
  simp only [↓reduceIte] at h
  obtain ⟨e, _, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

/-- Non-root inputs pass `ensure_publishes` with `.Ok ()`. -/
theorem ensure_publishes_nonroot_ok {inp : parse.Input} (hroot : inp.root = false) :
    parse.Input.ensure_publishes inp = Result.ok (.Ok ()) := by
  unfold parse.Input.ensure_publishes
  simp [hroot]

/-- Root inputs refuse export reading (`ensure_reads` never returns `.Ok`). -/
theorem ensure_reads_root_err {inp : parse.Input} (hroot : inp.root = true)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.ensure_reads inp = Result.ok r) :
    ∃ e, r = .Err e := by
  unfold parse.Input.ensure_reads at h
  rw [hroot] at h
  simp only [↓reduceIte] at h
  obtain ⟨e, _, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

/-- Non-root inputs pass `ensure_reads` with `.Ok ()`. -/
theorem ensure_reads_nonroot_ok {inp : parse.Input} (hroot : inp.root = false) :
    parse.Input.ensure_reads inp = Result.ok (.Ok ()) := by
  unfold parse.Input.ensure_reads
  simp [hroot]

/-! ### 3. Pure Physical & View Inspections -/

/-- `parse.Input.get_decl` is pure and reads the exact row in `rows`. -/
theorem get_decl_spec {inp : parse.Input} {rows : U32 → Option env.Decl}
    (hRows : EnvRows inp.env rows) (n : U32) (d : env.Decl) :
    parse.Input.get_decl inp n = Result.ok (.Ok d) ↔ rows n = some d :=
  env_get_rows hRows n d

/-- `parse.Input.name_key` is pure and equals `env.Environment.name_key inp.env n`. -/
theorem name_key_spec (inp : parse.Input) (n : U32) :
    parse.Input.name_key inp n = env.Environment.name_key inp.env n := rfl

private theorem arena_index_cell {α : Type} {a : verified_arena.Arena α} {i : U32} {v : α}
    (hwf : InMemoryArenaWF a)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a (UScalar.cast .Usize i) = Result.ok v) :
    arenaCell a i.val = some v := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at h
  have htry := arena_try_get_eq_append (UScalar.cast .Usize i) hwf
  unfold verified_arena.Arena.try_get at htry
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at htry h
  rw [htry, bind_ok] at h
  cases hcell : (a.base.values.val ++ a.tail.val)[(UScalar.cast .Usize i).val]? with
  | none =>
    rw [hcell] at h
    simp [core.option.Option.expect] at h
  | some x =>
    rw [hcell] at h
    cases Result.ok_injective h
    rw [arenaCell_eq_append hwf]
    have hi : (UScalar.cast .Usize i).val = i.val := by
      have hb := i.hBounds
      simp only [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by
        rcases System.Platform.numBits_eq with h32 | h64
        · simp_all
        · simp_all; omega)
    simpa [hi] using hcell

/-- `parse.Input.name_text` is pure and returns the exact cell in `inp.env.names`. -/
theorem name_text_spec {inp : parse.Input} {n : U32} {s : Str}
    (hwf : InMemoryArenaWF inp.env.names)
    (h : parse.Input.name_text inp n = Result.ok s) :
    arenaCell inp.env.names n.val = some s := by
  unfold parse.Input.name_text env.Environment.impl.names at h
  simp only [lift, bind_ok] at h
  obtain ⟨a1, hidx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact arena_index_cell hwf hidx

/-- `parse.Input.name_count` is pure and returns `arenaLen inp.env.names`. -/
theorem name_count_spec {inp : parse.Input} {k : Usize}
    (h : parse.Input.name_count inp = Result.ok k) :
    k.val = arenaLen inp.env.names := by
  unfold parse.Input.name_count env.Environment.impl.names at h
  simp only [bind_ok] at h
  exact Leap.Refinement.Terms.arena_len_spec h

/-- `parse.Input.get_level` is pure and returns the exact cell in `inp.t.u.levels`. -/
theorem get_level_spec {inp : parse.Input} {l : U32} {u : level_ast.Univ}
    (hwf : InMemoryArenaWF inp.t.u.levels)
    (h : parse.Input.get_level inp l = Result.ok u) :
    arenaCell inp.t.u.levels l.val = some u := by
  unfold parse.Input.get_level at h
  simp only [lift, bind_ok] at h
  exact arena_index_cell hwf h

/-- `parse.Input.get_node` is pure and returns the exact cell in `inp.t.scope.nodes`. -/
theorem get_node_spec {inp : parse.Input} {e : U32} {nd : expr_ast.Node}
    (hwf : InMemoryArenaWF inp.t.scope.nodes)
    (h : parse.Input.get_node inp e = Result.ok nd) :
    arenaCell inp.t.scope.nodes e.val = some nd := by
  unfold parse.Input.get_node term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  simp only [lift, bind_ok] at h
  exact arena_index_cell hwf h

/-- `parse.Input.impl.count` is pure and returns `inp.count`. -/
theorem count_spec (inp : parse.Input) :
    parse.Input.impl.count inp = Result.ok inp.count := rfl

/-- `parse.views.Input.view_generation` is pure and returns `inp.views.generation`. -/
theorem view_generation_spec (inp : parse.Input) :
    parse.views.Input.view_generation inp = Result.ok inp.views.generation := rfl

/-- When `views.local` is empty, `visible_constant` is the identity function. -/
theorem visible_constant_empty_local {inp : parse.Input} (n : U32)
    (hLoc0 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.«local» = Result.ok 0#usize) :
    parse.views.Input.visible_constant inp n = Result.ok n := by
  unfold parse.views.Input.visible_constant
  simp [hLoc0]

/-- When `views.current = none`, `ModuleViews.visible` returns `true` for every name. -/
theorem moduleViews_visible_none {mv : parse.views.ModuleViews}
    (hcur : mv.current = none) (n : U32) :
    parse.views.ModuleViews.visible mv n = Result.ok true := by
  unfold parse.views.ModuleViews.visible
  rw [hcur]

/-! ### 4. Memory Release (`take_large_checking_release` & `release_checking_memory`) -/

/-- `parse.Input.take_large_checking_release` reads and clears only `large_checking_release`,
preserving `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem take_large_checking_release_coupled {inp inp' : parse.Input} {b : Bool} {T : M4Target}
    (h : parse.Input.take_large_checking_release inp = Result.ok (b, inp')) :
    b = inp.large_checking_release ∧
    inp' = { inp with large_checking_release := false } ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold parse.Input.take_large_checking_release core.mem.take Bool.Insts.CoreDefaultDefault at h
  simp only [core.default.DefaultBool.default, bind_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hFpa : FingerprintsAgree inp { inp with large_checking_release := false } := by
    refine ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
      fun n d hd => ?_⟩
    rw [declaration_identity_congr n rfl rfl rfl rfl rfl]
    exact hd
  refine ⟨rfl, rfl,
    fun hC => m4_coupled_reframe hC rfl rfl rfl rfl rfl rfl rfl rfl
      (fun hf => hf.mono hFpa) rfl rfl rfl rfl,
    fun hC1 => hC1,
    fun hWA => hWA,
    fun _ hj => hj⟩

/-! #### `parse.pages.trim_decoded_pages` on in-memory bases (`flat = none`) -/

private theorem arc_pages_mut_none {C Record : Type}
    (inst : storage.PageCache C Record)
    (hArcGetMut : ∀ {T : Type} (x : alloc.sync.Arc T)
      (o : Option T) (back : Option T → alloc.sync.Arc T),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ v, o = some v → v = x ∧ ∀ v', back (some v') = v'))
    {x : alloc.sync.Arc C} {o : Option (storage.packed.Pages Record)}
    {back : Option (storage.packed.Pages Record) → alloc.sync.Arc C}
    (hpm : inst.pages_mut x = Result.ok (none, fun _ => x))
    (h : alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut inst x = Result.ok (o, back)) :
    o = none ∧ back none = x := by
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut at h
  obtain ⟨⟨o0, gm⟩, hgm, h⟩ := bind_eq_ok h
  have hlaw := hArcGetMut x o0 gm hgm
  cases o0 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, hlaw.1 rfl⟩
  | some v =>
    obtain ⟨hv, hback⟩ := hlaw.2 v rfl
    subst v
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    rw [hpm, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, hback x⟩

private theorem base_pages_mut_none {T : Type} {b : storage.Base T} (hf : b.flat = none) :
    storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut b = Result.ok (none, fun _ => b) := by
  unfold storage.Base.Insts.Leap_kernelStoragePageCache.pages_mut
  rw [hf]

private theorem map_pages_mut_none {K V : Type} {m : storage.Map K V} (hf : m.flat = none) :
    storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut m = Result.ok (none, fun _ => m) := by
  unfold storage.Map.Insts.Leap_kernelStoragePageCachePair.pages_mut
  rw [hf]

private theorem visit_arena_unpacked {T : Type}
    (hArcGetMut : ∀ {A : Type} (x : alloc.sync.Arc A)
      (o : Option A) (back : Option A → alloc.sync.Arc A),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ v, o = some v → v = x ∧ ∀ v', back (some v') = v'))
    {b b' : parse.pages.Budget} {a a' : verified_arena.Arena T}
    (hf : a.base.flat = none)
    (h : parse.pages.Budget.visit (verified_arena.Arena.Insts.Leap_kernelStoragePageCache T) b a =
      Result.ok (b', a')) :
    a' = a := by
  unfold parse.pages.Budget.visit at h
  unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache at h
  dsimp only at h
  unfold verified_arena.Arena.Insts.Leap_kernelStoragePageCache.pages_mut at h
  obtain ⟨⟨o, pb⟩, hpm0, h⟩ := bind_eq_ok h
  obtain ⟨⟨o0, pb0⟩, hpm, hpm0⟩ := bind_eq_ok hpm0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm0)
  obtain ⟨rfl, hback⟩ := arc_pages_mut_none (storage.Base.Insts.Leap_kernelStoragePageCache T)
    hArcGetMut (base_pages_mut_none hf) hpm
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, hback] at h
  split at h
  · obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem visit_interner_unpacked {K V : Type}
    (hArcGetMut : ∀ {A : Type} (x : alloc.sync.Arc A)
      (o : Option A) (back : Option A → alloc.sync.Arc A),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ v, o = some v → v = x ∧ ∀ v', back (some v') = v'))
    {b b' : parse.pages.Budget} {m m' : verified_interner.Interner K V}
    (hf : m.base.flat = none)
    (h : parse.pages.Budget.visit
      (verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair K V) b m =
      Result.ok (b', m')) :
    m' = m := by
  unfold parse.pages.Budget.visit at h
  unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair at h
  dsimp only at h
  unfold verified_interner.Interner.Insts.Leap_kernelStoragePageCachePair.pages_mut at h
  obtain ⟨⟨o, pb⟩, hpm0, h⟩ := bind_eq_ok h
  obtain ⟨⟨o0, pb0⟩, hpm, hpm0⟩ := bind_eq_ok hpm0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpm0)
  obtain ⟨rfl, hback⟩ := arc_pages_mut_none (storage.Map.Insts.Leap_kernelStoragePageCachePair K V)
    hArcGetMut (map_pages_mut_none hf) hpm
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, hback] at h
  split at h
  · obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem visit_map_unpacked {K V : Type}
    {b b' : parse.pages.Budget} {m m' : storage.Map K V}
    (hf : m.flat = none)
    (h : parse.pages.Budget.visit (storage.Map.Insts.Leap_kernelStoragePageCachePair K V) b m =
      Result.ok (b', m')) :
    m' = m := by
  unfold parse.pages.Budget.visit at h
  unfold storage.Map.Insts.Leap_kernelStoragePageCachePair at h
  dsimp only at h
  rw [map_pages_mut_none hf, bind_ok] at h
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at h
  split at h
  · obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem visit_arc_map_unpacked {K V : Type}
    (hArcGetMut : ∀ {A : Type} (x : alloc.sync.Arc A)
      (o : Option A) (back : Option A → alloc.sync.Arc A),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ v, o = some v → v = x ∧ ∀ v', back (some v') = v'))
    {b b' : parse.pages.Budget} {m m' : alloc.sync.Arc (storage.Map K V)}
    (hf : m.flat = none)
    (h : parse.pages.Budget.visit
      (alloc.sync.Arc.Insts.Leap_kernelStoragePageCache
        (storage.Map.Insts.Leap_kernelStoragePageCachePair K V)) b m =
      Result.ok (b', m')) :
    m' = m := by
  unfold parse.pages.Budget.visit at h
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache at h
  dsimp only at h
  obtain ⟨⟨o, pb⟩, hpm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hback⟩ := arc_pages_mut_none (storage.Map.Insts.Leap_kernelStoragePageCachePair K V)
    hArcGetMut (map_pages_mut_none hf) hpm
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok, hback] at h
  split at h
  · obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  · exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- Predicate stating that an input's trimmed arenas and maps have no packed flat backing
(`flat = none`), i.e., in-memory storage. -/
def InputUnpacked (inp : parse.Input) : Prop :=
  inp.t.scope.nodes.base.flat = none ∧
  inp.t.scope.meta.base.flat = none ∧
  inp.t.u.levels.base.flat = none ∧
  inp.t.u.map.base.flat = none ∧
  inp.env.names.base.flat = none ∧
  inp.env.name_keys.base.flat = none ∧
  inp.env.name_map.flat = none ∧
  inp.env.name_intern.flat = none ∧
  inp.env.decls.flat = none

/-- `parse.pages.Budget.visit_input` is the literal identity on any unpacked (`flat = none`) input. -/
theorem visit_input_unpacked
    (hArcGetMut : ∀ {A : Type} (x : alloc.sync.Arc A)
      (o : Option A) (back : Option A → alloc.sync.Arc A),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ v, o = some v → v = x ∧ ∀ v', back (some v') = v'))
    {b b' : parse.pages.Budget} {inp inp' : parse.Input}
    (hu : InputUnpacked inp)
    (h : parse.pages.Budget.visit_input b inp = Result.ok (b', inp')) :
    inp' = inp := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hu
  unfold parse.pages.Budget.visit_input at h
  obtain ⟨⟨b1, a⟩, ha, h⟩ := bind_eq_ok h
  obtain ⟨⟨b2, a1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨⟨b3, a2⟩, ha2, h⟩ := bind_eq_ok h
  obtain ⟨⟨b4, i⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, b5⟩, he, h⟩ := bind_eq_ok h
  have ea := visit_arena_unpacked hArcGetMut h1 ha
  have ea1 := visit_arena_unpacked hArcGetMut h2 ha1
  have ea2 := visit_arena_unpacked hArcGetMut h3 ha2
  have ei := visit_interner_unpacked hArcGetMut h4 hi
  have ee : e = inp.env := by
    unfold env.Environment.trim_pass at he
    obtain ⟨⟨c1, x1⟩, hx1, he⟩ := bind_eq_ok he
    obtain ⟨⟨c2, x2⟩, hx2, he⟩ := bind_eq_ok he
    obtain ⟨⟨c3, x3⟩, hx3, he⟩ := bind_eq_ok he
    obtain ⟨⟨c4, x4⟩, hx4, he⟩ := bind_eq_ok he
    obtain ⟨⟨c5, x5⟩, hx5, he⟩ := bind_eq_ok he
    have ex1 := visit_arena_unpacked hArcGetMut h5 hx1
    have ex2 := visit_arena_unpacked hArcGetMut h6 hx2
    have ex3 := visit_arc_map_unpacked hArcGetMut h7 hx3
    have ex4 := visit_map_unpacked h8 hx4
    have ex5 := visit_arc_map_unpacked hArcGetMut h9 hx5
    cases (Prod.mk.inj (Result.ok_injective he)).1
    subst ex1; subst ex2; subst ex3; subst ex4; subst ex5
    rfl
  cases (Prod.mk.inj (Result.ok_injective h)).2
  subst ea; subst ea1; subst ea2; subst ei; subst ee
  rfl

/-- `parse.pages.trim_decoded_pages` is the literal identity on any unpacked input. -/
theorem trim_decoded_pages_unpacked
    (hArcGetMut : ∀ {A : Type} (x : alloc.sync.Arc A)
      (o : Option A) (back : Option A → alloc.sync.Arc A),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ v, o = some v → v = x ∧ ∀ v', back (some v') = v'))
    {inp inp' : parse.Input} (hu : InputUnpacked inp)
    (h : parse.pages.trim_decoded_pages inp = Result.ok inp') :
    inp' = inp := by
  unfold parse.pages.trim_decoded_pages at h
  obtain ⟨lim, _, h1⟩ := bind_eq_ok h
  unfold parse.pages.trim at h1
  obtain ⟨b0, _, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨b1, i1⟩, hv1, h3⟩ := bind_eq_ok h2
  have hi1 := visit_input_unpacked hArcGetMut hu hv1
  subst hi1
  simp only [Aeneas.Std.uncurry_apply_pair, lift, bind_ok] at h3
  split at h3
  · obtain ⟨⟨_, i2⟩, hv2, h4⟩ := bind_eq_ok h3
    cases Result.ok_injective h4
    exact visit_input_unpacked hArcGetMut hu hv2
  · exact (Result.ok_injective h3).symm

/-- **Headline Theorem (`parse.Input.release_checking_memory` Soundness):**
- On `.Err e` (poisoned input or non-empty `jobs`/`pending`), `inp' = inp`.
- On `.Ok ()`, `inp.jobs.val = []`, `inp.pending.val = []`, `inp.transaction_failed = false`,
  `inp'.stores.val = []` (clearing ONLY `stores`, leaving `inp.checks` untouched!),
  and (for unpacked inputs) `inp' = { inp with stores := alloc.vec.Vec.new nbe.Store }`,
  preserving `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem release_checking_memory_coupled
    (hArcGetMut : ∀ {A : Type} (x : alloc.sync.Arc A)
      (o : Option A) (back : Option A → alloc.sync.Arc A),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ v, o = some v → v = x ∧ ∀ v', back (some v') = v'))
    {inp inp' : parse.Input} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hu : InputUnpacked inp)
    (h : parse.Input.release_checking_memory inp = Result.ok (r, inp')) :
    (∀ e, r = .Err e → inp' = inp) ∧
    (r = .Ok () →
      inp.transaction_failed = false ∧
      inp.jobs.val = [] ∧
      inp.pending.val = [] ∧
      inp' = { inp with stores := alloc.vec.Vec.new nbe.Store } ∧
      inp'.stores.val = [] ∧
      inp'.checks = inp.checks ∧
      (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
      (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
      (∀ {hE : EnvWF T.base.E},
        WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp hE) →
        WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
          (T.toLogicalWorld inp' hE)) ∧
      (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps)) := by
  unfold parse.Input.release_checking_memory at h
  obtain ⟨rdy, hrdy, h⟩ := bind_eq_ok h
  cases rdy with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
  | Ok _ =>
    have htf : inp.transaction_failed = false := by
      unfold parse.transaction.Input.transaction_ready at hrdy
      cases ht : inp.transaction_failed with
      | false => rfl
      | true =>
        rw [ht] at hrdy
        simp only [↓reduceIte] at hrdy
        obtain ⟨_, _, hrdy⟩ := bind_eq_ok hrdy
        cases Result.ok_injective hrdy
    obtain ⟨bj, hbj, h⟩ := bind_eq_ok h
    cases bj with
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
    | true =>
      have hjEmpty : inp.jobs.val = [] := by
        unfold alloc.vec.Vec.is_empty at hbj
        simpa using Result.ok_injective hbj
      obtain ⟨bp, hbp, h⟩ := bind_eq_ok h
      cases bp with
      | false =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨fun _ _ => rfl, fun heq => by cases heq⟩
      | true =>
        have hpEmpty : inp.pending.val = [] := by
          unfold alloc.vec.Vec.is_empty at hbp
          simpa using Result.ok_injective hbp
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hu1 : InputUnpacked { inp with stores := alloc.vec.Vec.new nbe.Store } := hu
        have heq := trim_decoded_pages_unpacked hArcGetMut hu1 hs1
        refine ⟨(fun _ he => by cases he), fun _ => ?_⟩
        subst heq
        have hFpa : FingerprintsAgree inp { inp with stores := alloc.vec.Vec.new nbe.Store } := by
          refine ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
            fun n d hd => ?_⟩
          rw [declaration_identity_congr n rfl rfl rfl rfl rfl]
          exact hd
        refine ⟨htf, hjEmpty, hpEmpty, rfl, rfl, rfl, fun hC => ?_, fun hC1 => ?_,
          fun hWA => hWA, fun _ hj => hj⟩
        · obtain ⟨rows, hrt, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hPmc, hVrc, hFp0,
            hNoPb, _, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
          exact ⟨rows, hrt, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hPmc, hVrc,
            hFp0.mono hFpa, hNoPb, (fun s hs => by cases hs), hChkInv, hJobsInv, hJobsUniq, hCov⟩
        · obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hcur, hloc,
            htf0, hNoPb, _, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
          exact ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hcur, hloc,
            htf0, hNoPb, (fun s hs => by cases hs), hChkInv, hJobsInv, hJobsUniq, hCov⟩

/-! ### 5. `declaration.identical.fingerprint_of` and `forget_fingerprints` -/

/-- **Headline Theorem (`declaration.identical.fingerprint_of` Soundness & Framing):**
On BOTH `.Ok fp` and `.Err e`, `fingerprint_of` mutates ONLY `inp.fingerprints`, preserves
`FingerprintsValidFor`, `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem fingerprint_of_coupled {inp inp' : parse.Input} {e : U32} {T : M4Target}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of inp e = Result.ok (r, inp')) :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧
    (FingerprintsValidFor inp inp.fingerprints → FingerprintsValidFor inp' inp'.fingerprints) ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold declaration.identical.fingerprint_of core.mem.take at h
  obtain ⟨⟨f0, f1⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨fdef, _, htake⟩ := bind_eq_ok htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
  obtain ⟨⟨r1, f2⟩, hexpr, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hAgree : FingerprintsAgree { inp with fingerprints := fdef } { inp with fingerprints := f2 } := by
    refine ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
      fun n d hd => ?_⟩
    rw [declaration_identity_congr n rfl rfl rfl rfl rfl]
    exact hd
  have hAgree0 : FingerprintsAgree inp { inp with fingerprints := f2 } := by
    refine ⟨ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _,
      fun n d hd => ?_⟩
    rw [declaration_identity_congr n rfl rfl rfl rfl rfl]
    exact hd
  have hFpPres : FingerprintsValidFor inp inp.fingerprints →
      FingerprintsValidFor { inp with fingerprints := f2 } f2 := fun hf =>
    FingerprintsValidFor.step_expr (hf.mono hAgree0) hexpr hAgree
  refine ⟨rfl, hFpPres,
    fun hC => m4_coupled_reframe hC rfl rfl rfl rfl rfl rfl rfl rfl hFpPres rfl rfl rfl rfl,
    fun hC1 => hC1,
    fun hWA => hWA,
    fun _ hj => hj⟩

/-- `declaration.identical.Input.forget_fingerprints` resets `fingerprints` to default and
preserves `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem forget_fingerprints_coupled {inp inp' : parse.Input} {T : M4Target}
    (h : declaration.identical.Input.forget_fingerprints inp = Result.ok inp') :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧
    FingerprintsValidFor inp' inp'.fingerprints ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  unfold declaration.identical.Input.forget_fingerprints at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hfv : FingerprintsValidFor { inp with fingerprints := f } f := FingerprintsValidFor.empty hf
  refine ⟨rfl, hfv,
    fun hC => m4_coupled_reframe hC rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => hfv) rfl rfl rfl rfl,
    fun hC1 => hC1,
    fun hWA => hWA,
    fun _ hj => hj⟩

/-! ### 6. View Metadata, `display_name`, and `declaration_name` Framing -/

/-- **Headline Theorem (`parse.views.Input.name_native_module` Framing):**
Only updates `views.{native_modules, native_indices}` on `.Ok ()` (and leaves `inp` unchanged on
`.Err`), preserving `M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem name_native_module_coupled {inp inp' : parse.Input} {module : U32} {nm : Str}
    {T : M4Target} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.name_native_module inp module nm = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
    inp'.views.declaration_rows = inp.views.declaration_rows ∧
    inp'.views.identities = inp.views.identities ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
    inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧ inp'.fingerprints = inp.fingerprints ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  have hFields :
      inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows ∧
      inp'.views.identities = inp.views.identities ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
      inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧ inp'.fingerprints = inp.fingerprints := by
    unfold parse.views.Input.name_native_module at h
    unwind h
    all_goals (obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl)
  obtain ⟨ht, hev, hctx, hgen, hroot, hcur, hloc, hpdef, how, hba, hdr, hid,
    htx, htf, hpb, hst, hchk, hjb, hfp⟩ := hFields
  have hFpa : FingerprintsAgree inp inp' := by
    refine ⟨by rw [ht]; exact ArenaExtends.refl _, by rw [ht]; exact ArenaExtends.refl _,
      by rw [hev]; exact ArenaExtends.refl _, by rw [hev]; exact ArenaExtends.refl _,
      fun n d hd => ?_⟩
    rw [declaration_identity_congr n (by rw [hev]) hdr how hba hid]
    exact hd
  refine ⟨ht, hev, hctx, hgen, hroot, hcur, hloc, hpdef, how, hba, hdr, hid,
    htx, htf, hpb, hst, hchk, hjb, hfp,
    fun hC => m4_coupled_reframe hC hroot ht hev hctx hgen hcur hloc hpdef
      (fun hf => by rw [hfp]; exact hf.mono hFpa) hpb hst hchk hjb,
    fun hC1 => by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwC, hvwL,
        htf0, hpb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
      exact ⟨rows, by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
        by rw [hev]; exact hnt, by rw [ht, hev, hctx]; exact hE,
        by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
        by rw [hev, hctx]; exact hknOK, by rw [hcur]; exact hvwC, by rw [hloc]; exact hvwL,
        by rw [htf]; exact htf0, by rw [hpb]; exact hpb0,
        fun s hs => by
          rw [hst] at hs
          rcases hStores s hs with hN | ⟨ctx, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
          · exact Or.inl hN
          · exact Or.inr ⟨ctx, G, a1, a2, by rw [hgen]; exact a3, by rw [hctx]; exact a4,
              by rw [hjb]; exact a5, by rw [hev]; exact a6, by rw [ht, hev]; exact a7,
              by rw [ht, hev]; exact a8, a9⟩,
        by rw [hchk]; exact hChkInv,
        fun job hj => by
          rw [hjb] at hj
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
          exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
            by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩,
        by rw [hjb]; exact hJobsUniq,
        fun n d hr hu hp => by rw [hjb]; exact hCov n d hr hu hp⟩,
    fun hWA => worldAgreesC_reframe_same hWA ht hev hctx,
    fun _ hj => by rw [hev]; exact hj⟩

/-! #### `parse.views.Input.base_modules` -/

private theorem add_module_loop_frame {imports : Slice U32} {mv : parse.views.ModuleViews}
    {module : U32} :
    ∀ (closure : alloc.vec.Vec U64) (parents : alloc.vec.Vec U32) (i : Usize) res,
      parse.views.ModuleViews.add_module_loop imports mv module closure parents i = Result.ok res →
      (∀ e mv', res = .inl (e, mv') → mv' = mv) ∧
      (∀ mv' c' p', res = .inr (mv', c', p') → mv' = mv) := by
  partial_induct parse.views.ModuleViews.add_module_loop
  intro loop ih closure parents i res h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).2.symm, fun _ _ _ he => by cases he⟩
    | some o1 =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact ih _ _ _ res h
  · cases Result.ok_injective h
    exact ⟨(fun _ _ he => by cases he), fun _ _ _ he => (Prod.mk.inj (Sum.inr.inj he)).1.symm⟩

theorem add_module_views_frame {mv mv' : parse.views.ModuleViews} {module : U32}
    {nm : Str} {imports : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : parse.views.ModuleViews.add_module mv module nm imports = Result.ok (r, mv')) :
    mv'.current = mv.current ∧ mv'.«local» = mv.«local» ∧
    mv'.partial_definitions = mv.partial_definitions ∧ mv'.owner = mv.owner ∧
    mv'.base = mv.base ∧ mv'.declaration_rows = mv.declaration_rows := by
  unfold parse.views.ModuleViews.add_module at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨b1, _, h⟩ := bind_eq_ok h
    cases b1 with
    | true =>
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Ok val =>
        simp only [lift, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h1⟩ := bind_eq_ok h
        have hloop := add_module_loop_frame _ _ _ s hs
        cases s with
        | inl p =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
          rw [hloop.1 p.1 p.2 rfl]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | inr t =>
          rcases t with ⟨mv1, cl2, pa1⟩
          have hmv1 := hloop.2 mv1 cl2 pa1 rfl
          subst hmv1
          iterate 9 obtain ⟨_, _, h1⟩ := bind_eq_ok h1
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem remove_last_module_views_frame {mv mv' : parse.views.ModuleViews} {m : U32}
    (h : parse.views.ModuleViews.remove_last_module mv m = Result.ok mv') :
    mv'.current = mv.current ∧ mv'.«local» = mv.«local» ∧
    mv'.partial_definitions = mv.partial_definitions ∧ mv'.owner = mv.owner ∧
    mv'.base = mv.base ∧ mv'.declaration_rows = mv.declaration_rows := by
  unfold parse.views.ModuleViews.remove_last_module at h
  iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem base_modules_undo_frame :
    ∀ (inp : parse.Input) (k : Usize) (inp' : parse.Input),
      parse.views.Input.base_modules_loop0_loop0 inp k = Result.ok inp' →
      inp' = { inp with views := inp'.views } ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows := by
  partial_induct parse.views.Input.base_modules_loop0_loop0
  intro loop ih inp k inp' h
  dsimp only at h
  split at h
  · obtain ⟨k1, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨mv1, hrm, h⟩ := bind_eq_ok h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := remove_last_module_views_frame hrm
    obtain ⟨heq, g1, g2, g3, g4, g5, g6⟩ := ih { inp with views := mv1 } k1 inp' h
    exact ⟨by rw [heq], g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem base_modules_loop_frame (modules : Slice (String × alloc.vec.Vec U32)) :
    ∀ (inp : parse.Input) (k : Usize) res,
      parse.views.Input.base_modules_loop0 modules inp k = Result.ok res →
      let inp' := match res with | .inl (_, x) => x | .inr x => x
      inp' = { inp with views := inp'.views } ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧ inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows := by
  partial_induct parse.views.Input.base_modules_loop0
  intro loop ih inp k res h
  dsimp only at h
  split at h
  · obtain ⟨⟨nm, imps⟩, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, mv1⟩, hadd, h⟩ := bind_eq_ok h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := add_module_views_frame hadd
    cases r with
    | Ok _ =>
      obtain ⟨k1, _, h⟩ := bind_eq_ok h
      have hrec := ih { inp with views := mv1 } k1 res h
      dsimp only at hrec ⊢
      obtain ⟨heq, g1, g2, g3, g4, g5, g6⟩ := hrec
      exact ⟨by rw [heq], g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
    | Err e =>
      obtain ⟨inp1, hundo, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      dsimp only
      obtain ⟨heq, g1, g2, g3, g4, g5, g6⟩ := base_modules_undo_frame { inp with views := mv1 } k inp1 hundo
      exact ⟨by rw [heq], g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
  · cases Result.ok_injective h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Headline Theorem (`parse.views.Input.base_modules` Framing):**
On `.Ok ()`, registers base modules in `views` and forgets `fingerprints`, preserving
`M4InputCoupled`, `M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`.
(On `.Err`, rolls back inserted base modules; `t`, `env`, `context`, `jobs`, `stores`, `checks`,
`views.{current, local, partial_definitions}`, and `WorldAgreesC` are all unchanged.) -/
theorem base_modules_coupled {inp inp' : parse.Input}
    {modules : Slice (String × alloc.vec.Vec U32)} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.base_modules inp modules = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
    inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
    (r = .Ok () → M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  have hCore :
      inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
      inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧
      (r = .Ok () → FingerprintsValidFor inp' inp'.fingerprints) := by
    unfold parse.views.Input.base_modules at h
    obtain ⟨rdy, _, h⟩ := bind_eq_ok h
    cases rdy with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun he => by cases he⟩
    | Ok _ =>
      obtain ⟨len, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun he => by cases he⟩
      · obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hloop := base_modules_loop_frame modules inp 0#usize s hs
        cases s with
        | inl p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          dsimp only at hloop
          obtain ⟨heq, h1, h2, h3, _, _, _⟩ := hloop
          refine ⟨by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
            h1, h2, h3, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
            fun he => by cases he⟩
        | inr i1 =>
          dsimp only at hloop
          obtain ⟨heq, h1, h2, h3, _, _, _⟩ := hloop
          obtain ⟨self1, hff, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hfeq, hfv, _, _, _, _⟩ := forget_fingerprints_coupled (T := T) hff
          refine ⟨by rw [hfeq, heq], by rw [hfeq, heq], by rw [hfeq, heq], by rw [hfeq, heq],
            by rw [hfeq, heq], by rw [hfeq]; exact h1, by rw [hfeq]; exact h2,
            by rw [hfeq]; exact h3, by rw [hfeq, heq], by rw [hfeq, heq], by rw [hfeq, heq],
            by rw [hfeq, heq], by rw [hfeq, heq], by rw [hfeq, heq], fun _ => hfv⟩
  obtain ⟨ht, hev, hctx, hgen, hroot, hcur, hloc, hpdef, htx, htf, hpb, hst, hchk, hjb, hfpOk⟩ := hCore
  refine ⟨ht, hev, hctx, hgen, hroot, hcur, hloc, hpdef, htx, htf, hpb, hst, hchk, hjb,
    fun hok hC => m4_coupled_reframe hC hroot ht hev hctx hgen hcur hloc hpdef
      (fun _ => hfpOk hok) hpb hst hchk hjb,
    fun hC1 => by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwC, hvwL,
        htf0, hpb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
      exact ⟨rows, by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
        by rw [hev]; exact hnt, by rw [ht, hev, hctx]; exact hE,
        by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
        by rw [hev, hctx]; exact hknOK, by rw [hcur]; exact hvwC, by rw [hloc]; exact hvwL,
        by rw [htf]; exact htf0, by rw [hpb]; exact hpb0,
        fun s hs => by
          rw [hst] at hs
          rcases hStores s hs with hN | ⟨ctx, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
          · exact Or.inl hN
          · exact Or.inr ⟨ctx, G, a1, a2, by rw [hgen]; exact a3, by rw [hctx]; exact a4,
              by rw [hjb]; exact a5, by rw [hev]; exact a6, by rw [ht, hev]; exact a7,
              by rw [ht, hev]; exact a8, a9⟩,
        by rw [hchk]; exact hChkInv,
        fun job hj => by
          rw [hjb] at hj
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
          exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
            by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩,
        by rw [hjb]; exact hJobsUniq,
        fun n d hr hu hp => by rw [hjb]; exact hCov n d hr hu hp⟩,
    fun hWA => worldAgreesC_reframe_same hWA ht hev hctx,
    fun _ hj => by rw [hev]; exact hj⟩

/-! #### `parse.views.Input.base_owner` -/

private theorem lawfulEq_U32 : LawfulEq core.cmp.EqU32 := fun a b => by
  simp [core.cmp.impls.PartialEqU32.eq, liftFun2]

/-- Assigning a base owner ordinal `< views.base` to an unowned name `n` preserves
`declaration_identity` for EVERY name `m` (both `owner = none` and `owner = some o < views.base`
fall through to `Local 0`). -/
private theorem declaration_identity_base_owner_inv {inp : parse.Input} {n o1 : U32}
    {m1 : storage.Map U32 U32}
    (hlt : (UScalar.cast .Usize o1).val < inp.views.base.val)
    (hnone : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      inp.views.owner n = Result.ok none)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 inp.views.owner n o1 = Result.ok m1)
    {inp' : parse.Input}
    (hd : inp'.env.decls = inp.env.decls)
    (hdr : inp'.views.declaration_rows = inp.views.declaration_rows)
    (how : inp'.views.owner = m1)
    (hba : inp'.views.base = inp.views.base)
    (hid : inp'.views.identities = inp.views.identities)
    (q : U32) :
    parse.views.Input.declaration_identity inp' q = parse.views.Input.declaration_identity inp q := by
  have hget := map_get_insert U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash (B := core.borrow.Borrow.Blanket U32) (f := id)
    core.clone.CloneU32 lawfulEq_U32 (fun _ => rfl) lawfulEq_U32 hins q
  unfold parse.views.Input.declaration_identity env.Environment.impl.decls
  rw [hd, hdr, how, hba, hid, hget]
  by_cases hq : q = n
  · subst hq
    simp only [id, ↓reduceIte, hnone]
    congr 1; funext o
    cases o with
    | some _ => rfl
    | none =>
      have hgeFalse : ¬ ((UScalar.cast .Usize o1) >= inp.views.base) := by
        simp only [ge_iff_le, not_le]
        exact hlt
      simp only [lift, bind_ok, hgeFalse, ↓reduceIte]
  · simp [hq]

/-- **Headline Theorem (`parse.views.Input.base_owner` Framing):**
Assigns a base module owner `< views.base`, clears `dependencies`, and sets `context_reset := true`,
leaving `declaration_identity` invariant for EVERY name and preserving `M4InputCoupled`,
`M1InputCoupled`, `WorldAgreesC`, and `EnvJournaled`. -/
theorem base_owner_coupled {inp inp' : parse.Input} {n module : U32} {T : M4Target}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.views.Input.base_owner inp n module = Result.ok (r, inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
    inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
    inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
    inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
    inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧ inp'.fingerprints = inp.fingerprints ∧
    (∀ q, parse.views.Input.declaration_identity inp' q = parse.views.Input.declaration_identity inp q) ∧
    (M4InputCoupled inp T → M4InputCoupled inp' T) ∧
    (M1InputCoupled inp T.base → M1InputCoupled inp' T.base) ∧
    (∀ {hE : EnvWF T.base.E},
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE) →
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE)) ∧
    (∀ snaps, EnvJournaled inp.env snaps → EnvJournaled inp'.env snaps) := by
  have hCore :
      inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧ inp'.root = inp.root ∧
      inp'.views.current = inp.views.current ∧ inp'.views.«local» = inp.views.«local» ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.transaction = inp.transaction ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧
      inp'.checks = inp.checks ∧ inp'.jobs = inp.jobs ∧ inp'.fingerprints = inp.fingerprints ∧
      (∀ q, parse.views.Input.declaration_identity inp' q = parse.views.Input.declaration_identity inp q) := by
    unfold parse.views.Input.base_owner at h
    obtain ⟨rdy, _, h⟩ := bind_eq_ok h
    cases rdy with
    | Err _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    | Ok _ =>
      obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | none =>
        iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      | some o1 =>
        simp only [lift, bind_ok] at h
        split at h
        · rename_i hlt
          obtain ⟨o2, ho2, h2⟩ := bind_eq_ok h
          cases o2 with
          | none =>
            obtain ⟨_, _, h2⟩ := bind_eq_ok h2
            obtain ⟨b, _, h2⟩ := bind_eq_ok h2
            cases b with
            | true =>
              obtain ⟨m1, hins, h2⟩ := bind_eq_ok h2
              obtain ⟨s1, hcd, h2⟩ := bind_eq_ok h2
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              have hs1Eq : s1 = { { inp with views := { inp.views with owner := m1 } } with
                  dep_graph := s1.dep_graph, dependencies := s1.dependencies, string_package := false } := by
                unfold parse.Input.clear_dependencies at hcd
                obtain ⟨_, _, hcd⟩ := bind_eq_ok hcd
                obtain ⟨_, _, hcd⟩ := bind_eq_ok hcd
                cases Result.ok_injective hcd; rfl
              have hdi_q : ∀ q, parse.views.Input.declaration_identity { s1 with context_reset := true } q =
                  parse.views.Input.declaration_identity inp q := fun q =>
                declaration_identity_base_owner_inv hlt ho2 hins
                  (by rw [hs1Eq]) (by rw [hs1Eq]) (by rw [hs1Eq]) (by rw [hs1Eq]) (by rw [hs1Eq]) q
              exact ⟨by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq],
                by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq],
                by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], by rw [hs1Eq], hdi_q⟩
            | false =>
              iterate 7 obtain ⟨_, _, h2⟩ := bind_eq_ok h2
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          | some owner =>
            dsimp only at h2
            split at h2
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
            · iterate 7 obtain ⟨_, _, h2⟩ := bind_eq_ok h2
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        · iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  obtain ⟨ht, hev, hctx, hgen, hroot, hcur, hloc, hpdef, htx, htf, hpb, hst, hchk, hjb, hfp, hdi⟩ := hCore
  have hFpa : FingerprintsAgree inp inp' :=
    ⟨by rw [ht]; exact ArenaExtends.refl _, by rw [ht]; exact ArenaExtends.refl _,
     by rw [hev]; exact ArenaExtends.refl _, by rw [hev]; exact ArenaExtends.refl _,
     fun q d hd => by rw [hdi q]; exact hd⟩
  refine ⟨ht, hev, hctx, hgen, hroot, hcur, hloc, hpdef, htx, htf, hpb, hst, hchk, hjb, hfp, hdi,
    fun hC => m4_coupled_reframe hC hroot ht hev hctx hgen hcur hloc hpdef
      (fun hf => by rw [hfp]; exact hf.mono hFpa) hpb hst hchk hjb,
    fun hC1 => by
      obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwC, hvwL,
        htf0, hpb0, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC1
      exact ⟨rows, by rw [ht]; exact hok, by rw [ht]; exact hlw, by rw [ht]; exact hinst,
        by rw [hev]; exact hnt, by rw [ht, hev, hctx]; exact hE,
        by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
        by rw [hev, hctx]; exact hknOK, by rw [hcur]; exact hvwC, by rw [hloc]; exact hvwL,
        by rw [htf]; exact htf0, by rw [hpb]; exact hpb0,
        fun s hs => by
          rw [hst] at hs
          rcases hStores s hs with hN | ⟨ctx, G, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
          · exact Or.inl hN
          · exact Or.inr ⟨ctx, G, a1, a2, by rw [hgen]; exact a3, by rw [hctx]; exact a4,
              by rw [hjb]; exact a5, by rw [hev]; exact a6, by rw [ht, hev]; exact a7,
              by rw [ht, hev]; exact a8, a9⟩,
        by rw [hchk]; exact hChkInv,
        fun job hj => by
          rw [hjb] at hj
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
          exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
            by rw [hev]; exact a7, by rw [ht, hev]; exact a8⟩,
        by rw [hjb]; exact hJobsUniq,
        fun n d hr hu hp => by rw [hjb]; exact hCov n d hr hu hp⟩,
    fun hWA => worldAgreesC_reframe_same hWA ht hev hctx,
    fun _ hj => by rw [hev]; exact hj⟩

/-! #### Name-interning helper and `display_name` / `declaration_name` framing -/

/-- Helper bundle (plain `Prop` conjunction, no `structure`) summarizing a pure name-interning
evolution from `ev` to `ev'`: declarations unchanged, `NameTablesOK` and `EnvOK` preserved,
`names`/`name_keys` extended, and `EnvJournaled` preserved. -/
def EnvNameInternStep (ev ev' : env.Environment) : Prop :=
  ev'.decls = ev.decls ∧
  (NameTablesOK ev → NameTablesOK ev' ∧ ArenaExtends ev.names ev'.names ∧ ArenaExtends ev.name_keys ev'.name_keys) ∧
  (∀ t ctx rows, EnvOK t ev ctx rows → EnvOK t ev' ctx rows) ∧
  (∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps)

private theorem envNameInternStep_refl (ev : env.Environment) : EnvNameInternStep ev ev :=
  ⟨rfl, fun h => ⟨h, ArenaExtends.refl _, ArenaExtends.refl _⟩, fun _ _ _ h => h, fun _ h => h⟩

private theorem envNameInternStep_trans {a b c : env.Environment}
    (h1 : EnvNameInternStep a b) (h2 : EnvNameInternStep b c) : EnvNameInternStep a c := by
  obtain ⟨d1, nt1, e1, j1⟩ := h1
  obtain ⟨d2, nt2, e2, j2⟩ := h2
  exact ⟨d2.trans d1, fun hnt => by
    obtain ⟨hnt1, xn1, xk1⟩ := nt1 hnt
    obtain ⟨hnt2, xn2, xk2⟩ := nt2 hnt1
    exact ⟨hnt2, xn1.trans xn2, xk1.trans xk2⟩,
    fun t ctx rows hE => e2 t ctx rows (e1 t ctx rows hE),
    fun snaps hj => j2 snaps (j1 snaps hj)⟩

private theorem envNameInternStep_of_str_name {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    EnvNameInternStep ev ev' := by
  obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns h
  exact ⟨hk.1, fun hnt => by
    obtain ⟨hnt', _, _, xk⟩ := str_name_tables hnt h
    exact ⟨hnt', (hkeep hnt.1).2, xk⟩,
    fun _ _ _ hE => hE.intern hk hg hkeep hc,
    fun _ hj => str_name_journaled hj h⟩

private theorem envNameInternStep_of_num_name {ev ev' : env.Environment} {pre n : U32}
    {num : num_bigint.biguint.BigUint}
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    EnvNameInternStep ev ev' := by
  unfold env.Environment.num_name at h
  have hk := intern_name_kept h
  have hg := intern_name_grow h
  have hkeep := intern_name_keep h
  have hc := intern_name_cells h
  exact ⟨hk.1, fun hnt => by
    obtain ⟨hnt', _, _, xk⟩ := intern_name_tables hnt h
    exact ⟨hnt', (hkeep hnt.1).2, xk⟩,
    fun _ _ _ hE => hE.intern hk hg hkeep hc,
    fun _ hj => num_name_journaled hj (by unfold env.Environment.num_name; exact h)⟩

/-- Lift `M4InputCoupled` and `WorldAgreesC` across a pure name-interning step that keeps `t`,
`context`, `generations`, `root`, `views.{current, partial_definitions, owner, base,
declaration_rows, identities}`, `pending_batch`, `stores`, `checks`, `jobs`, `fingerprints`,
and `ViewRoutingCoherent`. -/
private theorem m4_coupled_of_name_intern {inp inp' : parse.Input} {T : M4Target} {hE₀ : EnvWF T.base.E}
    (hC : M4InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp hE₀))
    (hStep : EnvNameInternStep inp.env inp'.env)
    (hroot : inp'.root = inp.root) (ht : inp'.t = inp.t)
    (hctx : inp'.context = inp.context) (hgen : inp'.generations = inp.generations)
    (hcur : inp'.views.current = inp.views.current)
    (hpdef : inp'.views.partial_definitions = inp.views.partial_definitions)
    (hVrc' : ViewRoutingCoherent inp')
    (hdr : inp'.views.declaration_rows = inp.views.declaration_rows)
    (how : inp'.views.owner = inp.views.owner)
    (hba : inp'.views.base = inp.views.base)
    (hid : inp'.views.identities = inp.views.identities)
    (hpb : inp'.pending_batch = inp.pending_batch)
    (hst : inp'.stores = inp.stores) (hchk : inp'.checks = inp.checks)
    (hjb : inp'.jobs = inp.jobs) (hfp : inp'.fingerprints = inp.fingerprints)
    (hAuthEq : ∀ m, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized m =
      (staticWorld inp.t inp.env inp.context inp.context.known).authorized m) :
    M4InputCoupled inp' T ∧
    WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
      (T.toLogicalWorld inp' hE₀) := by
  obtain ⟨hdEq, hntStep, hEnvStep, _⟩ := hStep
  obtain ⟨rows, hrt, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hPmc, _, hFp0,
    hNoPb, hStores, hChkInv, hJobsInv, hJobsUniq, hCov⟩ := hC
  obtain ⟨hnt', hxNm, hxKeys⟩ := hntStep hnt
  have hE1 : EnvOK inp'.t inp'.env inp.context rows := by
    rw [ht]; exact hEnvStep inp.t inp.context rows hE
  have hE1c : EnvOK inp'.t inp'.env inp'.context rows := by rw [hctx]; exact hE1
  have hxN : ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes := by rw [ht]; exact ArenaExtends.refl _
  have hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels := by rw [ht]; exact ArenaExtends.refl _
  have hDeclEq : ∀ m, (staticWorld inp'.t inp'.env inp.context inp.context.known).decl m =
      (staticWorld inp.t inp.env inp.context inp.context.known).decl m := fun m => by
    rw [staticWorld_decl_eq_rows hE1, staticWorld_decl_eq_rows hE]
  have hkm₁ : GenKnownMatch (staticWorld inp'.t inp'.env inp.context inp.context.known) T.base.g := by
    cases hWA.knownMatch; constructor <;> assumption
  have hWBuild := worldAgreesC_of_builder_step (t₁ := inp'.t) (ev₁ := inp'.env) hE hWA rfl rfl hDeclEq
    (by simpa [hctx] using hAuthEq) (staticWorld_natOp_back hE hE1 hxNm) hxN hxL hkm₁
  have hknOK' : KnownOK inp'.env inp'.context inp'.context.known := fun slot text hsm => by
    rw [hctx] at hsm ⊢
    rw [resolve_dead inp.env inp'.env inp.context text hlive]
    exact hknOK slot text hsm
  have hStores' := storePool_extend_rows hE1c hxN hxL hxNm (fun _ _ h => h) hst (by rw [hgen])
    (Or.inl hctx) (fun j hj => Or.inl (by rw [hjb] at hj; exact hj))
    (fun _ _ _ ctx hl _ _ _ hnm =>
      NativeMatch.mono hxN hxL (IndexExtends.of_extends hxKeys) (IndexExtends.of_extends hxNm)
        (fun text m hr => (resolve_dead inp.env inp'.env ctx text hl).trans hr)
        (fun m d hd => by rw [hdEq]; exact hd) hnm)
    hStores
  have hFpa : FingerprintsAgree inp inp' := by
    refine ⟨hxN, hxL, hxNm, hxKeys, fun n d hd => ?_⟩
    rw [declaration_identity_congr n hdEq hdr how hba hid]
    exact hd
  refine ⟨⟨rows, hroot.trans hrt, by rw [ht]; exact hok, by rw [ht]; exact hlw,
    by rw [ht]; exact hinst, hnt', hE1c, by rw [hctx]; exact hlive,
    by rw [hctx, hgen]; exact hgenLe, hknOK',
    ⟨fun h => by rw [hpdef]; exact hPmc.1 (hcur ▸ h),
     fun orig hm => by
       rw [hpdef] at hm
       obtain ⟨hp, hrok, hm'⟩ := hPmc.2 orig hm
       exact ⟨hp, hrok.mono hxN (by rw [ht]) hxNm hE.namesWF hE1.namesWF, hm'⟩⟩,
    hVrc', by rw [hfp]; exact hFp0.mono hFpa, hpb.trans hNoPb, hStores',
    by rw [hchk]; exact hChkInv, fun job hj => ?_, by rw [hjb]; exact hJobsUniq,
    fun n d hr hu hp => by rw [hjb]; exact hCov n d hr hu hp⟩,
    by simpa [M4Target.toLogicalWorld, M1Target.toLogicalWorld, hctx] using hWBuild.1⟩
  rw [hjb] at hj
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hJobsInv job hj
  exact ⟨a1, a2, a3, a4, by rw [hgen]; exact a5, by rw [hctx]; exact a6,
    fun slot text hsm => by rw [resolve_dead inp.env inp'.env job.context text a4]; exact a7 slot text hsm,
    by rw [ht]; exact hEnvStep inp.t job.context rows a8⟩

private theorem display_step :
    ∀ (inp : parse.Input) (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      res.2 = { inp with env := res.2.env } ∧ EnvNameInternStep inp.env res.2.env := by
  intro inp
  revert inp
  intro inp
  -- `display` keeps `inp` fixed across recursive calls, so induct on `n`
  have hgo : ∀ (n : U32) (res : U32 × parse.Input),
      parse.views.Input.display inp n = Result.ok res →
      res.2 = { inp with env := res.2.env } ∧ EnvNameInternStep inp.env res.2.env := by
    partial_induct parse.views.Input.display
    intro loop ih n res h
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | some d =>
      cases Result.ok_injective h
      exact ⟨rfl, envNameInternStep_refl _⟩
    | none =>
      obtain ⟨nk, _, h⟩ := bind_eq_ok h
      obtain ⟨nk1, _, h⟩ := bind_eq_ok h
      cases nk1 with
      | Root =>
        cases Result.ok_injective h
        exact ⟨rfl, envNameInternStep_refl _⟩
      | Str pre s =>
        obtain ⟨⟨p, inp1⟩, hrec, h⟩ := bind_eq_ok h
        obtain ⟨heq1, hst1⟩ := ih pre (p, inp1) hrec
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        split at h
        · cases Result.ok_injective h
          exact ⟨heq1, hst1⟩
        · simp only [lift, bind_ok] at h
          obtain ⟨⟨n1, e1⟩, hsn, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          dsimp only at heq1 ⊢
          exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_str_name hsn)⟩
      | Num pre i =>
        obtain ⟨⟨p, inp1⟩, hrec, h⟩ := bind_eq_ok h
        obtain ⟨heq1, hst1⟩ := ih pre (p, inp1) hrec
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        split at h
        · cases Result.ok_injective h
          exact ⟨heq1, hst1⟩
        · obtain ⟨⟨n1, e1⟩, hnn, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          dsimp only at heq1 ⊢
          exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_num_name hnn)⟩
  exact hgo

/-- **Headline Theorem (`parse.views.Input.display_name` Framing):**
Only interns display names in `inp.env` (keeping `env.decls` and every non-`env` field identical),
preserving `NameTablesOK`, `EnvOK`, `EnvJournaled`, `FingerprintsValidFor`, `M4InputCoupled`,
and `WorldAgreesC`. -/
theorem display_name_coupled {inp inp' : parse.Input} {n m : U32} {T : M4Target} {hE₀ : EnvWF T.base.E}
    (h : parse.views.Input.display_name inp n = Result.ok (m, inp')) :
    inp' = { inp with env := inp'.env } ∧
    EnvNameInternStep inp.env inp'.env ∧
    (M4InputCoupled inp T →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      (∀ k, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized k =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized k) →
      M4InputCoupled inp' T ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  have hStep : inp' = { inp with env := inp'.env } ∧ EnvNameInternStep inp.env inp'.env := by
    unfold parse.views.Input.display_name at h
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨i1, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, envNameInternStep_refl _⟩
      · exact display_step inp n (m, inp') h
    · exact display_step inp n (m, inp') h
  obtain ⟨heq, hst⟩ := hStep
  refine ⟨heq, hst, fun hC hWA hAuthEq => ?_⟩
  have hVrc' : ViewRoutingCoherent inp' := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hVrc, _, _, _, _, _, _, _⟩ := hC
    rw [heq]; exact hVrc
  exact m4_coupled_of_name_intern hC hWA hst (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
    (by rw [heq]) (by rw [heq]) hVrc' (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) hAuthEq

private theorem relocate_minted_prefix_step {inp : parse.Input} :
    ∀ (n : U32) (res : Option U32 × parse.Input),
      parse.views.Input.relocate_minted_prefix inp n = Result.ok res →
      res.2 = { inp with env := res.2.env } ∧ EnvNameInternStep inp.env res.2.env := by
  partial_induct parse.views.Input.relocate_minted_prefix
  intro loop ih n res h
  dsimp only at h
  obtain ⟨nk, _, h⟩ := bind_eq_ok h
  obtain ⟨nk1, _, h⟩ := bind_eq_ok h
  cases nk1 with
  | Root =>
    cases Result.ok_injective h
    exact ⟨rfl, envNameInternStep_refl _⟩
  | Str pre s =>
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1_spec :
        (s1 = Sum.inl () → True) ∧
        (∀ r1 inp1, s1 = Sum.inr (r1, inp1) →
          inp1 = { inp with env := inp1.env } ∧ EnvNameInternStep inp.env inp1.env) := by
      cases o with
      | none =>
        cases Result.ok_injective hs1
        exact ⟨fun _ => trivial, fun _ _ he => by cases he⟩
      | some copy =>
        obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
        cases b with
        | false =>
          cases Result.ok_injective hs1
          exact ⟨fun _ => trivial, fun _ _ he => by cases he⟩
        | true =>
          simp only [lift, bind_ok] at hs1
          obtain ⟨⟨i, e⟩, hsn, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          exact ⟨(fun he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
            exact ⟨rfl, envNameInternStep_of_str_name hsn⟩⟩
    cases s1 with
    | inr p =>
      have hp := hs1_spec.2 p.1 p.2 rfl
      cases Result.ok_injective h
      exact hp
    | inl _ =>
      obtain ⟨⟨o1, inp1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨heq1, hst1⟩ := ih pre (o1, inp1) hrec
      cases o1 with
      | none =>
        cases Result.ok_injective h
        exact ⟨heq1, hst1⟩
      | some val =>
        simp only [lift, bind_ok] at h
        obtain ⟨⟨i, e⟩, hsn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        dsimp only at heq1 ⊢
        exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_str_name hsn)⟩
  | Num pre i =>
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1_spec :
        (∀ r1 inp1, s1 = Sum.inr (r1, inp1) →
          inp1 = { inp with env := inp1.env } ∧ EnvNameInternStep inp.env inp1.env) := by
      cases o with
      | none =>
        cases Result.ok_injective hs1
        exact fun _ _ he => by cases he
      | some copy =>
        obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
        cases b with
        | false =>
          cases Result.ok_injective hs1
          exact fun _ _ he => by cases he
        | true =>
          obtain ⟨⟨i1, e⟩, hnn, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          exact fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
            exact ⟨rfl, envNameInternStep_of_num_name hnn⟩
    cases s1 with
    | inr p =>
      have hp := hs1_spec p.1 p.2 rfl
      cases Result.ok_injective h
      exact hp
    | inl _ =>
      obtain ⟨⟨o1, inp1⟩, hrec, h⟩ := bind_eq_ok h
      obtain ⟨heq1, hst1⟩ := ih pre (o1, inp1) hrec
      cases o1 with
      | none =>
        cases Result.ok_injective h
        exact ⟨heq1, hst1⟩
      | some val =>
        obtain ⟨⟨i1, e⟩, hnn, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        dsimp only at heq1 ⊢
        exact ⟨by rw [heq1], envNameInternStep_trans hst1 (envNameInternStep_of_num_name hnn)⟩

private theorem minted_prefix_step {inp inp' : parse.Input} {n : U32} {o : Option U32}
    (h : parse.views.Input.minted_prefix inp n = Result.ok (o, inp')) :
    inp' = { inp with env := inp'.env } ∧ EnvNameInternStep inp.env inp'.env := by
  unfold parse.views.Input.minted_prefix at h
  obtain ⟨len, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, envNameInternStep_refl _⟩
  · exact relocate_minted_prefix_step n (o, inp') h

private theorem view_declaration_name_loop_step {marker : U32} :
    ∀ (inp : parse.Input) (k : U32) (res : parse.Input × U32),
      parse.views.Input.view_declaration_name_loop inp marker k = Result.ok res →
      res.1 = { inp with env := res.1.env } ∧ EnvNameInternStep inp.env res.1.env := by
  partial_induct parse.views.Input.view_declaration_name_loop
  intro loop ih inp k res h
  dsimp only at h
  obtain ⟨bu, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨copy, e⟩, hnn, h⟩ := bind_eq_ok h
  have hst := envNameInternStep_of_num_name hnn
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs_spec :
      (∀ mv, s = Sum.inl mv → mv = inp.views) ∧
      (∀ i1 c1, s = Sum.inr (i1, c1) → i1 = { inp with env := e }) := by
    cases b with
    | true =>
      cases Result.ok_injective hs
      exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
    | false =>
      obtain ⟨b1, _, hs⟩ := bind_eq_ok hs
      cases b1 with
      | true =>
        cases Result.ok_injective hs
        exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
      | false =>
        cases Result.ok_injective hs
        exact ⟨(fun _ he => by cases he), fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).1.symm⟩
  cases s with
  | inr p =>
    have hp := hs_spec.2 p.1 p.2 rfl
    cases Result.ok_injective h
    exact ⟨by rw [hp], by rw [hp]; exact hst⟩
  | inl mv =>
    have hmv := hs_spec.1 mv rfl
    subst hmv
    obtain ⟨k1, _, h⟩ := bind_eq_ok h
    obtain ⟨heq1, hst1⟩ := ih { inp with env := e } k1 res h
    exact ⟨by rw [heq1], envNameInternStep_trans hst hst1⟩

/-- **Headline Theorem (`parse.views.Input.view_declaration_name` & `declaration_name` Framing):**
Only interns fresh copy names in `inp.env` and (when `views.current.isSome`) inserts into
`views.{local, minted}` and bumps `views.generation`; preserves `env.decls`, `t`, `context`,
`generations`, `root`, `views.{current, partial_definitions, owner, base, declaration_rows,
identities}`, `NameTablesOK`, `EnvOK`, `EnvJournaled`, `FingerprintsValidFor`, `M4InputCoupled`,
and `WorldAgreesC`. -/
theorem view_declaration_name_coupled {inp inp' : parse.Input} {n m : U32} {protect : Bool}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    (h : parse.views.Input.view_declaration_name inp n protect = Result.ok (m, inp')) :
    inp' = { inp with env := inp'.env, views := inp'.views } ∧
    EnvNameInternStep inp.env inp'.env ∧
    inp'.views.current = inp.views.current ∧
    inp'.views.partial_definitions = inp.views.partial_definitions ∧
    inp'.views.owner = inp.views.owner ∧
    inp'.views.base = inp.views.base ∧
    inp'.views.declaration_rows = inp.views.declaration_rows ∧
    inp'.views.identities = inp.views.identities ∧
    (inp.views.current = none → inp' = inp ∧ m = n) ∧
    (M4InputCoupled inp T →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      (∀ k, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized k =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized k) →
      M4InputCoupled inp' T ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  have hStep :
      inp' = { inp with env := inp'.env, views := inp'.views } ∧
      EnvNameInternStep inp.env inp'.env ∧
      inp'.views.current = inp.views.current ∧
      inp'.views.partial_definitions = inp.views.partial_definitions ∧
      inp'.views.owner = inp.views.owner ∧
      inp'.views.base = inp.views.base ∧
      inp'.views.declaration_rows = inp.views.declaration_rows ∧
      inp'.views.identities = inp.views.identities ∧
      (inp.views.current = none → inp' = inp ∧ m = n) := by
    unfold parse.views.Input.view_declaration_name at h
    dsimp only at h
    split at h
    · rename_i hnone
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨rfl, envNameInternStep_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · rename_i hnotnone
      have hcurNe : inp.views.current ≠ none := by
        intro hc; rw [hc] at hnotnone; exact hnotnone rfl
      obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | some c =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨rfl, envNameInternStep_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun hc => (hcurNe hc).elim⟩
      | none =>
        obtain ⟨b1, _, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        have hs_spec : ∀ r1 inp1, s = Sum.inr (r1, inp1) → inp1 = inp := by
          cases b1 with
          | false => cases Result.ok_injective hs; exact fun _ _ he => by cases he
          | true =>
            obtain ⟨b2, _, hs⟩ := bind_eq_ok hs
            cases b2 with
            | false => cases Result.ok_injective hs; exact fun _ _ he => by cases he
            | true =>
              cases Result.ok_injective hs
              exact fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2.symm
        cases s with
        | inr p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          rw [hs_spec p.1 p.2 rfl]
          exact ⟨rfl, envNameInternStep_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun hc => (hcurNe hc).elim⟩
        | inl _ =>
          obtain ⟨b2, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨self1, rel⟩, hrel, h⟩ := bind_eq_ok h
          have h1 : self1 = { inp with env := self1.env } ∧ EnvNameInternStep inp.env self1.env := by
            cases b2 with
            | true =>
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hrel)
              exact ⟨rfl, envNameInternStep_refl _⟩
            | false =>
              obtain ⟨⟨rel1, self2⟩, hmp, hrel⟩ := bind_eq_ok hrel
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hrel)
              exact minted_prefix_step hmp
          obtain ⟨heq1, hst1⟩ := h1
          obtain ⟨⟨self2, exact⟩, hex, h⟩ := bind_eq_ok h
          have h2 : self2 = self1 := by
            split at hex
            · obtain ⟨b4, _, hex⟩ := bind_eq_ok hex
              cases b4 with
              | true => exact (Prod.mk.inj (Result.ok_injective hex)).1.symm
              | false =>
                obtain ⟨_, _, hex⟩ := bind_eq_ok hex
                exact (Prod.mk.inj (Result.ok_injective hex)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hex)).1.symm
          subst self2
          cases exact with
          | true =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨by rw [heq1], hst1, by rw [heq1], by rw [heq1], by rw [heq1],
              by rw [heq1], by rw [heq1], by rw [heq1], fun hc => (hcurNe hc).elim⟩
          | false =>
            obtain ⟨s1, hs1, h1⟩ := bind_eq_ok h
            have hs1_spec :
                (∀ i3 rel3, s1 = Sum.inl (i3, rel3) → i3 = self1) ∧
                (∀ c3 i3, s1 = Sum.inr (c3, i3) →
                  i3 = { self1 with views := i3.views } ∧
                  i3.views.current = self1.views.current ∧
                  i3.views.partial_definitions = self1.views.partial_definitions ∧
                  i3.views.owner = self1.views.owner ∧
                  i3.views.base = self1.views.base ∧
                  i3.views.declaration_rows = self1.views.declaration_rows ∧
                  i3.views.identities = self1.views.identities) := by
              cases rel with
              | none =>
                cases Result.ok_injective hs1
                exact ⟨fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).1.symm, fun _ _ he => by cases he⟩
              | some cand =>
                obtain ⟨b4, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
                have hs2_spec :
                    (∀ mv, s2 = Sum.inl mv → mv = self1.views) ∧
                    (∀ c3 i3, s2 = Sum.inr (c3, i3) →
                      i3 = { self1 with views := i3.views } ∧
                      i3.views.current = self1.views.current ∧
                      i3.views.partial_definitions = self1.views.partial_definitions ∧
                      i3.views.owner = self1.views.owner ∧
                      i3.views.base = self1.views.base ∧
                      i3.views.declaration_rows = self1.views.declaration_rows ∧
                      i3.views.identities = self1.views.identities) := by
                  cases b4 with
                  | true =>
                    cases Result.ok_injective hs2
                    exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
                  | false =>
                    obtain ⟨b5, _, hs2⟩ := bind_eq_ok hs2
                    cases b5 with
                    | true =>
                      cases Result.ok_injective hs2
                      exact ⟨fun _ he => (Sum.inl.inj he).symm, fun _ _ he => by cases he⟩
                    | false =>
                      obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      cases Result.ok_injective hs2
                      exact ⟨(fun _ he => by cases he), fun _ _ he => by
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
                cases s2 with
                | inl mv =>
                  cases Result.ok_injective hs1
                  have hmv := hs2_spec.1 mv rfl
                  subst hmv
                  exact ⟨fun _ _ he => (Prod.mk.inj (Sum.inl.inj he)).1.symm, fun _ _ he => by cases he⟩
                | inr p2 =>
                  have hp2 := hs2_spec.2 p2.1 p2.2 rfl
                  cases Result.ok_injective hs1
                  exact ⟨(fun _ _ he => by cases he), fun _ _ he => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                    exact hp2⟩
            cases s1 with
            | inr p1 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
              obtain ⟨heq2, v1, v2, v3, v4, v5, v6⟩ := hs1_spec.2 p1.1 p1.2 rfl
              exact ⟨by rw [heq2, heq1], by rw [heq2]; exact hst1,
                v1.trans (by rw [heq1]), v2.trans (by rw [heq1]), v3.trans (by rw [heq1]),
                v4.trans (by rw [heq1]), v5.trans (by rw [heq1]), v6.trans (by rw [heq1]),
                fun hc => (hcurNe hc).elim⟩
            | inl p1 =>
              rcases p1 with ⟨self1', rel'⟩
              have hi3 := hs1_spec.1 self1' rel' rfl
              subst self1'
              simp only [lift, bind_ok] at h1
              obtain ⟨⟨marker, e2⟩, hsn, h1⟩ := bind_eq_ok h1
              have hst2 := envNameInternStep_trans hst1 (envNameInternStep_of_str_name hsn)
              obtain ⟨⟨inp3, copy⟩, hloop, h1⟩ := bind_eq_ok h1
              obtain ⟨heq3, hst3⟩ := view_declaration_name_loop_step { self1 with env := e2 } 1#u32 (inp3, copy) hloop
              dsimp only at heq3 hst3
              obtain ⟨_, _, h1⟩ := bind_eq_ok h1
              obtain ⟨_, _, h1⟩ := bind_eq_ok h1
              obtain ⟨_, _, h1⟩ := bind_eq_ok h1
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h1)
              exact ⟨by rw [heq3, heq1], envNameInternStep_trans hst2 hst3,
                by rw [heq3, heq1], by rw [heq3, heq1], by rw [heq3, heq1],
                by rw [heq3, heq1], by rw [heq3, heq1], by rw [heq3, heq1],
                fun hc => (hcurNe hc).elim⟩
  obtain ⟨heq, hst, hcur, hpdef, how, hba, hdr, hid, hnone⟩ := hStep
  refine ⟨heq, hst, hcur, hpdef, how, hba, hdr, hid, hnone, fun hC hWA hAuthEq => ?_⟩
  have hVrc' : ViewRoutingCoherent inp' := fun hc => by
    have hc0 : inp.views.current = none := hcur.symm.trans hc
    obtain ⟨rfl, _⟩ := hnone hc0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hVrc, _, _, _, _, _, _, _⟩ := hC
    exact hVrc hc0
  exact m4_coupled_of_name_intern hC hWA hst (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
    hcur hpdef hVrc' hdr how hba hid (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
    (by rw [heq]) hAuthEq

/-- **Headline Theorem (`parse.views.Input.declaration_name` Framing):**
Delegates directly to `view_declaration_name inp n inp.root` and preserves `M4InputCoupled`,
`WorldAgreesC`, `NameTablesOK`, `EnvOK`, `EnvJournaled`, and `FingerprintsValidFor`. -/
theorem declaration_name_coupled {inp inp' : parse.Input} {n m : U32}
    {T : M4Target} {hE₀ : EnvWF T.base.E}
    (h : parse.views.Input.declaration_name inp n = Result.ok (m, inp')) :
    inp' = { inp with env := inp'.env, views := inp'.views } ∧
    EnvNameInternStep inp.env inp'.env ∧
    (inp.views.current = none → inp' = inp ∧ m = n) ∧
    (M4InputCoupled inp T →
      WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp hE₀) →
      (∀ k, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized k =
        (staticWorld inp.t inp.env inp.context inp.context.known).authorized k) →
      M4InputCoupled inp' T ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.base.g T.base.K
        (T.toLogicalWorld inp' hE₀)) := by
  unfold parse.views.Input.declaration_name at h
  obtain ⟨h1, h2, _, _, _, _, _, _, h3, h4⟩ := view_declaration_name_coupled (T := T) (hE₀ := hE₀) h
  exact ⟨h1, h2, h3, h4⟩

#print axioms M4InputCoupled.toM1
#print axioms input_new_root_sound
#print axioms release_checking_memory_coupled
#print axioms fingerprint_of_coupled
#print axioms name_native_module_coupled
#print axioms base_modules_coupled
#print axioms base_owner_coupled
#print axioms display_name_coupled
#print axioms declaration_name_coupled

end Layered.Check
