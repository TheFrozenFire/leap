import Layered.Check.NdjsonCouple

/-!
# The Lines of a Read Keep the Read Invariant

While a stream is read, the input stays coupled to the logical target (`M1InputCoupled`, `WorldAgreesC`)
and keeps what the next line reads: the ingest index maps, the dependency table in use, deferred submission
and no open mutual block. Builder lines keep the target; declaration lines move its generation context under
the premises of the typed `declareConst`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- Without a current module view every declared constant is visible. -/
theorem declared_iff_get {inp : parse.Input} (hc : inp.views.current = none) (n : U32) :
    Declared inp n ↔ ∃ d, env.Environment.get inp.env n = Result.ok (.Ok d) := by
  unfold Declared parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
    parse.views.ModuleViews.visible
  simp only [hc, bind_ok, ↓reduceIte]

theorem declared_mono {pre post : parse.Input} {ctx ctx' : synthetic.Context} {rows rows' : U32 → Option env.Decl}
    (hc : pre.views.current = none) (hc' : post.views.current = none) (hE : EnvOK pre.t pre.env ctx rows)
    (hE' : EnvOK post.t post.env ctx' rows') (hsub : ∀ n d, rows n = some d → rows' n = some d) (n : U32)
    (h : Declared pre n) : Declared post n := by
  rw [declared_iff_get hc] at h
  rw [declared_iff_get hc']
  obtain ⟨d, hd⟩ := h
  exact ⟨d, (env_get_rows hE'.table n d).mpr (hsub n d ((env_get_rows hE.table n d).mp hd))⟩

/-- The invariant of the input while a stream is read, coupled to the logical target `T`. -/
def ReadInv (inp : parse.Input) (T : M1Target) (hE : EnvWF T.E) : Prop :=
  M1InputCoupled inp T ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K (T.toLogicalWorld inp hE) ∧
    IngestTablesOK inp ∧ DepClosed inp ∧ inp.defer_submit = true ∧ inp.clique = none

/-- The premises of a builder step of the typed path (`strName`, `numName`): native authorization is
unchanged, also for the contexts of the pooled stores. -/
def AuthPremises (pre post : parse.Input) : Prop :=
  (∀ m, (staticWorld post.t post.env post.context post.context.known).authorized m =
    (staticWorld pre.t pre.env pre.context pre.context.known).authorized m) ∧
  (∀ s ∈ pre.stores.val, s.generation ≠ none →
    ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
    ∀ m, NativeMatch pre.t pre.env ctx m → NativeMatch post.t post.env ctx m)

/-- A builder step keeps the read invariant: the terms and names grow, the rows, the dependency tables,
deferred submission and the open mutual block stay. -/
theorem readInv_builder {pre post : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} (hI : ReadInv pre T hE₀)
    (hfr : CoupleFrame pre post)
    (hok' : StoreOK post.t.u.levels post.t.scope) (hlw' : LevelArenaWF post.t.u.levels) (hinst' : InstOK post.t)
    (hnt' : NameTablesOK post.env)
    (hE' : ∀ rows, EnvOK pre.t pre.env pre.context rows → EnvOK post.t post.env pre.context rows)
    (hxN : ArenaExtends pre.t.scope.nodes post.t.scope.nodes) (hxL : ArenaExtends pre.t.u.levels post.t.u.levels)
    (hxNm : ArenaExtends pre.env.names post.env.names) (hT' : IngestTablesOK post) (hdk : DepKeep post pre)
    (hdef : post.defer_submit = pre.defer_submit) (hcl : post.clique = pre.clique) (hA : AuthPremises pre post) :
    ReadInv post T hE₀ := by
  obtain ⟨hC, hWA, -, hdc, hdefer, hclq⟩ := hI
  have hC0 := hC
  obtain ⟨rows, hok, -, -, -, hE, -, -, -, hcur, -⟩ := hC0
  obtain ⟨hC', hWA'⟩ := coupled_builder hC hWA hfr hok' hlw' hinst' hnt' hE' hxN hxL hxNm hA.1 hA.2
  have hcur' : post.views.current = none := by rw [hfr.2.2.1]; exact hcur
  refine ⟨hC', hWA', hT', DepClosed.grow hdc hok hxN
    (declared_mono hcur hcur' hE (hE' rows hE) (fun _ _ h => h)) hdk.1 hdk.2.2 hdk.2.1,
    by rw [hdef]; exact hdefer, by rw [hcl]; exact hclq⟩

theorem readInv_fast_line {pre post : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} {line : Slice U8}
    {o : Option Usize} (hI : ReadInv pre T hE₀) (h : parse.Input.fast_line pre line = Result.ok (o, post))
    (hA : AuthPremises pre post) : ReadInv post T hE₀ := by
  have hI0 := hI
  obtain ⟨⟨rows, hok, hlw, hinst, hnt, hE, -⟩, -, hT, -⟩ := hI0
  obtain ⟨⟨tt, ev, nm, xm, b, -, heq⟩, hok', hlw', hinst', hnt', -, hT', hxN, hxL, -, hNK⟩ :=
    fast_line_sound hok hlw hinst hnt hE hT h
  refine readInv_builder hI (by subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hok' hlw' hinst' hnt'
    (fun rows' hE1 => (fast_line_sound hok hlw hinst hnt hE1 hT h).2.2.2.2.2.1) hxN hxL
    (hNK hE.namesWF).2 hT' (by subst heq; exact DepKeep.refl _) (by subst heq; rfl) (by subst heq; rfl) hA

theorem readInv_name_record {pre post : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} {id pf : ingest.Index}
    {part : ingest.NamePart} (hI : ReadInv pre T hE₀)
    (h : parse.Input.name_record pre id pf part = Result.ok (.Ok (), post)) (hA : AuthPremises pre post) :
    ReadInv post T hE₀ := by
  have hI0 := hI
  obtain ⟨⟨rows, hok, hlw, hinst, hnt, hE, -⟩, -, hT, -⟩ := hI0
  obtain ⟨⟨b, e, nm, heq⟩, -, -, hNK, -, hnt', -, -, hnames'⟩ := name_record_sound hnt hE hT.1 h
  refine readInv_builder hI (by subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by subst heq; exact hok) (by subst heq; exact hlw) (by subst heq; exact hinst) hnt'
    (fun rows' hE1 => (name_record_sound hnt hE1 hT.1 h).2.2.2.2.2.2.1) (by subst heq; exact ArenaExtends.refl _)
    (by subst heq; exact ArenaExtends.refl _) (hNK hE.namesWF).2 ?_ (by subst heq; exact DepKeep.refl _)
    (by subst heq; rfl) (by subst heq; rfl) hA
  subst heq
  exact ⟨hnames', hT.2.1, hT.2.2⟩

theorem readInv_level_record {pre post : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} {id : ingest.Index}
    {lv : ingest.LevelRecord} (hI : ReadInv pre T hE₀)
    (h : parse.Input.level_record pre id lv = Result.ok (.Ok (), post)) (hA : AuthPremises pre post) :
    ReadInv post T hE₀ := by
  have hI0 := hI
  obtain ⟨⟨rows, hok, hlw, hinst, hnt, hE, -⟩, -, hT, -⟩ := hI0
  obtain ⟨⟨t', im, heq⟩, ht', hok', hlw', hinst', hxL, -, hT'⟩ := level_record_sound hok hlw hinst hE hT h
  have hsc : post.t.scope = pre.t.scope := by rw [ht']
  refine readInv_builder hI (by subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hok' hlw' hinst'
    (by subst heq; exact hnt) (fun rows' hE1 => (level_record_sound hok hlw hinst hE1 hT h).2.2.2.2.2.2.1)
    (by rw [hsc]; exact ArenaExtends.refl _) hxL (by subst heq; exact ArenaExtends.refl _) hT'
    (by subst heq; exact DepKeep.refl _) (by subst heq; rfl) (by subst heq; rfl) hA

theorem readInv_expr_record {pre post : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E} {id : ingest.Index}
    {ex : ingest.ExprRecord} (hI : ReadInv pre T hE₀)
    (h : parse.Input.expr_record pre id ex = Result.ok (.Ok (), post)) (hA : AuthPremises pre post) :
    ReadInv post T hE₀ := by
  have hI0 := hI
  obtain ⟨⟨rows, hok, hlw, hinst, hnt, hE, -⟩, -, hT, -⟩ := hI0
  obtain ⟨⟨t', im, heq⟩, ht', hok', hxN, -, hinst', -, hT'⟩ := expr_record_sound hok hlw hinst hE hT h
  have hu : post.t.u = pre.t.u := by rw [ht']
  refine readInv_builder hI (by subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hok'
    (by rw [hu]; exact hlw) hinst' (by subst heq; exact hnt)
    (fun rows' hE1 => (expr_record_sound hok hlw hinst hE1 hT h).2.2.2.2.2.2.1) hxN
    (by rw [hu]; exact ArenaExtends.refl _) (by subst heq; exact ArenaExtends.refl _) hT'
    (by subst heq; exact DepKeep.refl _) (by subst heq; rfl) (by subst heq; rfl) hA

#print axioms readInv_fast_line
#print axioms readInv_name_record
#print axioms readInv_level_record
#print axioms readInv_expr_record

end Layered.Check
