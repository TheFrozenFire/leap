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
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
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

theorem TermClosed.of_cells {t t' : term.Terms} {e : U32} (h : TermClosed t e)
    (hc : arenaCell t'.scope.nodes = arenaCell t.scope.nodes) : TermClosed t' e := by
  unfold TermClosed at h ⊢; rw [hc]; exact h

theorem CliqueOK.grow {a b : parse.Input} (h : CliqueOK a) (hcl : b.clique = a.clique)
    (hx : ArenaExtends a.t.scope.nodes b.t.scope.nodes) : CliqueOK b := fun m hm => by
  rw [hcl] at hm
  exact ⟨termClosed_mono (h m hm).1 hx, termClosed_mono (h m hm).2 hx⟩

theorem CliqueOK.of_cells {a b : parse.Input} (h : CliqueOK a) (hcl : b.clique = a.clique)
    (hc : arenaCell b.t.scope.nodes = arenaCell a.t.scope.nodes) : CliqueOK b := fun m hm => by
  rw [hcl] at hm
  exact ⟨(h m hm).1.of_cells hc, (h m hm).2.of_cells hc⟩

/-- The invariant of the input while a stream is read, coupled to the logical target `T`. -/
def ReadInv (inp : parse.Input) (T : M1Target) (hE : EnvWF T.E) : Prop :=
  M1InputCoupled inp T ∧
    WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K (T.toLogicalWorld inp hE) ∧
    IngestTablesOK inp ∧ DepClosed inp ∧ inp.defer_submit = true ∧ CliqueOK inp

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
    by rw [hdef]; exact hdefer, hclq.grow hcl hxN⟩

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

/-- Installing a declaration keeps the read invariant with the target's generation context moved to `g₁`
under the premises of the typed `declareConst`, and leaves what the commit's rewind reads. -/
theorem readInv_declaration (hbv : BuiltinsValidateFrame) {pre mid : parse.Input} {T : M1Target}
    {hE₀ : EnvWF T.E} {g₁ : GenContextC} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hI : ReadInv pre T hE₀) (hjobs : pre.jobs.val.length < 2 ^ 32 - 1)
    (hKind : d.kind = .Axiom ∨ (∃ v hints, d.kind = .Definition v hints ∧ value = some v) ∨ d.kind = .Opaque)
    (hNamed : d.name.val < arenaLen pre.env.names)
    (hty : TermClosed pre.t d.ty) (hval : ∀ v, value = some v → TermClosed pre.t v)
    (h : parse.Input.declaration pre d value thm = Result.ok (.Ok (), mid))
    (hP : RowPremises pre mid T g₁) :
    ReadInv mid { T with g := g₁ } hE₀ ∧ ArmPost pre mid ∧
      mid.stores = pre.stores ∧ pre.generations.val ≤ mid.generations.val ∧
      (mid.context = pre.context ∨ pre.generations.val < mid.context.generation.val) ∧
      (∀ j ∈ mid.jobs.val, j ∈ pre.jobs.val ∨ j.context = mid.context) ∧
      ArenaExtends pre.env.names mid.env.names ∧
      (∀ n d, env.Environment.get pre.env n = Result.ok (.Ok d) → env.Environment.get mid.env n = Result.ok (.Ok d)) ∧
      mid.clique = pre.clique := by
  obtain ⟨hC, hWA, hT, hdc, hdefer, hclq⟩ := hI
  have hC0 := hC
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, hknOK, -, hloc, -⟩ := hC0
  have hp : ReadPhys pre rows := ⟨hok, hlw, hinst, hnt, hE, hT⟩
  have hpost := ReadPhys.declaration hbv hp hlive hknOK hloc hdc hdefer hjobs hKind hNamed hty.decodes
    (fun v hv => (hval v hv).decodes) h
  have harm := hpost.armPost hp hty.decodes (fun val hints hk => by
      rcases hKind with hA | ⟨x, hints', hD, hvx⟩ | hO
      · rw [hA] at hk; cases hk
      · rw [hD] at hk; cases hk; exact (hval _ hvx).decodes
      · rw [hO] at hk; cases hk)
    (fun np ni nm nmin rules k ind hk => by
      rcases hKind with hA | ⟨x, hints', hD, hvx⟩ | hO <;> rw [‹d.kind = _›] at hk <;> cases hk)
  obtain ⟨d1, -, -, -, ⟨-, -, -, -, -, hT'⟩, -, -, -, hdc', -, hdef', hxN, -, -, hmaps⟩ := hpost
  unfold parse.Input.declaration at h
  have hcoup : M1InputCoupled mid { T with g := g₁ } ∧
      WorldAgreesC (staticWorld mid.t mid.env mid.context mid.context.known) g₁ T.K
        (M1Target.toLogicalWorld { T with g := g₁ } mid hE₀) ∧
      mid.stores = pre.stores ∧ pre.generations.val ≤ mid.generations.val ∧
      (mid.context = pre.context ∨ pre.generations.val < mid.context.generation.val) ∧
      (∀ j ∈ mid.jobs.val, j ∈ pre.jobs.val ∨ j.context = mid.context) ∧
      ArenaExtends pre.env.names mid.env.names ∧
      (∀ n d, env.Environment.get pre.env n = Result.ok (.Ok d) → env.Environment.get mid.env n = Result.ok (.Ok d)) := by
    by_cases hs : d.unsafe_ = false ∧ d.«partial» = false
    · exact coupled_install_safe hC hWA hdefer hs.1 hs.2 hKind hNamed h hP
    · have hu : d.unsafe_ = true ∨ d.«partial» = true := by
        cases hu : d.unsafe_ <;> cases hpa : d.«partial» <;> simp_all
      exact coupled_install_unsafe hbv hC hWA hu hKind hNamed h hP
  obtain ⟨hC', hWA', hfr⟩ := hcoup
  exact ⟨⟨hC', hWA', hT', hdc', hdef', hclq.grow hmaps.2.2.2.1 hxN⟩, harm, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1,
    hfr.2.2.2.2.1, hfr.2.2.2.2.2, hmaps.2.2.2.1⟩

#print axioms readInv_declaration

/-- A constant record that installs a declaration (`parse.rs:1141-1205`), committed with its checkpoint,
write log and rewind (`parse.rs:681-694`), keeps the read invariant. -/
theorem readInv_const_record (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw) {pre post mid : parse.Input}
    {T : M1Target} {hE₀ : EnvWF T.E} {g₁ : GenContextC} {v w : json.Value} {e : env.Environment}
    {d : env.Decl} {value : Option U32} {thm : Bool}
    (hI : ReadInv pre T hE₀) (hjobs : pre.jobs.val.length < 2 ^ 32 - 1)
    (hc : parse.Input.commit_inner pre (.Other v) = Result.ok (.Ok (), post))
    (hlog : env.Environment.log_writes pre.env = Result.ok e)
    (hrec : parse.Input.record { pre with env := e } v = Result.ok (.Ok (), mid))
    (hcd : ConstDecl { pre with env := e } w d value)
    (hdecl : parse.Input.declaration { pre with env := e } d value thm = Result.ok (.Ok (), mid))
    (hP : RowPremises { pre with env := e } mid T g₁) :
    ReadInv post { T with g := g₁ } hE₀ := by
  obtain ⟨wl, rfl⟩ := log_writes_env hlog
  rcases commit_inner_frame hc with hct | ⟨v', self1, nodes, lv, e', self2, written, e1, t, hct, hck, hlw', hrec', htw,
    hrw, hkh, rfl⟩
  · unfold parse.Input.commit_term at hct; cases (Prod.mk.inj (Result.ok_injective hct)).1
  unfold parse.Input.commit_term at hct
  obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective hct)
  cases hv
  rw [hlw'] at hlog
  cases Result.ok_injective hlog
  rw [hrec] at hrec'
  cases (Prod.mk.inj (Result.ok_injective hrec')).2
  -- the input with the write log open
  obtain ⟨hC, hWA, hT, hdc, hdefer, hclq⟩ := hI
  obtain ⟨hCw, hWAw⟩ := coupled_written (hE₀ := hE₀) wl hC hWA
  have hIw : ReadInv { pre with env := { pre.env with written := wl } } T hE₀ :=
    ⟨hCw, hWAw, hT, hdc, hdefer, hclq⟩
  have hCw0 := hCw
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, -, -, -, -, hloc, -⟩ := hCw0
  obtain ⟨hty, hnamed, hKind, hval⟩ :=
    ConstDecl.facts (inp := { pre with env := { pre.env with written := wl } }) hT
      (show NoLocalViews _ from hloc).visible hnt hcd
  obtain ⟨⟨hCm, hWAm, -, -, -, hclm⟩, ⟨rows2, hok2, hlw2, -, hnt2, hE2, hm2, hxN, hxL, hxK, hR, hdc2, hmk, -, -, -,
    hdef2⟩, hst, hgen, hctx, hjb, hxNm, hsub, hclE⟩ :=
    readInv_declaration hbv hIw hjobs hKind hnamed hty hval hdecl hP
  have hn := checkpoint_nodes hck
  have hmb2 := hmk (DepClosed.marksBelow hok.terms.nodesWF hdc)
  obtain ⟨hokT, hinstT, hu, hcells, he1, hdc', -, -⟩ := commit_rewind_ok hArc hok hok2 hxN hn hdc2 hmb2 htw hrw hkh
  have hphys := ReadPhys.commit_rewind hArc ⟨hok, hlw, hinst, hnt, hE, hT⟩ hok2 hlw2 hnt2 hE2 hm2 hxN hxL hxK hR hdc2
    hmb2 hn htw hrw hkh
  subst he1
  have hrows2 : ∀ rows', EnvOK mid.t mid.env mid.context rows' → RowsIn pre.t.scope.nodes rows' := by
    intro rows' hE'
    have : rows' = rows2 := funext fun n => by
      cases h1 : rows' n with
      | none =>
        cases h2 : rows2 n with
        | none => rfl
        | some d2 =>
          have := (env_get_rows hE2.table n d2).mpr h2
          rw [(env_get_rows hE'.table n d2).mp this] at h1; cases h1
      | some d1 => exact ((env_get_rows hE2.table n d1).mp ((env_get_rows hE'.table n d1).mpr h1)).symm
    subst this
    exact hR
  obtain ⟨hCp, hWAp⟩ := coupled_rewind (pre := pre) hC hCm hWAm hokT hinstT hu hcells hxN hxL hxNm hrows2
    (fun n d h => hsub n d (by rw [env_get_congr rfl rfl rfl]; exact h)) hst hgen hctx hjb
    (fun s hs hg ctx hl hsg m hm => hP.2.2.2.2.2 s hs hg ctx hl hsg m
      ((authorizedEnvCongr pre.t pre.env { pre.env with written := wl } ctx m rfl rfl rfl rfl rfl rfl).mpr hm))
  exact ⟨hCp, hWAp, hphys.1.2.2.2.2.2, hphys.2.1, hdef2, hclq.of_cells hclE (funext hcells)⟩

#print axioms readInv_const_record

theorem nameOK_of_names_extend {ev ev' : env.Environment} (hnt : NameTablesOK ev) (hnt' : NameTablesOK ev')
    (hx : ArenaExtends ev.names ev'.names) {n : U32} (h : NameOK ev n) : NameOK ev' n := by
  obtain ⟨k, hk⟩ := h
  have hlt := arenaCell_some_lt hnt.2.1 hk
  rw [← hnt.2.2.1] at hlt
  obtain ⟨x, hx0⟩ := arenaCell_of_lt hnt.1 hlt
  have hlt' := arenaCell_some_lt hnt'.1 (hx _ _ hx0)
  rw [hnt'.2.2.1] at hlt'
  exact arenaCell_of_lt hnt'.2.1 hlt'

/-- A quotient record (`quotient.rs:9-15`), committed with its checkpoint, write log and rewind, keeps the read
invariant, and the logical world moves by the step its typed analogue makes from the input with the log open. -/
theorem readStep_quot (hArc : ArcGetMutLaw) {pre post mid m1 : parse.Input} {e : env.Environment}
    {v w : json.Value} {T₀ T₁ : M1Target} {hE₀ : EnvWF T₀.E}
    (hI : ReadInv pre T₀ hE₀) (hroot : pre.root = false)
    (hc : parse.Input.commit_inner pre (.Other v) = Result.ok (.Ok (), post))
    (hlog : env.Environment.log_writes pre.env = Result.ok e)
    (hrec : parse.Input.record { pre with env := e } v = Result.ok (.Ok (), mid))
    (hq : quotient.add { pre with env := e } w = Result.ok (.Ok (), m1))
    (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), mid))
    (hStoreAuth : ∀ s ∈ pre.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      ∀ m, NativeMatch pre.t e ctx m → NativeMatch mid.t mid.env ctx m)
    (hstep : M1InputCoupled { pre with env := e } T₀ →
      WorldAgreesC (staticWorld pre.t e pre.context pre.context.known) T₀.g T₀.K
        (T₀.toLogicalWorld { pre with env := e } hE₀) →
      ∃ hE₁ : EnvWF T₁.E,
        (ArenaExtends pre.t.scope.nodes mid.t.scope.nodes ∧ ArenaExtends pre.t.u.levels mid.t.u.levels) ∧
        Nonempty (Σ' st : DeclStreamStep (T₀.toCheckedWorld { pre with env := e } hE₀) (T₁.toCheckedWorld mid hE₁),
          M1InputCoupled mid T₁ ∧ Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre)) :
    ∃ hE₁ : EnvWF T₁.E, ReadInv post T₁ hE₁ ∧
      Nonempty (Σ' st : DeclStreamStep (T₀.toCheckedWorld pre hE₀) (T₁.toCheckedWorld post hE₁),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  obtain ⟨wl, rfl⟩ := log_writes_env hlog
  rcases commit_inner_frame hc with hct | ⟨v', self1, nodes, lv, e', self2, written, e1, t, hct, hck, hlw', hrec',
    htw, hrw, hkh, rfl⟩
  · unfold parse.Input.commit_term at hct; cases (Prod.mk.inj (Result.ok_injective hct)).1
  unfold parse.Input.commit_term at hct
  obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective hct)
  cases hv
  rw [hlw'] at hlog
  cases Result.ok_injective hlog
  rw [hrec] at hrec'
  cases (Prod.mk.inj (Result.ok_injective hrec')).2
  obtain ⟨hC, hWA, hT, hdc, hdefer, hclq⟩ := hI
  obtain ⟨hCw, hWAw⟩ := coupled_written (hE₀ := hE₀) wl hC hWA
  obtain ⟨hE₁, ⟨hxN, hxL⟩, ⟨⟨st, hCm, hst⟩⟩⟩ := hstep hCw hWAw
  -- the package's physical facts
  have hCw0 := hCw
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, -, -, hcur, -, htf, -⟩ := hCw0
  obtain ⟨kind, s, d, hinto, hbd, hqd⟩ := quotient_add_frame hq
  obtain ⟨hdk, -⟩ := base_decl_ok hbd
  have hStrEq : StdModel.strOfString s = Result.ok kind := by
    unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
      alloc.string.String.Insts.CoreConvertFromShared0Str.from at hinto
    exact strOfString_stringOfStr hinto
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hnone, hnt', -, hEd, hN3, -, -, -, hNK3,
    -⟩ := quotient_package_entry_sound hok hlw hinst hnt hE hlive hroot htf hdk hStrEq hqd hfp
  obtain ⟨hO, -, -⟩ := quotient_declare_outer_tables hqd
  have hfr : mid = { m1 with checks := mid.checks, count := mid.count } := by
    unfold parse.Input.finish_package at hfp
    obtain ⟨_, -, hfp⟩ := bind_eq_ok hfp
    obtain ⟨_, -, hfp⟩ := bind_eq_ok hfp
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hfp)
    rfl
  have hOm : InputOuterEq mid { pre with env := { pre.env with written := wl } } := by rw [hfr]; exact hO
  have hxNm : ArenaExtends pre.env.names mid.env.names := by
    rw [hN3]; exact (hNK3 hE.namesWF).2
  have hCm0 := hCm
  obtain ⟨rows2, hok2, hlw2, -, hnt2, hE2, -, -, -, hcur2, -⟩ := hCm0
  have hsub : ∀ n d', rows n = some d' → rows2 n = some d' := by
    intro n d' hr
    have hne : n ≠ d.name := fun he => by rw [he, hnone] at hr; cases hr
    have h1 : Function.update rows d.name (some d) n = some d' := by simp [Function.update, hne, hr]
    exact (env_get_rows hE2.table n d').mp ((env_get_rows hEd.table n d').mpr h1)
  have hdecl : ∀ n, Declared { pre with env := { pre.env with written := wl } } n → Declared mid n :=
    declared_mono hcur hcur2 hE hE2 hsub
  obtain ⟨hdc2, hmk⟩ := quotArm_depClosed hq hfp hdc hok hxN hdecl
  have hn := checkpoint_nodes hck
  have hmb2 := hmk (DepClosed.marksBelow hok.terms.nodesWF hdc)
  obtain ⟨hokT, hinstT, hu, hcells, he1, hdc', -, -⟩ := commit_rewind_ok hArc hok hok2 hxN hn hdc2 hmb2 htw hrw hkh
  subst he1
  have hRd := hEd.rowsIn
  have hrows2 : ∀ rows', EnvOK mid.t mid.env mid.context rows' → RowsIn pre.t.scope.nodes rows' := by
    intro rows' hE'
    have : rows' = Function.update rows d.name (some d) := funext fun n => by
      cases h1 : rows' n with
      | none =>
        cases h2 : Function.update rows d.name (some d) n with
        | none => rfl
        | some d2 =>
          have := (env_get_rows hEd.table n d2).mpr h2
          rw [(env_get_rows hE'.table n d2).mp this] at h1; cases h1
      | some d1 => exact ((env_get_rows hEd.table n d1).mp ((env_get_rows hE'.table n d1).mpr h1)).symm
    subst this
    exact hRd
  have hT2 : IngestTablesOK mid := by
    unfold IngestTablesOK
    rw [hOm.maps.1, hOm.maps.2.1, hOm.maps.2.2.1]
    exact ⟨hT.1.mono fun _ h => nameOK_of_names_extend hnt hnt2 hxNm h,
      hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, hxL _ _ hc⟩, hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩⟩
  have hStoreAuth' : ∀ s ∈ pre.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      ∀ m, NativeMatch pre.t pre.env ctx m → NativeMatch mid.t mid.env ctx m := fun s hs hg ctx hl hsg m hm =>
    hStoreAuth s hs hg ctx hl hsg m
      ((authorizedEnvCongr pre.t pre.env { pre.env with written := wl } ctx m rfl rfl rfl rfl rfl rfl).mpr hm)
  have hrw' := fun (hWAm : WorldAgreesC (staticWorld mid.t mid.env mid.context mid.context.known) T₁.g T₁.K
      (T₁.toLogicalWorld mid hE₁)) =>
    coupled_rewind (pre := pre) hC hCm hWAm hokT hinstT hu hcells hxN hxL hxNm hrows2
      (fun n d h => (env_get_rows hE2.table n d).mpr (hsub n d ((env_get_rows hE.table n d).mp
        (by rw [env_get_congr rfl rfl rfl]; exact h))))
      hOm.2.2.2.1 (by rw [hOm.2.2.2.2.2.2.2.2.1]) (Or.inl hOm.2.2.2.2.2.2.2.1)
      (fun j hj => Or.inl (by rw [hOm.1] at hj; exact hj)) hStoreAuth'
  have hW : ∀ ctx kn, staticWorld pre.t { pre.env with written := wl } ctx kn = staticWorld pre.t pre.env ctx kn :=
    fun _ _ => staticWorld_env_congr authorizedEnvCongr rfl rfl rfl rfl rfl rfl
  obtain ⟨hCp, hWAp⟩ := hrw' (st.preserves hWAw)
  have hcellsF : arenaCell t.scope.nodes = arenaCell pre.t.scope.nodes := funext hcells
  have hTp : IngestTablesOK { mid with t := t, env := { mid.env with written := none } } :=
    ⟨hT2.1, by rw [hu]; exact hT2.2.1, by
      rw [hOm.maps.2.2.1]
      exact hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, by rw [hcellsF]; exact hraw, h0⟩⟩
  have hdef' : mid.defer_submit = true := hOm.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hdefer
  have hcl' : CliqueOK { mid with t := t, env := { mid.env with written := none } } :=
    hclq.of_cells hOm.2.2.2.2.2.2.2.2.2.2.2.2.1 hcellsF
  refine ⟨hE₁, ⟨hCp, hWAp, hTp, hdc', hdef', hcl'⟩,
    ⟨⟨⟨st.stepPre, st.preEq, fun h => (hrw' (st.preserves (by dsimp only [M1Target.toCheckedWorld] at h ⊢; rw [hW]; exact h))).2⟩, hst⟩⟩⟩

/-- A definition record collected into the open mutual block (`parse.rs:1206-1240`), committed with its
checkpoint, write log and rewind, keeps the read invariant and the logical world. -/
theorem readInv_clique_collect (hArc : ArcGetMutLaw) {pre post mid : parse.Input} {e : env.Environment}
    {v : json.Value} {T : M1Target} {hE : EnvWF T.E} {d : env.Decl} {all : alloc.vec.Vec U32}
    {safety : declaration.Safety} {wa : json.Value} {x : U32} {hints : env.Hints} {cl : parse.Clique}
    (hI : ReadInv pre T hE)
    (hc : parse.Input.commit_inner pre (.Other v) = Result.ok (.Ok (), post))
    (hlog : env.Environment.log_writes pre.env = Result.ok e)
    (hrec : parse.Input.record { pre with env := e } v = Result.ok (.Ok (), mid))
    (hbd : BaseDeclOf { pre with env := e } d) (hk : d.kind = .Definition x hints)
    (hx : parse.Input.expr { pre with env := e } wa = Result.ok (.Ok x))
    (hcm : parse.Input.clique_member { pre with env := e } d all safety = Result.ok (.Ok (), mid))
    (hmid : mid = { pre with env := e, clique := some cl }) :
    ReadInv post T hE := by
  obtain ⟨wl, rfl⟩ := log_writes_env hlog
  rcases commit_inner_frame hc with hct | ⟨v', self1, nodes, lv, e', self2, written, e1, t, hct, hck, hlw', hrec',
    htw, hrw, hkh, rfl⟩
  · unfold parse.Input.commit_term at hct; cases (Prod.mk.inj (Result.ok_injective hct)).1
  unfold parse.Input.commit_term at hct
  obtain ⟨hv, rfl⟩ := Prod.mk.inj (Result.ok_injective hct)
  cases hv
  rw [hlw'] at hlog
  cases Result.ok_injective hlog
  rw [hrec] at hrec'
  cases (Prod.mk.inj (Result.ok_injective hrec')).2
  obtain ⟨hC, hWA, hT, hdc, hdefer, hclq⟩ := hI
  obtain ⟨hCw, hWAw⟩ := coupled_written (hE₀ := hE) wl hC hWA
  have hCw0 := hCw
  obtain ⟨rows, hok, hlw, hinst, hnt, hE0, -, -, -, -, hloc, -⟩ := hCw0
  obtain ⟨defs, value, hints', hk', hdefs, hcases⟩ := clique_member_ok hcm
  rw [hk] at hk'
  obtain ⟨rfl, rfl⟩ := env.Kind.Definition.inj hk'
  subst hmid
  have hcl : cl.defs = defs := by
    rcases hcases with ⟨cl', hcl', heq⟩ | ⟨sf, -, hmb⟩
    · have := congrArg parse.Input.clique heq
      simp only [Option.some.injEq] at this
      rw [this]; exact hcl'
    · have hfr := mutual_definition_block_frame (inp := { pre with env := { pre.env with written := wl }, clique := none })
        (ctx := pre.context) hok hE0 hmb
      have := congrArg parse.Input.clique hfr
      simp at this
  have hn := checkpoint_nodes hck
  have hmb := DepClosed.marksBelow hok.terms.nodesWF hdc
  obtain ⟨hokT, hinstT, hu, hcells, he1, hdc', -, -⟩ :=
    commit_rewind_ok (self1 := { pre with env := { pre.env with written := wl } })
      (self2 := { pre with env := { pre.env with written := wl }, clique := some cl }) hArc hok hok
      (ArenaExtends.refl _) hn hdc hmb htw hrw hkh
  subst he1
  obtain ⟨hCp, hWAp⟩ := coupled_rewind (pre := pre) (mid := { pre with env := { pre.env with written := wl }, clique := some cl })
    hC hCw hWAw hokT hinstT hu hcells (ArenaExtends.refl _) (ArenaExtends.refl _)
    (ArenaExtends.refl _) (fun rows' hE' => by
      have : rows' = rows := funext fun n => by
        cases h1 : rows' n with
        | none =>
          cases h2 : rows n with
          | none => rfl
          | some d2 =>
            have := (env_get_rows hE0.table n d2).mpr h2
            rw [(env_get_rows hE'.table n d2).mp this] at h1; cases h1
        | some d1 => exact ((env_get_rows hE0.table n d1).mp ((env_get_rows hE'.table n d1).mpr h1)).symm
      subst this
      exact hE0.rowsIn)
    (fun n d h => by rw [env_get_congr rfl rfl rfl]; exact h) rfl le_rfl (Or.inl rfl) (fun j hj => Or.inl hj)
    (fun s hs hg ctx hl hsg m hm =>
      (authorizedEnvCongr pre.t pre.env { pre.env with written := wl } ctx m rfl rfl rfl rfl rfl rfl).mpr hm)
  have hV := (show NoLocalViews _ from hloc).visible
  obtain ⟨hty, -⟩ := BaseDeclOf.basics (inp := { pre with env := { pre.env with written := wl } }) hT hV hnt hbd
  have hxc := expr_ok (inp := { pre with env := { pre.env with written := wl } }) hT hx
  have hcellsF : arenaCell t.scope.nodes = arenaCell pre.t.scope.nodes := funext hcells
  refine ⟨hCp, hWAp, ⟨hT.1, by rw [hu]; exact hT.2.1, hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ =>
    ⟨raw, by rw [hcellsF]; exact hraw, h0⟩⟩, hdc', hdefer, fun m hm => ?_⟩
  simp only [cliqueDefs, hcl, hdefs, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact ⟨(hclq m hm).1.of_cells hcellsF, (hclq m hm).2.of_cells hcellsF⟩
  · exact ⟨hty.of_cells hcellsF, hxc.of_cells hcellsF⟩

#print axioms readInv_clique_collect

/-- One line of a read, with the premises of its typed analogue (`parse.rs:584-604`): the closure accepted
line `k + 1` from `s` to `s'`, by one of the shapes below, and the target moves from `T` to `T'`. -/
inductive ReadStep {T0 : Type} (inst : alloc.io.read.Read T0) (k : Nat) (s : ReadState) (T : M1Target)
    (line : Slice U8) (s' : ReadState) : M1Target → Prop
  /-- A line of a common layout committed directly (`fast_line`). -/
  | fast {n : U64} {len len' : Usize} {b0 b1 b2 : ReadState → ReadState}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (some len', s'.2.1))
      (hA : AuthPremises s.2.1 s'.2.1) : ReadStep inst k s T line s' T
  /-- The metadata line, which leaves the input alone. -/
  | metadata {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {line' : Slice U8} {doc' : json.Document}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hgl : parse.Input.general_line s.2.1 s.2.2 true line' = Result.ok (.Ok (), s'.2.1, doc')) :
      ReadStep inst k s T line s' T
  /-- A theorem or safe definition of the common layout, installed by `declaration`. -/
  | fastDecl {n : U64} {len len' : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 : parse.Input} {d : env.Decl}
      {value : U32} {thm : Bool} {g₁ : GenContextC}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hfd : parse.Input.fast_declaration i2 line = Result.ok (some (d, value, thm, len')))
      (hdecl : parse.Input.declaration i2 d (some value) thm = Result.ok (.Ok (), s'.2.1))
      (hjobs : i2.jobs.val.length < 2 ^ 32 - 1) (hP : RowPremises i2 s'.2.1 T g₁) :
      ReadStep inst k s T line s' { T with g := g₁ }
  /-- A name, universe or expression record. -/
  | term {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 : parse.Input} {r : ingest.Record}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hr : (∃ id pf part, r = .Name id pf part) ∨ (∃ id lv, r = .Level id lv) ∨ (∃ id ex, r = .Expr id ex))
      (hc : parse.Input.commit i2 r = Result.ok (.Ok (), s'.2.1)) (hA' : AuthPremises i2 s'.2.1) :
      ReadStep inst k s T line s' T
  /-- A constant record that installs its declaration. -/
  | const {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 mid : parse.Input} {v w : json.Value}
      {e : env.Environment} {d : env.Decl} {value : Option U32} {thm : Bool} {g₁ : GenContextC}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e)
      (hrec : parse.Input.record { i2 with env := e } v = Result.ok (.Ok (), mid))
      (hcd : ConstDecl { i2 with env := e } w d value)
      (hdecl : parse.Input.declaration { i2 with env := e } d value thm = Result.ok (.Ok (), mid))
      (hjobs : i2.jobs.val.length < 2 ^ 32 - 1) (hP : RowPremises { i2 with env := e } mid T g₁) :
      ReadStep inst k s T line s' { T with g := g₁ }

  /-- The quotient type `Quot`, with the premises of the typed `declareQuotType`. -/
  | quotType {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 inp inp' m1 : parse.Input}
      {v w : json.Value} {e : env.Environment} {kindStr : Str} {qs : String} {decl : env.Decl}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e) (hinp : inp = { i2 with env := e })
      (hrec : parse.Input.record inp v = Result.ok (.Ok (), inp')) (hroot : i2.root = false)
      (hq : quotient.add inp w = Result.ok (.Ok (), m1))
      (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hinto : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok qs)
      (hbd : parse.Input.base_decl inp w (.Quot qs) = Result.ok (.Ok decl))
      (hqd : quotient.declare inp decl kindStr = Result.ok (.Ok (), m1)) (hsEq : qs = "type")
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (ηeq : Head T.ζ (.inductive Eq.sig))
      (hEqBlock : (T.E.get ηeq).block = Eq.block)
      (hndNew : decl.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T.ζ decl.params.val.length 0)
      (htyD : ExprDenotes T.E .all T.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        decl.params.val hndNew .nil (fun _ => none) decl.ty ty₀)
      (htyP : ExprProjTeleOK T.E T.B (arenaCell inp.t.scope.nodes) decl.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node decl.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
              else T.B.support sp = none
            | none => T.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T.B.resolve cname = some occ → T.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T.E.snoc (.quot ηeq)) T.pre.step)
      (hext : BindingTableExtends T.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head T.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (T.E.snoc (.quot ηeq)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T.E η, T.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.quotTy .here))
      (hBResNew : B₁.resolve decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T.B.resolve n = some occ) ∨
        (n = decl.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr (T.ζ.snoc .quot) 0 0,
          litC (T.E.snoc (.quot ηeq)) B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T.ζ 0 0, litC T.E T.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T.B.resolve cname = some occ ∧ T.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = decl.params.val.length),
        ∃ H : HeadSpec (T.ζ.snoc .quot) ℓ,
          quotHeadSpec (T.E.snoc (.quot ηeq)) .here .type ls = some H ∧
          ((T.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
            (ty₀.map (.step .refl)){fun i : Param decl.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ))
      (hPropProj : ∀ hE₁ : EnvWF (T.E.snoc (.quot ηeq)),
        PropProjMotiveOK (LogicalWorld.mk _ (T.E.snoc (.quot ηeq)) hE₁ T.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      ReadStep inst k s T line s' ⟨g₁, K₁, _, T.E.snoc (.quot ηeq), T.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  /-- A member of the quotient package, with the premises of the typed `declareQuotMember`. -/
  | quotMember {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 inp inp' m1 : parse.Input}
      {v w : json.Value} {e : env.Environment} {kindStr : Str} {qs : String} {dName : U32}
      {dParams : alloc.vec.Vec U32} {dTy : U32} {dKind : env.Kind} {dUns dPart : Bool}
      {dId : Option (alloc.sync.Arc env.Identity)}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e) (hinp : inp = { i2 with env := e })
      (hrec : parse.Input.record inp v = Result.ok (.Ok (), inp')) (hroot : i2.root = false)
      (hq : quotient.add inp w = Result.ok (.Ok (), m1))
      (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hinto : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok qs)
      (hbd : parse.Input.base_decl inp w (.Quot qs) = Result.ok (.Ok ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩))
      (hqd : quotient.declare inp ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩ kindStr = Result.ok (.Ok (), m1))
      (hks : kindStr = toStr qs)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (η : Head T.ζ .quot) (rcNew : RoleCoord (ζ := T.ζ))
      (hqRole : ∀ s, (kindStr = toStr s →
        (s = "type" → rcNew = .quotTy η) ∧ (s = "ctor" → rcNew = .quotMk η) ∧
        (s = "lift" → rcNew = .quotLift η) ∧ (s = "ind" → rcNew = .quotInd η)))
      (hrcKind : ∃ qk : KQuotKind,
        (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
        (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
      (hndNew : dParams.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T.ζ dParams.val.length 0)
      (htyD : ExprDenotes T.E .all T.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        dParams.val hndNew .nil (fun _ => none) dTy ty₀)
      (htyP : ExprProjTeleOK T.E T.B (arenaCell inp.t.scope.nodes) dTy ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node dTy) n → W.decl n = some d → d.Safe →
          ∃ occ, T.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
              else T.B.support sp = none
            | none => T.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T.B.resolve cname = some occ → T.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable T.E T.pre)
      (hext : BindingTableExtends T.B B₁ .refl)
      (hdecInj : ∀ {ι : IndSig} (ηi : Head T.ζ (.inductive ι))
        (dec₁ : IndBlockDecor T.E (ηi.map .refl)),
        B₁.indDecor (ηi.map .refl) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T.E ηi, T.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
      (hcoNew : B₁.coord occNew = some rcNew)
      (hBResNew : B₁.resolve dName = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T.B.resolve n = some occ) ∨
        (n = dName ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr T.ζ 0 0,
          litC T.E B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T.ζ 0 0, litC T.E T.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map .refl))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T.B.resolve cname = some occ ∧ T.B.coord occ = some rc₀ ∧ rc = rc₀.map .refl)
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dParams.val.length) (qk : KQuotKind),
        ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
         (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
        ∃ H : HeadSpec T.ζ ℓ,
          quotHeadSpec T.E η qk ls = some H ∧
          (T.E[.nil] ⊢ H.type ≡
            ty₀{fun i : Param dParams.val.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
      ReadStep inst k s T line s' ⟨g₁, K₁, T.ζ, T.E, T.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩

  /-- A definition record collected into the open mutual block. -/
  | cliqueCollect {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 mid : parse.Input}
      {v : json.Value} {e : env.Environment} {d : env.Decl} {all : alloc.vec.Vec U32} {safety : declaration.Safety}
      {wa : json.Value} {x : U32} {hints : env.Hints} {cl : parse.Clique}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e)
      (hrec : parse.Input.record { i2 with env := e } v = Result.ok (.Ok (), mid))
      (hbd : BaseDeclOf { i2 with env := e } d) (hk : d.kind = .Definition x hints)
      (hx : parse.Input.expr { i2 with env := e } wa = Result.ok (.Ok x))
      (hcm : parse.Input.clique_member { i2 with env := e } d all safety = Result.ok (.Ok (), mid))
      (hmid : mid = { i2 with env := e, clique := some cl }) :
      ReadStep inst k s T line s' T

/-- A read of the lines `ls`, numbered from `k + 1` on, with the premises of each line. -/
inductive ReadTrace {T0 : Type} (inst : alloc.io.read.Read T0) :
    Nat → ReadState → M1Target → List (Slice U8) → ReadState → M1Target → Prop
  | nil {k : Nat} {s : ReadState} {T : M1Target} : ReadTrace inst k s T List.nil s T
  | cons {k : Nat} {s s₁ s' : ReadState} {T T₁ T' : M1Target} {line : Slice U8} {ls : List (Slice U8)} :
      ReadStep inst k s T line s₁ T₁ → ReadTrace inst (k + 1) s₁ T₁ ls s' T' → ReadTrace inst k s T (line :: ls) s' T'

theorem ReadStep.call {T0 : Type} {inst : alloc.io.read.Read T0} {k : Nat} {s s' : ReadState} {T T' : M1Target}
    {line : Slice U8} (h : ReadStep inst k s T line s' T') :
    ∃ (n : U64) (len : Usize) (b0 b1 b2 : ReadState → ReadState), n.val = k + 1 ∧
      parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2) := by
  cases h <;> exact ⟨_, _, _, _, _, ‹_›, ‹_›⟩

/-- The closure is a function: a trace of the stream's lines ends where the run of `ingest::lines` does. -/
theorem ReadTrace.run_eq {T0 : Type} {inst : alloc.io.read.Read T0} {k : Nat} {s s' s'' : ReadState}
    {T T' : M1Target} {ls : List (Slice U8)} (h : ReadTrace inst k s T ls s' T') (hr : LinesFrom inst k s ls s'') :
    s'' = s' := by
  induction h generalizing s'' with
  | nil => cases hr; rfl
  | cons hs _ ih =>
    cases hr with
    | cons hn' hc' hr' =>
      obtain ⟨n, len, b0, b1, b2, hn, hc⟩ := hs.call
      have hnn : n = _ := UScalar.eq_of_val_eq (hn.trans hn'.symm)
      subst hnn
      rw [hc] at hc'
      obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hc')
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact ih hr'

/-- A line that adds no logical entry moves the logical world by the identity step. -/
theorem readStep_inert {pre post : parse.Input} {T : M1Target} {g₁ : GenContextC} {hE : EnvWF T.E}
    (hI : ReadInv post { T with g := g₁ } hE) :
    ∃ hE' : EnvWF ({ T with g := g₁ } : M1Target).E, ReadInv post { T with g := g₁ } hE' ∧
      Nonempty (Σ' st : DeclStreamStep (T.toCheckedWorld pre hE) (({ T with g := g₁ } : M1Target).toCheckedWorld post hE'),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) :=
  ⟨hE, hI, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hI.2.1⟩, .refl⟩⟩⟩

/-- One line keeps the read invariant, and the logical world moves by a declaration-stream step. -/
theorem ReadStep.sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw) {T0 : Type}
    {inst : alloc.io.read.Read T0} {k : Nat} {s s' : ReadState} {T T' : M1Target} {line : Slice U8}
    {hE : EnvWF T.E} (h : ReadStep inst k s T line s' T') (hI : ReadInv s.2.1 T hE) :
    ∃ hE' : EnvWF T'.E, ReadInv s'.2.1 T' hE' ∧
      Nonempty (Σ' st : DeclStreamStep (T.toCheckedWorld s.2.1 hE) (T'.toCheckedWorld s'.2.1 hE'),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  cases h with
    | fast _ _ hfl hA => exact readStep_inert (g₁ := T.g) (readInv_fast_line hI hfl hA)
    | metadata _ _ hgl =>
      rcases general_line_accepted hgl with ⟨-, heq⟩ | ⟨hf, -⟩
      · exact readStep_inert (g₁ := T.g) (by rw [heq]; exact hI)
      · cases hf
    | @fastDecl n len len' b0 b1 b2 i2 d value thm g₁ _ _ hfl hA hfd hdecl hjobs hP =>
      have hI2 := readInv_fast_line hI hfl hA
      have hI20 := hI2
      obtain ⟨⟨rows, -, -, -, hnt, -, -, -, -, -, hloc, -⟩, -, hT, -, -, hclq⟩ := hI20
      obtain ⟨hty, hnm, hval, -, -, -, hk⟩ := fast_declaration_ok hT (show NoLocalViews _ from hloc).visible hfd
      obtain ⟨key, hkey⟩ := hnm
      have hNamed : d.name.val < arenaLen i2.env.names := by
        rw [hnt.2.2.1]; exact arenaCell_some_lt hnt.2.1 hkey
      exact readStep_inert (readInv_declaration hbv hI2 hjobs
        (by rcases hk with ⟨hk, -⟩ | ⟨hints, hk, -⟩
            · exact .inr (.inr hk)
            · exact .inr (.inl ⟨_, hints, hk, rfl⟩))
        hNamed hty (fun v hv => by cases hv; exact hval) hdecl hP).1
    | term _ _ hfl hA hr hc hA' =>
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      rcases commit_inner_frame hci with hct | ⟨v, self1, nodes, lv, e, self2, written, e1, t, hct, -⟩
      · rcases commit_term_accepted hct with ⟨_, _, _, -, -, hnr⟩ | ⟨_, _, -, -, hlr⟩ | ⟨_, _, -, -, hxr⟩ |
          ⟨_, -, hnone, -⟩
        · exact readStep_inert (g₁ := T.g) (readInv_name_record hI2 hnr hA')
        · exact readStep_inert (g₁ := T.g) (readInv_level_record hI2 hlr hA')
        · exact readStep_inert (g₁ := T.g) (readInv_expr_record hI2 hxr hA')
        · cases hnone
      · rcases commit_term_accepted hct with ⟨_, _, _, -, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, hro, -, -⟩
        · cases h
        · cases h
        · cases h
        · rcases hr with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hro
    | const _ _ hfl hA hc hlog hrec hcd hdecl hjobs hP =>
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      exact readStep_inert (readInv_const_record hbv hArc hI2 hjobs hci hlog hrec hcd hdecl hP)

    | quotType _ _ hfl hA hc hlog hinp hrec hroot hq hfp hinto hbd hqd hsEq hStoreAuth ηeq hEqBlock hndNew occNew ty₀
        htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
        hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy hPropProj =>
      subst hinp
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      obtain ⟨hdk, -⟩ := base_decl_ok hbd
      unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
        alloc.string.String.Insts.CoreConvertFromShared0Str.from at hinto
      have hStrEq := strOfString_stringOfStr hinto
      obtain ⟨hE₁, hI₁, ⟨⟨st, hst⟩⟩⟩ := readStep_quot
        (T₁ := ⟨g₁, K₁, _, T.E.snoc (.quot ηeq), T.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩)
        hArc hI2 hroot hci hlog hrec hq hfp hStoreAuth (fun hC hWA =>
        quot_type_step hE hC hWA hroot hdk hsEq hStrEq hqd hfp hStoreAuth ηeq hEqBlock hndNew occNew ty₀ htyD htyP
          gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot
          hSpellings hKnown hReservedStep hNatStep hHeadTy hPropProj)
      exact ⟨hE₁, hI₁, ⟨⟨⟨st.stepPre, st.preEq, fun _ => st.preserves hI2.2.1⟩, hst⟩⟩⟩
    | quotMember _ _ hfl hA hc hlog hinp hrec hroot hq hfp hinto hbd hqd hks hStoreAuth η rcNew hqRole hrcKind hndNew
        occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew
        hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy =>
      subst hinp
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      obtain ⟨hdk, -⟩ := base_decl_ok hbd
      unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
        alloc.string.String.Insts.CoreConvertFromShared0Str.from at hinto
      have hStrEq := strOfString_stringOfStr hinto
      obtain ⟨hE₁, hI₁, ⟨⟨st, hst⟩⟩⟩ := readStep_quot
        (T₁ := ⟨g₁, K₁, T.ζ, T.E, T.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩)
        hArc hI2 hroot hci hlog hrec hq hfp hStoreAuth (fun hC hWA =>
        ⟨hE, quot_member_step hE hC hWA hroot hdk hks hStrEq hqd hfp hStoreAuth η rcNew hqRole hrcKind hndNew occNew
          ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
          hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy⟩)
      exact ⟨hE₁, hI₁, ⟨⟨⟨st.stepPre, st.preEq, fun _ => st.preserves hI2.2.1⟩, hst⟩⟩⟩

    | cliqueCollect _ _ hfl hA hc hlog hrec hbd hk hx hcm hmid =>
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      exact readStep_inert (g₁ := T.g) (readInv_clique_collect hArc hI2 hci hlog hrec hbd hk hx hcm hmid)

#print axioms ReadStep.sound

/-- A declaration stream with a step in front. -/
def DeclStream.cons {S₀ S₁ S₂ : CheckedWorld} (st : DeclStreamStep S₀ S₁) : DeclStream S₁ S₂ → DeclStream S₀ S₂
  | .nil _ => .snoc (.nil _) st
  | .snoc tr st' => .snoc (DeclStream.cons st tr) st'

theorem DeclStream.AllStepOK.cons {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop} {S₀ S₁ S₂ : CheckedWorld}
    {st : DeclStreamStep S₀ S₁} (hst : Env.Prefix.ForallEnv p st.stepPre) :
    ∀ {tr : DeclStream S₁ S₂}, DeclStream.AllStepOK p tr → DeclStream.AllStepOK p (DeclStream.cons st tr)
  | .nil _, _ => .snoc (.nil _) hst
  | .snoc _ _, .snoc hprev hp => .snoc (DeclStream.AllStepOK.cons hst hprev) hp

/-- A read of lines keeps the read invariant and moves the logical world by a declaration stream. -/
theorem ReadTrace.sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw) {T0 : Type}
    {inst : alloc.io.read.Read T0} {k : Nat} {s s' : ReadState} {T T' : M1Target} {ls : List (Slice U8)}
    (h : ReadTrace inst k s T ls s' T') {hE : EnvWF T.E} (hI : ReadInv s.2.1 T hE) :
    ∃ hE' : EnvWF T'.E, ReadInv s'.2.1 T' hE' ∧
      Nonempty (Σ' tr : DeclStream (T.toCheckedWorld s.2.1 hE) (T'.toCheckedWorld s'.2.1 hE'),
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) := by
  induction h with
  | nil => exact ⟨hE, hI, ⟨⟨.nil _, .nil _⟩⟩⟩
  | cons hs _ ih =>
    obtain ⟨hE₁, hI₁, ⟨⟨st, hst⟩⟩⟩ := hs.sound hbv hArc hI
    obtain ⟨hE', hI', ⟨⟨tr, htr⟩⟩⟩ := ih hI₁
    exact ⟨hE', hI', ⟨⟨DeclStream.cons st tr, DeclStream.AllStepOK.cons hst htr⟩⟩⟩

#print axioms ReadTrace.sound

end Layered.Check
