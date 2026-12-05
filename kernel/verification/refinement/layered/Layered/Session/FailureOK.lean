import Layered.Session.CheckerRun
import Layered.Check.QuoteInv
import Layered.Check.IntoDecl

/-!
# What a refusal carries

An engine refusal is a `Failure`. A pending diagnostic records the engine's diagnostic state when it was raised, a kind holding the values and environments the message reads, and, for every binder it passed on the way out, the binder's state and domain. `nbe::diagnostic::exception` reads these back: it restores each recorded state and quotes or evaluates the recorded payload there. `FailureOK` is the payload invariant this needs: every recorded value and environment reads in the store, below the depth recorded with it, with an origin the checker's context allows. It is stated against the engine's current store and ghost, and engine growth keeps it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Check Layered.Nbe Layered.Nbe.Physical

namespace Layered.Session

/-- A recorded value reads in the store, below the depth recorded with it, with an allowed origin. -/
def ValAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) (v : nbe.V) : Prop :=
  ∃ a, ReadsVal R v a ∧ a.Below d.val ∧ (G.handles.val v).Allows Δ

/-- A recorded environment reads in the store, below the depth recorded with it, with an allowed origin. -/
def EnvAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) (env : nbe.EnvId) : Prop :=
  ∃ σ, EnvRep R env σ ∧ σ.Below d.val ∧ (G.handles.env env).Allows Δ

/-- The payload of a diagnostic expression. A source term is a node of the terms, whose arena has `N` cells. -/
def ExprAt (G : Ghost) (Δ : Ctx) (R : Rd) (N : Nat) (d : U32) : nbe.diagnostic.DiagnosticExpr → Prop
  | .Value v => ValAt G Δ R d v
  | .Source env e => EnvAt G Δ R d env ∧ e.val < N
  | .Application f a => ValAt G Δ R d f ∧ ValAt G Δ R d a
  | .Projection v _ _ => ValAt G Δ R d v

/-- The payload of a recorded type: a value, or a source term in an environment. -/
def TyAt (G : Ghost) (Δ : Ctx) (R : Rd) (N : Nat) (d : U32) : nbe.Ty → Prop
  | .Value v => ValAt G Δ R d v
  | .Term env e => EnvAt G Δ R d env ∧ e.val < N

/-- The payload of a diagnostic kind. A mismatch also records the application term it walks. -/
def KindAt (G : Ghost) (Δ : Ctx) (R : Rd) (N : Nat) (d : U32) : nbe.diagnostic.DiagnosticKind → Prop
  | .Mismatch m => ValAt G Δ R d m.dom ∧ ValAt G Δ R d m.at ∧ TyAt G Δ R N d m.fn_type ∧ EnvAt G Δ R d m.env ∧
      m.e.val < N
  | .FunExpected x _ => ExprAt G Δ R N d x
  | .TypeExpected x => ExprAt G Δ R N d x
  | .InvalidProj x _ => ExprAt G Δ R N d x
  | .ExprTypeMismatch a b => ValAt G Δ R d a ∧ ValAt G Δ R d b
  | .LetTypeMismatch _ a b => ValAt G Δ R d a ∧ ValAt G Δ R d b
  | .AppTypeMismatch x ty v => ExprAt G Δ R N d x ∧ TyAt G Δ R N d ty ∧ ValAt G Δ R d v

/-- Every value, environment and source term a failure records reads at the depth recorded with it. -/
def FailureOK (G : Ghost) (Δ : Ctx) (R : Rd) (N : Nat) : nbe.Failure → Prop
  | .Error _ => True
  | .Diagnostic p => KindAt G Δ R N p.state.d p.kind ∧ ∀ b ∈ p.binders.val, ValAt G Δ R b.1.d b.2.1

/-- `FailureOK` against an engine: its store, ghost and terms. -/
abbrev FailureAt (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (f : nbe.Failure) : Prop :=
  FailureOK G Δ (EngineRd en) (Leap.EndStatement.arenaLen en.t.scope.nodes) f

/-! ### Engine growth keeps the payload -/

section Mono

variable {G G' : Ghost} {Δ : Ctx} {R R' : Rd} {N N' : Nat} {d : U32}

theorem ValAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) {v : nbe.V} :
    ValAt G Δ R d v → ValAt G' Δ R' d v := fun ⟨a, hr, hb, ho⟩ =>
  ⟨a, hr.mono hx, hb, by rw [hg.valOrigin hr]; exact ho⟩

theorem EnvAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) {env : nbe.EnvId} :
    EnvAt G Δ R d env → EnvAt G' Δ R' d env := fun ⟨σ, hr, hb, ho⟩ =>
  ⟨σ, hr.mono hx, hb, by rw [hg.envOrigin hr]; exact ho⟩

theorem ExprAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e : U32, e.val < N → e.val < N') :
    ∀ {x : nbe.diagnostic.DiagnosticExpr}, ExprAt G Δ R N d x → ExprAt G' Δ R' N' d x
  | .Value _, h => ValAt.mono hx hg h
  | .Source _ _, h => ⟨EnvAt.mono hx hg h.1, hn _ h.2⟩
  | .Application _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .Projection _ _ _, h => ValAt.mono hx hg h

theorem TyAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e : U32, e.val < N → e.val < N') :
    ∀ {ty : nbe.Ty}, TyAt G Δ R N d ty → TyAt G' Δ R' N' d ty
  | .Value _, h => ValAt.mono hx hg h
  | .Term _ _, h => ⟨EnvAt.mono hx hg h.1, hn _ h.2⟩

theorem KindAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e : U32, e.val < N → e.val < N') :
    ∀ {k : nbe.diagnostic.DiagnosticKind}, KindAt G Δ R N d k → KindAt G' Δ R' N' d k
  | .Mismatch _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2.1, TyAt.mono hx hg hn h.2.2.1,
      EnvAt.mono hx hg h.2.2.2.1, hn _ h.2.2.2.2⟩
  | .FunExpected _ _, h => ExprAt.mono hx hg hn h
  | .TypeExpected _, h => ExprAt.mono hx hg hn h
  | .InvalidProj _ _, h => ExprAt.mono hx hg hn h
  | .ExprTypeMismatch _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .LetTypeMismatch _ _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .AppTypeMismatch _ _ _, h => ⟨ExprAt.mono hx hg hn h.1, TyAt.mono hx hg hn h.2.1, ValAt.mono hx hg h.2.2⟩

theorem FailureOK.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hn : ∀ e : U32, e.val < N → e.val < N') :
    ∀ {f : nbe.Failure}, FailureOK G Δ R N f → FailureOK G' Δ R' N' f
  | .Error _, _ => trivial
  | .Diagnostic _, h => ⟨KindAt.mono hx hg hn h.1, fun b hb => ValAt.mono hx hg (h.2 b hb)⟩

/-- An engine post-state keeps the payload of every failure raised before it. -/
theorem FailureAt.post {W : World} {en en' : nbe.Engine} {f : nbe.Failure} (hp : EnginePost W G Δ en en' G')
    (h : FailureAt G Δ en f) : FailureAt G' Δ en' f :=
  FailureOK.mono (N' := Leap.EndStatement.arenaLen en'.t.scope.nodes) hp.ext hp.ghost (fun _ he => by rw [hp.sameT]; exact he) h

/-- A quoting step keeps the payload of every failure raised before it. -/
theorem FailureAt.quote {rows : U32 → Option env.Decl} {en en' : nbe.Engine} {f : nbe.Failure}
    (hp : QuotePost rows G Δ en en' G') (ho : OuterOK rows en) (h : FailureAt G Δ en f) : FailureAt G' Δ en' f :=
  FailureOK.mono (N' := Leap.EndStatement.arenaLen en'.t.scope.nodes) hp.ext hp.ghost (fun _ he => hp.lt ho he) h

end Mono

/-! ### Raising and propagating a refusal -/

/-- A diagnostic raised over a payload that reads at the engine's depth records its payload. -/
theorem diagnostic_failureOK {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {f : nbe.Failure} (hk : KindAt G Δ (EngineRd en) (Leap.EndStatement.arenaLen en.t.scope.nodes) en.d kind)
    (h : nbe.diagnostic.Engine.diagnostic en kind = Result.ok f) : FailureAt G Δ en f := by
  unfold nbe.diagnostic.Engine.diagnostic nbe.diagnostic.Engine.diagnostic_state at h
  simp only [bind_ok] at h
  cases Result.ok_injective h
  exact ⟨hk, fun b hb => by simp [alloc.vec.Vec.new] at hb⟩

/-- Leaving a binder records its state and domain on a pending diagnostic. -/
theorem binder_failure_failureOK {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f f' : nbe.Failure} {dom : nbe.V}
    (hf : FailureAt G Δ en f) (hdom : ValAt G Δ (EngineRd en) en.d dom)
    (h : nbe.diagnostic.Engine.binder_failure en f dom = Result.ok f') : FailureAt G Δ en f' := by
  unfold nbe.diagnostic.Engine.binder_failure at h
  cases f with
  | Error _ => cases Result.ok_injective h; trivial
  | Diagnostic p =>
    simp only [nbe.diagnostic.Engine.diagnostic_state, bind_ok] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨hf.1, fun b hb => ?_⟩
    rw [vec_push_val hv] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hf.2 b hb
    · obtain rfl := List.mem_singleton.mp hb
      exact hdom

/-- Naming the binder of the last recorded domain keeps the payload. -/
theorem source_binder_failureOK {G : Ghost} {Δ : Ctx} {R : Rd} {N : Nat} {f f' : nbe.Failure} {binder : U32}
    (hf : FailureOK G Δ R N f) (h : nbe.diagnostic.source_binder f binder = Result.ok f') :
    FailureOK G Δ R N f' := by
  unfold nbe.diagnostic.source_binder at h
  cases f with
  | Error _ => cases Result.ok_injective h; trivial
  | Diagnostic p =>
    simp only at h
    split at h
    · obtain ⟨i, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨⟨ds, v, o⟩, back⟩, hidx, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hold : (ds, v, o) ∈ p.binders.val := List.mem_of_getElem? (vec_index_mut_val hidx).1
      refine ⟨hf.1, fun b hb => ?_⟩
      rcases vec_index_mut_mem hidx _ b hb with rfl | hb
      · exact hf.2 (ds, v, o) hold
      · exact hf.2 b hb
    · cases Result.ok_injective h
      exact hf

/-! ### Reading a refusal back -/

/-- The diagnostic state of an engine. -/
def stateOf (en : nbe.Engine) : nbe.diagnostic.DiagnosticState :=
  { d := en.d, depth := en.depth, eager := en.eager, probe := en.probe, aborted := en.aborted }

/-- An engine at a recorded diagnostic state. -/
def ctl (st : nbe.diagnostic.DiagnosticState) (en : nbe.Engine) : nbe.Engine :=
  { en with eager := st.eager, d := st.d, depth := st.depth, probe := st.probe, aborted := st.aborted }

theorem ctl_ctl (s s' : nbe.diagnostic.DiagnosticState) (en : nbe.Engine) : ctl s (ctl s' en) = ctl s en := rfl

theorem ctl_stateOf (en : nbe.Engine) : ctl (stateOf en) en = en := rfl

theorem restore_eq {en en' : nbe.Engine} {st : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en st = Result.ok en') : en' = ctl st en := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  exact (Result.ok_injective h).symm

theorem state_eq {en : nbe.Engine} {st : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.diagnostic_state en = Result.ok st) : st = stateOf en := by
  unfold nbe.diagnostic.Engine.diagnostic_state at h
  exact (Result.ok_injective h).symm

theorem Inv.atState {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (st : nbe.diagnostic.DiagnosticState)
    (hinv : Inv W G Δ en) : Inv W G Δ (ctl st en) :=
  have hx : StoreExtends (EngineRd en) (EngineRd (ctl st en)) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
    levels := hinv.levels
    clearable := hinv.clearable
    localEvalClearable := hinv.localEvalClearable
    cache := hinv.cache
    valsRead := hinv.valsRead
    envsRead := hinv.envsRead
    envOrigin := hinv.envOrigin
    valsClass := hinv.valsClass
    closureOrigin := hinv.closureOrigin
    neuOrigin := hinv.neuOrigin
    localHead := hinv.localHead
    frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
    localEval := hinv.localEval
    trialEvals := hinv.trialEvals
    spinesPos := hinv.spinesPos
    extra := hinv.extra.mono hx (.refl _ _) }

theorem OuterOK.atState {rows : U32 → Option env.Decl} {en : nbe.Engine} (st : nbe.diagnostic.DiagnosticState)
    (ho : OuterOK rows en) : OuterOK rows (ctl st en) :=
  ⟨ho.store, ho.levels, ho.inst, ho.nodes, ho.metas, ho.env, ho.known, ho.nat⟩

theorem QuotePost.atState {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (st : nbe.diagnostic.DiagnosticState) (h : QuotePost rows G Δ en en' G') :
    QuotePost rows G Δ (ctl st en) (ctl st en') G' :=
  ⟨Inv.atState st h.inv, OuterOK.atState st h.outer, h.ext, h.ghost, h.xN, h.xL, h.env, h.context, h.known, h.locals,
    rfl, h.wx, h.meta, h.generation, h.native, h.verdictKnown⟩

/-- What reading a pending diagnostic back needs of the engine's quoting and of building the message: run at a
restored state over a payload that reads there, each extends the engine, and a refusal it returns carries a
payload of its own. -/
structure ReadbackSpecs (rows : U32 → Option env.Decl) : Prop where
  quote : ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ValAt G Δ (EngineRd en) en.d v →
    nbe.Engine.quote en v = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f
  build : ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {kind : nbe.diagnostic.DiagnosticKind}
    {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en → KindAt G Δ (EngineRd en) (Leap.EndStatement.arenaLen en.t.scope.nodes) en.d kind →
    nbe.diagnostic.build_diagnostic en kind = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- The binder loop of `exception` (`diagnostic.rs:296-325`): at each recorded binder it restores the binder's
state; while the message builds it quotes the domain there, and once a refusal has replaced the message it records
the binder on that refusal. -/
theorem exception_binders_frame {rows : U32 → Option env.Decl} (hs : ReadbackSpecs rows) {Δ : Ctx}
    {en : nbe.Engine} (ds saved : nbe.diagnostic.DiagnosticState) (e : env.Environment) (c : synthetic.Context)
    (sn : Slice expr_ast.Node) (sm : Slice scope_backend.Meta) (e1 : env.Environment) (c1 : synthetic.Context)
    (sn2 : Slice expr_ast.Node) (sm2 : Slice scope_backend.Meta) (e2 : env.Environment) (c2 : synthetic.Context) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32))
      (engine : nbe.Engine) (result : core.result.Result (error_ast.Error error.Diagnostic) nbe.Failure) out,
      nbe.diagnostic.exception_loop0_loop0 iter engine ds saved result e c sn sm e1 c1 sn2 sm2 e2 c2 =
        Result.ok out →
      ∀ G0 G, QuotePost rows G0 Δ en (ctl (stateOf en) engine) G →
        (∀ b ∈ iter.val, ValAt G Δ (EngineRd engine) b.1.d b.2.1) →
        (∀ f, result = .Err f → FailureAt G Δ engine f) →
        ∃ G', QuotePost rows G0 Δ en (ctl (stateOf en) out.1) G' ∧
          ∀ f, out.2 = .Err f → FailureAt G' Δ out.1 f := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter engine result out h G0 G hqp hbs hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases intoIter_next hn with ⟨rfl, -⟩ | ⟨⟨st, dom, binder⟩, rfl, he⟩
  · cases Result.ok_injective h
    exact ⟨G, hqp, hres⟩
  · simp only at h
    obtain ⟨engine1, hr1, h⟩ := bind_eq_ok h
    cases restore_eq hr1
    have hb0 : ValAt G Δ (EngineRd engine) st.d dom := hbs (st, dom, binder) (by rw [he]; exact .head _)
    have hinvS : Inv (engineWorld (ctl st engine)) G Δ (ctl st engine) := by
      have := Inv.atState (en := ctl (stateOf en) engine) st hqp.inv
      exact this
    have hoS : OuterOK rows (ctl st engine) := by
      have := OuterOK.atState (en := ctl (stateOf en) engine) st hqp.outer
      exact this
    obtain ⟨⟨e3, iter2, result1⟩, hstep, hrec⟩ := bind_eq_ok h
    have key : ∃ G1, QuotePost rows G Δ (ctl st engine) e3 G1 ∧ iter2 = iter1 ∧
        ∀ f, result1 = .Err f → FailureAt G1 Δ e3 f := by
      cases result with
      | Ok error1 =>
        obtain ⟨⟨o1, back⟩, -, hstep⟩ := bind_eq_ok hstep
        obtain ⟨⟨engine2, r⟩, hq, hstep⟩ := bind_eq_ok hstep
        cases Result.ok_injective hstep
        split at hq
        · obtain ⟨⟨r1, engine3⟩, hquote, hq⟩ := bind_eq_ok hq
          obtain ⟨G1, hp, hf⟩ := hs.quote hinvS hoS hb0 hquote
          cases r1 with
          | Ok ty =>
            iterate 3 obtain ⟨_, _, hq⟩ := bind_eq_ok hq
            cases Result.ok_injective hq
            exact ⟨G1, hp, rfl, fun f hf' => by cases hf'⟩
          | Err failure =>
            cases Result.ok_injective hq
            exact ⟨G1, hp, rfl, fun f hf' => by cases hf'; exact hf _ rfl⟩
        · cases Result.ok_injective hq
          exact ⟨G, QuotePost.refl hinvS hoS, rfl, fun f hf' => by cases hf'⟩
      | Err failure =>
        obtain ⟨failure1, hbf, hstep⟩ := bind_eq_ok hstep
        have hf1 := binder_failure_failureOK (en := ctl st engine) (hres failure rfl) hb0 hbf
        cases binder with
        | none =>
          cases Result.ok_injective hstep
          exact ⟨G, QuotePost.refl hinvS hoS, rfl, fun f hf' => by cases hf'; exact hf1⟩
        | some binder1 =>
          obtain ⟨failure2, hsb, hstep⟩ := bind_eq_ok hstep
          cases Result.ok_injective hstep
          exact ⟨G, QuotePost.refl hinvS hoS, rfl, fun f hf' => by cases hf'; exact source_binder_failureOK hf1 hsb⟩
    obtain ⟨G1, hp, rfl, hf1⟩ := key
    have hqp1 : QuotePost rows G0 Δ en (ctl (stateOf en) e3) G1 := by
      have := QuotePost.atState (en := ctl st engine) (stateOf en) hp
      exact hqp.trans this
    exact ih _ e3 result1 out hrec G0 G1 hqp1
      (fun b hb => ValAt.mono hp.ext hp.ghost (hbs b (by rw [he]; exact .tail _ hb))) hf1

/-- `exception` (`diagnostic.rs:285-334`) on a refusal whose payload reads where it was recorded: it builds the
message at the recorded state, records the binders, restores the engine's own state, and starts over on a
replacement refusal. The engine it returns extends the one it was given. -/
theorem exception_frame {rows : U32 → Option env.Decl} (hs : ReadbackSpecs rows) {Δ : Ctx} :
    ∀ (e : nbe.Engine) (f : nbe.Failure) (e1 : env.Environment) (c : synthetic.Context) out,
      nbe.diagnostic.exception_loop0 e f e1 c = Result.ok out →
      ∀ G, Inv (engineWorld e) G Δ e → OuterOK rows e → FailureAt G Δ e f →
        ∃ G', QuotePost rows G Δ e out.2 G' := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih e f e1 c out h G hinv ho hf
  obtain ⟨sres, hsres, h⟩ := bind_eq_ok h
  cases f with
  | Error err =>
    cases Result.ok_injective hsres
    cases Result.ok_injective h
    exact ⟨G, .refl hinv ho⟩
  | Diagnostic p =>
    simp only at hsres
    obtain ⟨saved, hsv, hsres⟩ := bind_eq_ok hsres
    cases state_eq hsv
    obtain ⟨engine, hre, hsres⟩ := bind_eq_ok hsres
    cases restore_eq hre
    obtain ⟨⟨result, engine1⟩, hb, hsres⟩ := bind_eq_ok hsres
    obtain ⟨G1, hp1, hr1⟩ := hs.build (Inv.atState p.state hinv) (OuterOK.atState p.state ho) hf.1 hb
    obtain ⟨iter, hit, hsres⟩ := bind_eq_ok hsres
    have hiv : iter.val = p.binders.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hit
      cases Result.ok_injective hit
      rfl
    obtain ⟨⟨e2, result1⟩, hloop, hsres⟩ := bind_eq_ok hsres
    obtain ⟨engine2, hre2, hsres⟩ := bind_eq_ok hsres
    cases restore_eq hre2
    have hqp1 : QuotePost rows G Δ e (ctl (stateOf e) engine1) G1 := by
      have := QuotePost.atState (en := ctl p.state e) (stateOf e) hp1
      exact this
    obtain ⟨G2, hqp2, hf2⟩ := exception_binders_frame hs (en := e) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop G G1 hqp1
      (fun b hb => ValAt.mono hp1.ext hp1.ghost (hf.2 b (by rw [← hiv]; exact hb))) hr1
    cases result1 with
    | Ok error1 =>
      cases Result.ok_injective hsres
      cases Result.ok_injective h
      exact ⟨G2, hqp2⟩
    | Err next =>
      cases Result.ok_injective hsres
      obtain ⟨G3, hqp3⟩ := ih _ _ _ _ _ h G2 hqp2.inv hqp2.outer (hf2 next rfl)
      exact ⟨G3, hqp2.trans hqp3⟩

/-- `verdict` (`diagnostic.rs`) on a refusal: with a native verdict already wanted it returns the engine as it is;
otherwise it reads the refusal back. Either way the engine it returns extends the one it was given. -/
theorem verdict_frame {rows : U32 → Option env.Decl} (hs : ReadbackSpecs rows) {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {T : Type} {f : nbe.Failure} {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hf : FailureAt G Δ en f)
    (h : nbe.diagnostic.verdict en (.Err f) = Result.ok (r, en')) : ∃ G', QuotePost rows G Δ en en' G' := by
  unfold nbe.diagnostic.verdict at h
  obtain ⟨o, ho', h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, .refl hinv ho⟩
  · obtain ⟨⟨error1, engine1⟩, hex, h⟩ := bind_eq_ok h
    unfold nbe.diagnostic.exception at hex
    obtain ⟨G', hp⟩ := exception_frame hs en f _ _ _ hex G hinv ho hf
    obtain ⟨⟨o1, back⟩, -, h⟩ := bind_eq_ok h
    cases o1 with
    | none =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G', hp⟩
    | some lctx =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G', hp⟩

end Layered.Session
