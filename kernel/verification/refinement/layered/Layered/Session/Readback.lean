import Layered.Session.FailureOK
import Layered.Check.Ctors
import Layered.Check.Bind
import Layered.Check.SubstMeta

/-!
# Reading a refusal back

`nbe::diagnostic::build_diagnostic` (`diagnostic.rs:184-282`) turns a pending diagnostic's kind into a message: it
quotes the recorded values, evaluates and quotes the recorded types, and reads recorded source terms back in their
environments (`diagnostic_expr`, `diagnostic.rs:130-166`): each variable the term mentions is quoted from the
environment, the others become `Sort 0`, and the term is instantiated at the environment's universe substitution and
substituted with those values. Run over a payload that reads at the engine's state (`KindAt`), it extends the engine
(`ReadbackPost`), and a refusal it returns carries a payload of its own (`FailureAt`). `exception` and `verdict` read a
refusal back by running it at each recorded state.

Every step of the readback keeps the checker locals and the private term arenas, and the metadata arena only grows (`ReadbackPost`). So a metadata overlay the engine carries stays in the arena it overlays, and the frames hold over any overlay.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical
open Leap.EndStatement (arenaLen arenaCell termCell)

namespace Layered.Session

variable {rows : U32 → Option env.Decl} {A : Bool}

theorem slice_to_vec_u32 {s : Slice U32} {v : alloc.vec.Vec U32}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = Result.ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨s', hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := s) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-! ### The universe substitution of a recorded environment -/

/-- The level loop of `diagnostic_expr` (`diagnostic.rs:148-150`) exports each level of a substitution into the
terms, in place: each exported level has the value of the level it replaces. -/
theorem diag_levels_frame (i e len : U32) (vars : alloc.vec.Vec U32) (mentioned : Usize)
    (values : alloc.vec.Vec U32) (subst : U32) (params : alloc.sync.Arc (Slice U32)) (i1 : U32)
    (s : Slice scope_backend.PackedNode) (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta)
    (e1 : env.Environment) (c : synthetic.Context) (s3 : Slice scope_backend.PackedNode)
    (s4 : Slice (Array U32 2#usize)) (s5 : Slice env.DeclMeta) (e2 : env.Environment) (c1 : synthetic.Context) :
    ∀ (iter : core.slice.iter.IterMut U32) (back : core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)
      (engine : nbe.Engine) out,
      nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back engine i e len vars mentioned values subst params i1
        s s1 s2 e1 c s3 s4 s5 e2 c1 = Result.ok out →
      ∀ us : List Lvl, List.Forall₂ (LvlEval (arenaCell engine.s.u.levels)) (iter.slice.val.drop iter.i) us →
      StoreOK engine.t.u.levels engine.t.scope → LevelArenaWF engine.t.u.levels → InstOK engine.t →
      ArenaWF engine.s.u.levels →
      ∃ t' xs, out.1 = { engine with t := t' } ∧ LevelSteps engine.t t' ∧
        List.Forall₂ (LvlEval (arenaCell t'.u.levels)) xs us ∧
        ∀ K : core.slice.iter.IterMut U32 → Prop,
          (∀ final : core.slice.iter.IterMut U32, final.slice.val.length = iter.slice.val.length →
            (∀ j (hj : j < xs.length), final.slice.val[iter.i + j]? = some xs[j]) → K (back final)) →
          K (out.2.2 out.2.1) := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0_loop0
  intro loop ih iter back engine out h us hus hok hlw hinst hsw
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    try simp only [bind_ok] at h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨level1, engine1⟩, hex, h⟩ := bind_eq_ok h
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [List.drop_eq_getElem_cons hlt'] at hus
    obtain ⟨u0, us', hu0, hus', rfl⟩ := List.forall₂_cons_left_iff.mp hus
    have hfr := export_level_frame _ _ _ hex
    obtain ⟨t1, ht1, hls1⟩ := hfr
    obtain ⟨-, hlw1, hxL1, hev1⟩ := export_level_eval _ _ _ hex u0 hlw hsw hu0
    simp only at ht1 hlw1 hxL1 hev1
    subst ht1
    obtain ⟨-, hok1, -, hinst1, -⟩ := hls1.ok hok hlw hinst
    obtain ⟨t', xs', hout, hls', hxs', hK⟩ := ih _ _ _ out h us' (by simpa using hus') hok1 hlw1 hinst1 hsw
    obtain ⟨-, -, -, -, hxL'⟩ := hls'.ok hok1 hlw1 hinst1
    refine ⟨t', level1 :: xs', by rw [hout], hls1.trans hls', .cons (LvlEval.mono (fun _ _ hc => hxL' _ _ hc) hev1) hxs',
      fun K hk => hK K fun final hlen hfin => ?_⟩
    apply hk
    · simp [Slice.setAtNat, Slice.from_val, hlen]
    · intro j hj
      cases j with
      | zero =>
        simp only [Slice.setAtNat, Slice.from_val, Nat.add_zero, List.getElem_cons_zero]
        rw [List.getElem?_set_self (by rw [hlen]; exact hlt')]
      | succ j =>
        simp only [Slice.setAtNat, Slice.from_val, List.getElem_cons_succ]
        rw [List.getElem?_set_ne (by omega)]
        have := hfin j (by simpa using hj)
        rwa [show iter.i + 1 + j = iter.i + (j + 1) by omega] at this
  · rename_i hge
    try simp only [bind_ok] at h
    cases Result.ok_injective h
    have hnil : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by simpa [Slice.len] using hge)
    rw [hnil] at hus
    cases hus
    exact ⟨engine.t, [], rfl, .refl, .nil, fun K hk => hk iter rfl (fun j hj => absurd hj (Nat.not_lt_zero _))⟩
/-! ### Term writes of the readback -/

/-- What reading a refusal back keeps, with native authorization. -/
abbrev ReadbackPost (rows : U32 → Option env.Decl) := ReadbackPostIn true rows

theorem _root_.Layered.Check.OuterOKIn.atState {A : Bool} {en : nbe.Engine} (st : nbe.diagnostic.DiagnosticState)
    (ho : OuterOKIn A rows en) : OuterOKIn A rows (ctl st en) :=
  { ho with nat := by cases A <;> exact ho.nat }

theorem _root_.Layered.Check.ReadbackPostIn.atState {A : Bool} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (st : nbe.diagnostic.DiagnosticState) (h : ReadbackPostIn A rows G Δ en en' G') :
    ReadbackPostIn A rows G Δ (ctl st en) (ctl st en') G' := by
  sorry

/-- Growth of the term arenas between stores that keep their invariants and the store's base length, as private
growth. -/
theorem PrivGrow.of_growth {a b : term.Terms} (hg : TermArenaGrowth a b) (ha : StoreOK a.u.levels a.scope)
    (hla : LevelArenaWF a.u.levels) (hb : StoreOK b.u.levels b.scope) (hlb : LevelArenaWF b.u.levels)
    (hib : InstOK b) (hbl : b.scope.base_len = a.scope.base_len) : PrivGrow a b :=
  have wa := ha.terms.store
  have wb := hb.terms.store
  have keep : ∀ {α : Type} {x y : verified_arena.Arena α}, ArenaGrowth x y → ArenaForkKeep x y :=
    fun g => ⟨g.base, g.privacy⟩
  ⟨hb, hlb, hib,
    ⟨keep hg.scope.packed, keep hg.scope.extra, keep hg.scope.level_args, keep hg.scope.wide_masks,
      keep hg.scope.nats, keep hg.scope.strs, keep hg.scope.free_bounds⟩,
    keep hg.levels,
    ⟨hg.scope.packed.cells wa.packed wb.packed, hg.scope.extra.cells wa.extra wb.extra,
      hg.scope.level_args.cells wa.level_args wb.level_args, hg.scope.wide_masks.cells wa.wide_masks wb.wide_masks,
      hg.scope.nats.cells wa.nats wb.nats, hg.scope.strs.cells wa.strs wb.strs⟩,
    hg.levels.cells hla.mem hlb.mem, hbl⟩

/-- `quote` on a value that reads in the current frame, as a readback step with its refusal receipt. -/
theorem quote_readback {A : Bool} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (h : nbe.Engine.quote en v = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) r ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  sorry

/-- Terms read back below an engine's node arena decode there. -/
theorem decode_all {en : nbe.Engine} (ho : OuterOKIn A rows en) :
    ∀ xs : List U32, (∀ x ∈ xs, x.val < termLen en.t.scope) →
      ∃ args, List.Forall₂ (RawTermDenotes (termCell en.t.scope)) xs args
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := ho.decodes (h x (by simp))
    obtain ⟨rs, hrs⟩ := decode_all ho xs (fun y hy => h y (by simp [hy]))
    exact ⟨r :: rs, .cons hr hrs⟩

/-- What a run of the readback loop returns, against the engine it started from: a term read back, or a refusal
carrying its payload. -/
def DiagOut (A : Bool) (rows : U32 → Option env.Decl) (G0 : Ghost) (Δ : Ctx) (en0 : nbe.Engine) :
    (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) → Prop
  | .inl (x, en') => ∃ G', ReadbackPostIn A rows G0 Δ en0 en' G' ∧ x.val < termLen en'.t.scope
  | .inr (r, en') => ∃ G', ReadbackPostIn A rows G0 Δ en0 en' G' ∧
      (∀ x, r = .Ok x → x.val < termLen en'.t.scope) ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f

theorem DiagOut.pre {G0 G : Ghost} {Δ : Ctx} {en0 en : nbe.Engine} (hq : ReadbackPostIn A rows G0 Δ en0 en G) :
    ∀ {out}, DiagOut A rows G Δ en out → DiagOut A rows G0 Δ en0 out
  | .inl _, ⟨G', h, hl⟩ => ⟨G', hq.trans h, hl⟩
  | .inr _, ⟨G', h, hl, hf⟩ => ⟨G', hq.trans h, hl, hf⟩

/-! ### A recorded source term -/

/-- The loop of `diagnostic_expr` (`diagnostic.rs:139-165`) over the environment's variables, innermost first: a
mentioned variable is quoted from the environment, any other becomes `Sort 0`; at the end the term is instantiated
at the environment's universe substitution and substituted with the collected values. -/
theorem diag_loop_frame {Δ : Ctx} (i e1 len : U32) (vars : alloc.vec.Vec U32)
    (s : Slice scope_backend.PackedNode) (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta)
    (ev : env.Environment) (c : synthetic.Context) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (en : nbe.Engine) (mentioned : Usize)
      (values : alloc.vec.Vec U32) out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en i e1 len vars mentioned values s s1 s2 ev c = Result.ok out →
      ∀ G, Inv (worldIn A en) G Δ en → OuterOKIn A rows en → EnvAt G Δ (EngineRd en) en.d i →
        e1.val < termLen en.t.scope → (∀ x ∈ values.val, x.val < termLen en.t.scope) →
        DiagOut A rows G Δ en (Sum.map id (fun p => (p.1, p.2.1)) out) := by
  sorry

/-- `diagnostic_expr` (`diagnostic.rs:130-166`) on a term of the terms in an environment that reads at the engine's
depth. -/
theorem diagnostic_expr_frame {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (henv : EnvAt G Δ (EngineRd en) en.d env1) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.diagnostic_expr en env1 e = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ (∀ x, r = .Ok x → x.val < termLen en'.t.scope) ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  sorry

/-- The prefix walk of a mismatch (`diagnostic.rs:193-197`) stays among the terms' nodes: an application's
function is a node of the terms, and any other node is kept. -/
theorem build_loop_lt {en : nbe.Engine} (ho : OuterOKIn A rows en) :
    ∀ (iter : core.ops.range.Range Usize) (p q : U32), nbe.diagnostic.build_diagnostic_loop iter en p = Result.ok q →
      p.val < termLen en.t.scope → q.val < termLen en.t.scope := by
  sorry

/-! ### Building the message -/

theorem valAt_post {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    (hp : ReadbackPostIn A rows G Δ en en' G') (h : ValAt G Δ (EngineRd en) en.d v) : ValAt G' Δ (EngineRd en') en'.d v := by
  rw [hp.d]; exact ValAt.mono hp.ext hp.ghost h

theorem envAt_post {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {env1 : nbe.EnvId}
    (hp : ReadbackPostIn A rows G Δ en en' G') (h : EnvAt G Δ (EngineRd en) en.d env1) :
    EnvAt G' Δ (EngineRd en') en'.d env1 := by
  rw [hp.d]; exact EnvAt.mono hp.ext hp.ghost h

theorem tyAt_post {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {t : nbe.Ty}
    (hp : ReadbackPostIn A rows G Δ en en' G') (h : TyAt G Δ (EngineRd en) en.d t) : TyAt G' Δ (EngineRd en') en'.d t := by
  rw [hp.d]; exact TyAt.mono hp.ext hp.ghost h

theorem exprAt_post {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {x : nbe.diagnostic.DiagnosticExpr}
    (hp : ReadbackPostIn A rows G Δ en en' G') (ho : OuterOKIn A rows en)
    (h : ExprAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d x) :
    ExprAt G' Δ (EngineRd en') (fun e => e.val < termLen en'.t.scope) en'.d x := by
  rw [hp.d]; exact ExprAt.mono hp.ext hp.ghost (fun _ he => hp.lt ho he) h

theorem tyOrigin_allows {W : World} {Δ : Ctx} {H : Handles} {t : nbe.Ty} (h : tyAllows H Δ t) :
    (tyOrigin W Δ H t).Allows Δ := by
  cases t with
  | Value v => exact h
  | Term env1 e => exact evalOrigin_allows_of_env h

/-- Quoting a recorded value. -/
theorem quote_valIn {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hv : ValAt G Δ (EngineRd en) en.d v) (h : nbe.Engine.quote en v = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  obtain ⟨a, hr, hb, ha⟩ := hv
  obtain ⟨G', hp, hout, -, hf⟩ := quote_readback hinv ho hr hb ha h
  exact ⟨G', hp, hout, hf⟩
/-- Evaluating a recorded type. -/
theorem ty_value_step {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {t : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (ht : TyAt G Δ (EngineRd en) en.d t) (h : nbe.Engine.ty_value en t = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ (∀ v, r = .Ok v → ValAt G' Δ (EngineRd en') en'.d v) ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  have hrep : ∃ tc, TyRep (EngineRd en) t tc ∧ tc.Below en.d.val ∧ tyAllows G.handles Δ t := by
    cases t with
    | Value v => obtain ⟨a, hr, hb, ha⟩ := ht; exact ⟨.val a, .val hr, hb, ha⟩
    | Term env1 e => obtain ⟨σ, hr, hb, ha⟩ := ht; exact ⟨.term σ e, .term hr, hb, ha⟩
  obtain ⟨tc, hr, hb, ha⟩ := hrep
  obtain ⟨G', hp, hok, hf⟩ := ty_value_receipt hinv hr hb ha h
  refine ⟨G', ReadbackPostIn.of_engine ho hp, fun v hv => ?_, fun f hf' => FailureAt.of_engineIn ho hp (hf f hf')⟩
  obtain ⟨b, hrb, hsc, hus⟩ := hok v hv
  exact ⟨b, hrb, by rw [hp.sameD]; exact hsc _ hb, hus Δ (tyOrigin_allows ha)⟩
/-- `diagnostic_term` (`diagnostic.rs:168-182`) on a recorded expression. -/
theorem diagnostic_term_frame {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {x : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hx : ExprAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d x)
    (h : nbe.diagnostic.diagnostic_term en x = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ (∀ y, r = .Ok y → y.val < termLen en'.t.scope) ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  unfold nbe.diagnostic.diagnostic_term at h
  cases x with
  | Value v => exact quote_valIn hinv ho hx h
  | Source env1 e => exact diagnostic_expr_frame hinv ho hx.1 hx.2 h
  | Application f a =>
    obtain ⟨⟨r1, engine1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hout1, hf1⟩ := quote_valIn hinv ho hx.1 hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hy => (by cases hy), hf1⟩
    | Ok val =>
      obtain ⟨⟨r2, engine2⟩, hq2, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hout2, hf2⟩ := quote_valIn hp1.inv hp1.outer (valAt_post hp1 hx.2) hq2
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact ⟨G2, hp1.trans hp2, fun _ hy => (by cases hy), hf2⟩
      | Ok val1 =>
        obtain ⟨⟨i, t⟩, happ, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold term.Terms.app at happ
        obtain ⟨rv, hrv⟩ := hp2.outer.decodes (hp2.lt hp1.outer (hout1 val rfl))
        obtain ⟨rv1, hrv1⟩ := hp2.outer.decodes (hout2 val1 rfl)
        obtain ⟨hp3, hlt, -⟩ := ReadbackPostIn.node nativeAuthorizedFrame hp2.inv hp2.outer (n := .App val val1)
          ⟨rv, rv1, rfl, hrv, hrv1⟩ (fun _ hv => by cases hv) happ
        exact ⟨G2, (hp1.trans hp2).trans hp3, fun y hy => (by cases hy; exact hlt), fun _ hf => (by cases hf)⟩
  | Projection v n i =>
    obtain ⟨⟨r1, engine1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hout1, hf1⟩ := quote_valIn hinv ho hx hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hy => (by cases hy), hf1⟩
    | Ok val =>
      obtain ⟨⟨i', t⟩, hnode, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨rv, hrv⟩ := hp1.outer.decodes (hout1 val rfl)
      obtain ⟨hp2, hlt, -⟩ := ReadbackPostIn.node nativeAuthorizedFrame hp1.inv hp1.outer (n := .Proj n i val)
        ⟨rv, rfl, hrv⟩ (fun _ hv => by cases hv) hnode
      exact ⟨G1, hp1.trans hp2, fun y hy => (by cases hy; exact hlt), fun _ hf => (by cases hf)⟩
/-- `build_diagnostic` (`diagnostic.rs:184-282`) on a kind whose payload reads at the engine's state. -/
theorem build_frame {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind} {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hk : KindAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d kind)
    (h : nbe.diagnostic.build_diagnostic en kind = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  sorry

/-! ### Reading a refusal back -/

/-- The binder loop of `exception` (`diagnostic.rs:296-325`): at each recorded binder it restores the binder's
state; while the message builds it quotes the domain there, and once a refusal has replaced the message it records
the binder on that refusal. -/
theorem exception_binders_frame {Δ : Ctx}
    {en : nbe.Engine} (ds saved : nbe.diagnostic.DiagnosticState) (e : env.Environment) (c : synthetic.Context)
    (sn : Slice scope_backend.PackedNode) (sx : Slice (Array U32 2#usize)) (sm : Slice env.DeclMeta)
    (e1 : env.Environment) (c1 : synthetic.Context) (sn2 : Slice scope_backend.PackedNode)
    (sx2 : Slice (Array U32 2#usize)) (sm2 : Slice env.DeclMeta) (e2 : env.Environment) (c2 : synthetic.Context) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32))
      (engine : nbe.Engine) (result : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail) out,
      nbe.diagnostic.exception_loop0_loop0 iter engine ds saved result e c sn sx sm e1 c1 sn2 sx2 sm2 e2 c2 =
        Result.ok out →
      ∀ G0 G, ReadbackPostIn A rows G0 Δ en (ctl (stateOf en) engine) G →
        (∀ b ∈ iter.val, ValAt G Δ (EngineRd engine) b.1.d b.2.1) →
        (∀ f, result = .Err f → FailureAt G Δ engine f) →
        ∃ G', ReadbackPostIn A rows G0 Δ en (ctl (stateOf en) out.1) G' ∧
          ∀ f, out.2 = .Err f → FailureAt G' Δ out.1 f := by
  sorry

/-- `exception` (`diagnostic.rs:285-334`) on a refusal whose payload reads where it was recorded: it builds the
message at the recorded state, records the binders, restores the engine's own state, and starts over on a
replacement refusal. The engine it returns extends the one it was given. -/
theorem exception_frame {Δ : Ctx} :
    ∀ (e : nbe.Engine) (f : nbe.Failure) (e1 : env.Environment) (c : synthetic.Context) out,
      nbe.diagnostic.exception_loop0 e f e1 c = Result.ok out →
      ∀ G, Inv (worldIn A e) G Δ e → OuterOKIn A rows e →
        FailureOK G Δ (EngineRd e) (fun x => x.val < termLen e.t.scope) f →
        ∃ G', ReadbackPostIn A rows G Δ e out.2 G' := by
  sorry

/-- `verdict` (`diagnostic.rs`) on a refusal: with a native verdict already wanted it returns the engine as it is;
otherwise it reads the refusal back. Either way the engine it returns extends the one it was given. -/
theorem verdict_frameIn {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {T : Type} {f : nbe.Fail} {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hf : FailureAt G Δ en f)
    (h : nbe.diagnostic.verdict en (.Err f) = Result.ok (r, en')) : ∃ G', ReadbackPostIn A rows G Δ en en' G' := by
  sorry

/-- `quote` on a recorded value, with native authorization. -/
theorem quote_val {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hv : ValAt G Δ (EngineRd en) en.d v) (h : nbe.Engine.quote en v = Result.ok (r, en')) :
    ∃ G', ReadbackPost rows G Δ en en' G' ∧ QuoteOut r en' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f :=
  quote_valIn (A := true) hinv (ho.toIn true) hv h
end Layered.Session
