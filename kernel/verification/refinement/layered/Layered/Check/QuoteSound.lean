import Layered.Check.QuoteInv
import Layered.Check.QuoteMotive
import Layered.Nbe.Sound.DerivesSound

/-!
# Read-Back Soundness (`nbe.rs`: `quote`, `quote_body`)

`Engine::quote` (`nbe.rs:5442-5509`) on a value that reads in the current frame returns a term that
reads back as the value: the read-back motive of `QuoteMotive.lean`, proved over the same mutual contract
as `QuoteSpec` (`ideas/quote-soundness.md`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Metalean Metalean.Checker.Value Layered.Nbe.Sound

namespace Layered.Check

/-! ### Constant levels -/

theorem vec_index_mut_set {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok (x, back)) :
    ∀ y, (back y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact fun z => alloc.vec.Vec.set_val_eq v i z

/-- The level loop of `quote` on a constant head exports every level of the head with its value. -/
theorem quote_loop0_eval (v : nbe.V) (h : nbe.Head) (sp n : U32) (l : nbe.List) (c : nbe.Class)
    (sp1 n1 : U32) (l1 : nbe.List) (e : env.Environment) (c1 : synthetic.Context) (us : List Lvl) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
        iter v en h sp n l c sp1 n1 l1 levels e c1 = Result.ok out →
      LevelArenaWF en.t.u.levels → InMemoryArenaWF en.s.u.levels →
      levels.val.length = us.length → iter.«end».val = us.length →
      (∀ i (hi : i < levels.val.length) (hu : i < us.length),
        (i < iter.start.val → LvlEval (arenaCell en.t.u.levels) levels.val[i] us[i]) ∧
        (iter.start.val ≤ i → LvlEval (arenaCell en.s.u.levels) levels.val[i] us[i])) →
      List.Forall₂ (fun l u => LvlEval (arenaCell out.1.t.u.levels) l u) out.2.val us := by
  partial_induct
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop0
  intro loop ih iter en levels out hl hw hsw hlen hend hpt
  obtain ⟨⟨o, iter1⟩, hnext, hl⟩ := bind_eq_ok hl
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · cases Result.ok_injective hl
    refine List.forall₂_iff_get.mpr ⟨hlen, fun i h1 h2 => (hpt i h1 h2).1 (by omega)⟩
  · obtain ⟨i1, hi1, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨i2, en1⟩, hex, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨_, back⟩, hbk, hl⟩ := bind_eq_ok hl
    have hstart : iter.start.val < levels.val.length := by omega
    have hi1' : levels.val[iter.start.val] = i1 := by
      have := vec_index hi1; rw [List.getElem?_eq_getElem hstart] at this; exact Option.some.inj this
    obtain ⟨hen1, hw1, hx1, hev1⟩ := export_level_eval _ _ _ hex (us[iter.start.val]'(by omega)) hw hsw
      (by rw [← hi1']; exact (hpt _ hstart (by omega)).2 (Nat.le_refl _))
    simp only at hen1 hw1 hx1 hev1
    have hset := vec_index_mut_set hbk i2
    refine ih _ _ _ _ hl hw1 (by rw [hen1]; exact hsw) (by rw [hset]; simp [hlen]) (by rw [he1]; exact hend) ?_
    intro j hj hu
    have hj0 : j < levels.val.length := by rw [hset] at hj; simpa using hj
    rw [List.getElem_of_eq hset hj, List.getElem_set]
    refine ⟨fun hj' => ?_, fun hj' => ?_⟩
    · split
      · rename_i heq; subst heq; exact hev1
      · exact LvlEval.mono hx1 ((hpt j hj0 hu).1 (by omega))
    · split
      · omega
      · rw [hen1]
        exact (hpt j hj0 hu).2 (by omega)


/-! ### Written nodes -/

section
variable {nodes : verified_arena.Arena expr_ast.Node} {i : U32}

theorem Found.app {f a : U32} (hf : Found nodes (.App f a) i) : arenaCell nodes i.val = some (.App f a) := by
  obtain ⟨old, hc, hs⟩ := hf
  cases old <;> simp [NodeSame] at hs
  obtain ⟨rfl, rfl⟩ := hs; exact hc

theorem Found.lam {t b : U32} (hf : Found nodes (.Lam t b) i) : arenaCell nodes i.val = some (.Lam t b) := by
  obtain ⟨old, hc, hs⟩ := hf
  cases old <;> simp [NodeSame] at hs
  obtain ⟨rfl, rfl⟩ := hs; exact hc

theorem Found.pi {t b : U32} (hf : Found nodes (.Pi t b) i) : arenaCell nodes i.val = some (.Pi t b) := by
  obtain ⟨old, hc, hs⟩ := hf
  cases old <;> simp [NodeSame] at hs
  obtain ⟨rfl, rfl⟩ := hs; exact hc

theorem Found.proj {o k s : U32} (hf : Found nodes (.Proj o k s) i) :
    arenaCell nodes i.val = some (.Proj o k s) := by
  obtain ⟨old, hc, hs⟩ := hf
  cases old <;> simp [NodeSame] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs; exact hc

theorem Found.bound {k : U32} (hf : Found nodes (.Bound k) i) : arenaCell nodes i.val = some (.Bound k) := by
  obtain ⟨old, hc, hs⟩ := hf
  cases old <;> simp [NodeSame] at hs
  subst hs; exact hc

theorem Found.free {k : U32} (hf : Found nodes (.Free k) i) : arenaCell nodes i.val = some (.Free k) := by
  obtain ⟨old, hc, hs⟩ := hf
  cases old <;> simp [NodeSame] at hs
  subst hs; exact hc

theorem Found.sort {l : U32} (hf : Found nodes (.«Sort» l) i) :
    arenaCell nodes i.val = some (.«Sort» l) := by
  obtain ⟨old, hc, hs⟩ := hf
  cases old <;> simp [NodeSame] at hs
  subst hs; exact hc

end

/-! ### The contract -/

variable {rows : U32 → Option env.Decl}

/-- Evidence produced during read-back holds in every later world, table and current frame. -/
theorem Evidence.derives_at {W₀ W : Nbe.World} {T₀ T : LocalTable} {o : LocalOrigin} {f : Form}
    {Δ Δ' : Ctx} (h : Evidence W₀ T₀ o f) (hX : WorldExtends W₀ W) (hT : LocalTable.Grows T₀ T)
    (hO : OFrame T Δ (.dependent Δ.context) Δ') (ho : o.Allows Δ) : Derives W Δ' f := by
  have hc : Δ'.context = Δ.context := hO.2.2.2.2.2
  refine ((h.mono_locals hT).mono_world hX) Δ' hO.1 ?_
  cases o with
  | independent => trivial
  | dependent c => exact hc.trans ho

theorem MotiveQuote.of_world_eq {g : GenContextC} {e₁ e₂ : nbe.Engine} {G : Ghost} {Δ : Ctx} {d : Nat}
    {a : CVal} {r : U32} (hW : engineWorld e₂ = engineWorld e₁) (h : MotiveQuote g e₁ G Δ d a r) :
    MotiveQuote g e₂ G Δ d a r := by
  unfold MotiveQuote at *
  rw [hW]
  exact h

/-- `quote` on a value that reads in the current frame reads back the value. -/
def QuoteSoundSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e

/-- The body of `quote`. -/
def QuoteCallSoundSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine.quote.closure → nbe.Engine → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) :
    Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn v en = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuote g en' G' Δ en.d.val a e

/-- `quote_body` on a binder value and the fresh variable standing for its bound variable. -/
def QuoteBodySoundSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Failure) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v x : nbe.V} {a b : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en →
    ReadsVal (EngineRd en) v a → ((∃ d σ body, a = .lam d σ body) ∨ IsPi a) →
    ReadsVal (EngineRd en) x b → a.Below en.d.val → b.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val x).Allows Δ →
    fn en v x = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ g e, r = .Ok e → MotiveQuoteBody g en' G' Δ en.d.val a b e

/-- The spine loop of `quote`: the final term is an application spine over the term built so far that
reads back as that term applied to the remaining arguments. -/
def QuoteLoopSoundSpec (rows : U32 → Option env.Decl)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (_root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Failure) × nbe.Engine))) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {e start : U32}
    {out : _root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Failure) × nbe.Engine)},
    Inv (engineWorld en) G Δ en → OuterOK rows en → e.val < arenaLen en.t.scope.nodes →
    (∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧ a.Below en.d.val ∧
        (G.handles.val w).Allows Δ) →
    fn iter en e start = Result.ok out →
    match out with
    | .inl (en', e') => ∃ G', QuotePost rows G Δ en en' G' ∧ e'.val < arenaLen en'.t.scope.nodes ∧
        AppSpineOver (engineWorld en') e e' ∧ ∀ g, MotiveQuoteLoop g en en' G' Δ en.d.val iter start e e'
    | .inr (r, en') => ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧ ∀ e', r ≠ .Ok e'

/-- The read-back contract of the `quote` block. -/
structure QuoteSoundContract (rows : U32 → Option env.Decl) (fs : Proof.Quote.Functions) : Prop where
  quote : QuoteSoundSpec rows (Proof.Quote.quote fs)
  call : QuoteCallSoundSpec rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs)
  body : QuoteBodySoundSpec rows (Proof.Quote.quote_body fs)
  loop : QuoteLoopSoundSpec rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1 fs)

private theorem QuoteSoundSpec_adm : Lean.Order.admissible (QuoteSoundSpec rows) := by
  unfold QuoteSoundSpec; admissible_call_eq_ok
private theorem QuoteCallSoundSpec_adm : Lean.Order.admissible (QuoteCallSoundSpec rows) := by
  unfold QuoteCallSoundSpec; admissible_call_eq_ok
private theorem QuoteBodySoundSpec_adm : Lean.Order.admissible (QuoteBodySoundSpec rows) := by
  unfold QuoteBodySoundSpec; admissible_call_eq_ok
private theorem QuoteLoopSoundSpec_adm : Lean.Order.admissible (QuoteLoopSoundSpec rows) := by
  unfold QuoteLoopSoundSpec; admissible_call_eq_ok

theorem QuoteSoundContract_admissible : Lean.Order.admissible (QuoteSoundContract rows) := fun c hch hmem =>
  { quote := Proof.Quote.quote.admissible _ QuoteSoundSpec_adm c hch (fun _ h => (hmem _ h).quote)
    call := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once.admissible
      _ QuoteCallSoundSpec_adm c hch (fun _ h => (hmem _ h).call)
    body := Proof.Quote.quote_body.admissible _ QuoteBodySoundSpec_adm c hch (fun _ h => (hmem _ h).body)
    loop := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1.admissible
      _ QuoteLoopSoundSpec_adm c hch (fun _ h => (hmem _ h).loop) }

theorem quote_sound_fn_step (fs : Proof.Quote.Functions) (hc : QuoteSoundContract rows fs) :
    QuoteSoundSpec rows (Proof.Quote.quote (Proof.Quote.body fs)) := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  change nbe.Engine.guarded
    ⟨Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once fs⟩
    en v = Result.ok (r, en') at h
  unfold nbe.Engine.guarded at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨d, _, h⟩ := bind_eq_ok h
    obtain ⟨f1, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, (QuotePost.refl hinv ho).redepth (en := en) (z := i1) rfl rfl, (fun _ he => by cases he),
      fun _ _ he => by cases he⟩
  · obtain ⟨⟨r1, self1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G', hp, hout, hm⟩ := hc.call (hinv.with_depths en.d i) (ho.with_depths en.d i) hr hb ha hcall
    exact ⟨G', hp.redepth (en := en) (z := i1) rfl hp.d, hout,
      fun g e he => (hm g e he).of_world_eq (engineWorld_congr rfl rfl rfl rfl)⟩

variable (hF : NativeAuthorizedFrame)

include hF in
theorem quote_sound_loop_step (fs : Proof.Quote.Functions) (hc : QuoteSoundContract rows fs) :
    QuoteLoopSoundSpec rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1
        (Proof.Quote.body fs)) := by
  intro G Δ iter en e start out hinv ho he hargs h
  dsimp only [Proof.Quote.body,
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Failure.call_once_loop1] at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · cases Result.ok_injective h
    refine ⟨G, QuotePost.refl hinv ho, he, .refl, fun g W T Δ' L _ _ _ _ _ _ _ k n Γ ρ Ξ φ sub _ pre rest hlen _ _ hpre => ?_⟩
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact hpre
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, en1⟩, hq, h⟩ := bind_eq_ok h
    have hi1v : i1.val = start.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_usize_val start
    have hi2v : i2.val = start.val + iter.start.val := by rw [usize_add_val hi2, hi1v]
    obtain ⟨w0, a0, hw0, hr0, hb0, ha0⟩ := hargs iter.start.val (Nat.le_refl _) hlt
    have hww : w0 = w := by
      have := vec_index hw
      rw [hi2v] at this
      exact Option.some.inj (hw0.symm.trans this)
    subst hww
    obtain ⟨G1, hp1, hout1, hm1⟩ := hc.quote hinv ho hr0 hb0 ha0 hq
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨G1, hp1, hout1, fun _ h => by cases h⟩
    | Ok val =>
      obtain ⟨⟨e2, t⟩, happ, h⟩ := bind_eq_ok h
      unfold term.Terms.app at happ
      have he1' := hp1.lt ho he
      have hval := hout1 val rfl
      obtain ⟨rf, hrf⟩ := hp1.outer.decodes he1'
      obtain ⟨ra, hra⟩ := hp1.outer.decodes hval
      obtain ⟨hp2, he2, hfd2⟩ := QuotePost.node hF hp1.inv hp1.outer (n := .App e val) ⟨rf, ra, rfl, hrf, hra⟩
        (fun _ hv => by cases hv) happ
      have hp12 := hp1.trans hp2
      have hc2 : (engineWorld { en1 with t := t }).node e2 = some (.App e val) := Found.app hfd2
      have hrec := hc.loop hp12.inv hp12.outer he2 (G := G1) (iter := iter1) (start := start) ?_ h
      · cases out with
        | inl p =>
          obtain ⟨en', e'⟩ := p
          obtain ⟨G2, hp3, h3, hsp3, hmL⟩ := hrec
          refine ⟨G2, hp12.trans hp3, h3, (AppSpineOver.app (hp3.wx.node _ _ hc2) .refl).trans hsp3,
            fun g W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr pre rest hlen hrepR htyR hpre => ?_⟩
          obtain ⟨hX2, hT2⟩ := hp3.later hX hT
          obtain ⟨hX1, hT1⟩ := hp2.later hX2 hT2
          obtain ⟨a0', rest', rfl⟩ : ∃ a0' rest', rest = a0' :: rest' := by
            cases rest with
            | nil => simp at hlen; omega
            | cons x xs => exact ⟨x, xs, rfl⟩
          obtain ⟨x0, hx0, hrep0⟩ := hrepR iter.start.val w0 a0 (Nat.le_refl _) hlt hw0 hr0
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx0
          subst hx0
          obtain ⟨Tall, hTall⟩ := htyR
          obtain ⟨⟨Tpa, hTpa⟩, -⟩ := applyArgs_typed_parts (f := .app pre a0') (args := rest') hTall
          obtain ⟨_, _, _, hat0, _⟩ := Defeq.app_inv hTpa
          have hcW : W.node e2 = some (.App e val) := hX2.node _ _ hc2
          have hlev2 : TermLevelsIn W Δ.params e2 := hlev.of_spine (hsp3.mono hX)
          have hargRB : ReadsBack L Γ Ξ φ sub val a0' :=
            hm1 g val rfl W T Δ' L hX1 hT1 hO (hL.of_sub fun c hc => by
                rcases hc with hc | hc
                · exact .inr ⟨iter.start.val, w0, a0, Nat.le_refl _, hlt, hw0, hr0, hc⟩
                · exact .inl hc)
              hps hu (hlev2.app_inv hcW).2 Γ ρ Ξ φ sub hfr a0' hrep0 ⟨_, hat0⟩
          have hRB2 : ReadsBack L Γ Ξ φ sub e2 (.app pre a0') :=
            readsBack_app (hL.nodesAgree e2 _ hcW) hpre hargRB
          have hd : ({ en1 with t := t } : nbe.Engine).d.val = en.d.val := by rw [hp12.d]
          refine hmL g W T Δ' L hX hT hO ?_ hps hu hlev Γ ρ Ξ φ sub (by rw [hd]; exact hfr) (.app pre a0') rest'
            (by simp only [List.length_cons] at hlen; rw [hs1, he1]; omega) ?_ ⟨Tall, hTall⟩ hRB2
          · refine hL.of_sub fun c hc => ?_
            rcases hc with hc | ⟨j, w', a', hj1, hj2, hw', hr', hcv⟩
            · exact .inl hc
            · rw [hs1] at hj1
              rw [he1] at hj2
              obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
              have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
              subst hwe
              have hae := Reads.functional (hr''.mono hp12.ext) hr'
              subst hae
              exact .inr ⟨j, w'', a'', by omega, hj2, hw'', hr'', hcv⟩
          · intro j w' a' hj1 hj2 hw' hr'
            rw [hs1] at hj1
            rw [he1] at hj2
            obtain ⟨w'', a'', hw'', hr'', -, -⟩ := hargs j (by omega) hj2
            have hwe : w'' = w' := Option.some.inj ((hp12.ext.spine_args _ _ hw'').symm.trans hw')
            subst hwe
            have hae := Reads.functional (hr''.mono hp12.ext) hr'
            subst hae
            obtain ⟨x, hx, hrx⟩ := hrepR j w'' a'' (by omega) hj2 hw'' hr''
            refine ⟨x, ?_, hrx⟩
            rw [hs1]
            have hj' : j - iter.start.val = (j - (iter.start.val + 1)) + 1 := by omega
            rw [hj', List.getElem?_cons_succ] at hx
            exact hx
        | inr p =>
          obtain ⟨G2, hp3, h3, hne⟩ := hrec
          exact ⟨G2, hp12.trans hp3, h3, hne⟩
      · intro j hj1 hj2
        rw [hs1] at hj1
        rw [he1] at hj2
        obtain ⟨w', a', hw', hr', hb', ha'⟩ := hargs j (by omega) hj2
        refine ⟨w', a', hp12.ext.spine_args _ _ hw', hr'.mono hp12.ext, ?_, ?_⟩
        · rw [hp12.d]; exact hb'
        · rw [hp12.ghost.valOrigin hr']; exact ha'

/-- A read-back term reads back, at sort types, every type convertible to it. -/
theorem readsBackType_of_readsBack {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : LocalTele L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {r : U32} {e R : Expr L.ζ L.ps.length n} (h : ReadsBack L Γ Ξ φ sub r R)
    (hconv : ∀ u, L.E[Γ] ⊢ e : .sort u → L.E[Γ] ⊢ e ≡ R : .sort u) : ReadsBackType L Γ Ξ φ sub r e := by
  obtain ⟨r', hd, hp, he, ha⟩ := h
  exact ⟨r', hd, hp, fun u hu => (hconv u hu).trans (he _ (hconv u hu).right),
    fun r₂ h₂ u hu => ha r₂ h₂ _ (hconv u hu).right⟩

theorem quote_sound_body_step (fs : Proof.Quote.Functions) (hc : QuoteSoundContract rows fs) :
    QuoteBodySoundSpec rows (Proof.Quote.quote_body (Proof.Quote.body fs)) := by
  intro G Δ en en' v x a b r hinv ho hrv hshape hrx hbv hbx hav hax h
  dsimp only [Proof.Quote.body, Proof.Quote.quote_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hxv
  have hj := LocalOrigin.join_allows hav hax
  split at h
  · rename_i hbt
    have hlam : ∃ d σ body, a = .lam d σ body := by
      cases hrv with
      | lam _ _ => exact ⟨_, _, _, rfl⟩
      | neutral hv _ _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
        rw [hsv] at hv; cases hv; simp only at hbb; cases Result.ok_injective hbb; cases hbt
    obtain ⟨⟨r0, en1⟩, hap, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ := engine_apply_sound (engineWorld en) ho.pinD2 hinv hrv hrx hbv hbx hav hax hap
    have hp1 := QuotePost.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
    | Ok val =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hm2⟩ := hc.quote hp1.inv hp1.outer hvr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2,
        fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr => ⟨?_, ?_⟩⟩
      · intro f' x' _ hrepa hrepb htyped
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
        have hMA : MotiveApply W g Δ' a b vr :=
          derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
        have hLA : WorldAgreesC W g (Form.inputNames W Δ' (.apply a b vr)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr (.inr hc)
            · exact .inl hc
            · exact .inr (.inl hc)
        have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
        obtain ⟨-, R, hRepR, hEqR⟩ := hMA.2 L hLA en.d.val Γ ρ f' x' hfrok hrig hloc.2 hbv hbx hrepa hrepb htyped
        have hLV : WorldAgreesC W g (fun c => CValNames W.node vr c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMA.1 c hc).of_sub fun c' hc' => by
                rcases hc' with hc' | hc' | hc'
                · exact .inr (.inr hc')
                · exact .inl hc'
                · exact .inr (.inl hc')
            · exact .ofKey (.inr (.inr hc))
        have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
          (htyped.imp fun T hT => (hEqR T hT).right)
        exact readsBack_trans hRB hEqR
      · intro D B' u x' hpi
        obtain ⟨_, _, _, rfl⟩ := hlam
        exact absurd hpi (by simp [IsPi])
  · rename_i hnb
    have hpi : IsPi a := by
      rcases hshape with ⟨d, σ, bd, rfl⟩ | hpi
      · exfalso
        cases hrv with
        | lam hv _ =>
          rw [hsv] at hv
          cases hv
          simp only at hbb
          cases Result.ok_injective hbb
          exact hnb rfl
      · exact hpi
    obtain ⟨⟨r0, en1⟩, hin, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ :=
      engine_instantiate_sound (engineWorld en) ho.pinD2 hinv hrv hpi hrx hbv hbx hav hax hin
    have hp1 := QuotePost.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ _ he => by cases he⟩
    | Ok val =>
      obtain ⟨τ, hτr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hm2⟩ := hc.quote hp1.inv hp1.outer hτr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2,
        fun g e he W T Δ' L hX hT hO hL hps hu hlev k n Γ ρ Ξ φ sub hfr => ⟨?_, ?_⟩⟩
      · intro f' x' hlam
        obtain ⟨_, _, _, rfl⟩ := hlam
        exact absurd hpi (by simp [IsPi])
      · intro D B' u x' _ hrepa hpiTy hx'D hrepb
        obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        obtain ⟨hX0, -⟩ := hp1.later hX1 hT1
        have hMI : MotiveInst W g Δ' a b τ :=
          derives_sound hL.knownMatch (Evidence.derives_at hev hX0 hT1 hO hj)
        have hLI : WorldAgreesC W g (Form.inputNames W Δ' (.inst a b τ)) L :=
          hL.of_sub fun c hc => by
            rcases hc with hc | hc | hc
            · exact .inr (.inr hc)
            · exact .inl hc
            · exact .inr (.inl hc)
        have ⟨hfrok, _, _, _, hloc, hrig, _⟩ := hfr
        obtain ⟨-, R, hRepR, hEqR⟩ :=
          (hMI.2 L hLI en.d.val Γ ρ D B' u hfrok hrig hloc.2 hbv hbx hrepa hpiTy).1 x' hx'D (.inl hrepb)
        obtain ⟨_, v', _, hB, _⟩ := Defeq.forallE_ty_inv hpiTy
        have hBx : L.E[Γ] ⊢ B'.subst (Subst.id.extend x') : .sort v' := (Defeq.inst_congr hB hx'D).left
        have hLV : WorldAgreesC W g (fun c => CValNames W.node τ c ∨ CCtxNames W.node Δ' c) L :=
          hL.mono fun c hc => by
            rcases hc with hc | hc
            · exact (hMI.1 c hc).of_sub fun c' hc' => by
                rcases hc' with hc' | hc' | hc'
                · exact .inr (.inr hc')
                · exact .inl hc'
                · exact .inr (.inl hc')
            · exact .ofKey (.inr (.inr hc))
        have hRB := hm2 g e he W T Δ' L hX hT hO hLV hps hu hlev Γ ρ Ξ φ sub (by rw [hp1.d]; exact hfr) R hRepR
          ⟨_, (hEqR v' hBx).right⟩
        exact readsBackType_of_readsBack hRB hEqR

end Layered.Check
