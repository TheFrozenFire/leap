import Layered.Check.QuoteInv
import Layered.Check.QuoteMotive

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

end Layered.Check
