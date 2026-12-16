import Layered.Check.GenerateInnerBasics
import Layered.Check.GenerateInnerCalls

/-!
# Stages of `generate_inner`

Each checker of `inductive.rs:generate_inner` runs at the context its stage captured and the store
`stage_store` selected for it. Between stages the checker is taken apart and the input's environment
gains the block's rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl}


/-- Transport a store's invariant along a world extension while replacing its verdict map, given that
map's authorization in the target world. The transport passes through the cleared map, which every
world authorizes. -/
theorem _root_.Layered.Nbe.Physical.StoreInv.mono_world_with_native {W W' : World} {G : Ghost}
    (hX : WorldExtends W W') {s : nbe.Store} {ev : env.Environment}
    {vs : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    (hn : NativeOK W' ⟨{ s with native := vs }, ev⟩) (h : StoreInv W G s ev) :
    StoreInv W' G { s with native := vs } ev := by
  obtain ⟨vs0, hent⟩ : ∃ vs0 : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global,
      vs0.contents.entries = [] := by
    have hspec := KernelModel.map_clear_spec s.native
    rw [show std.collections.hash.map.HashMap.clear s.native = Result.ok _ from rfl, WP.spec_ok] at hspec
    exact ⟨_, hspec⟩
  have h0 : StoreInv W G { s with native := vs0 } ev :=
    h.transport (by cases h.clearable; constructor <;> assumption) (fun _ _ h => h) rfl rfl (fun _ _ h => h)
      h.cache.scopes h.scopesValid h.scopesBound h.lastScopeValid
      (hnat := fun _ _ hm => by simp [hent] at hm)
  have h1 : StoreInv W' G { s with native := vs0 } ev :=
    h0.mono_world_of_native hX (fun _ _ hm => by simp [hent] at hm)
  exact h1.transport (by cases h1.clearable; constructor <;> assumption) (fun _ _ h => h) rfl rfl (fun _ _ h => h)
    h1.cache.scopes h1.scopesValid h1.scopesBound h1.lastScopeValid (hnat := hn)

/-- The store `stage_store` selects carries the context's generation. -/
theorem stage_store_generation {inp : parse.Input} {checks : nbe.Store} {ctx : synthetic.Context}
    {s rest : nbe.Store} (h : parse.Input.stage_store inp checks ctx = Result.ok (s, rest)) :
    s.generation = some ctx.generation := by
  obtain ⟨selected, -, hsel, hs⟩ := stage_store_fields h
  rw [hs]
  simpa using for_context_generation hsel

/-- The store `stage_store` selects for a stage from the previous checker's store `s`: at a retained
generation it keeps the ghost and the local context, at a new generation it starts from the initial
ghost. -/
theorem stage_store_inv {W W' : World} {G : Ghost} {s s' : nbe.Store} {ev : env.Environment}
    {ctx : synthetic.Context} {inp : parse.Input} {rest : nbe.Store}
    (hX : WorldExtends W W') (hs : StoreInv W G s ev)
    (hsel : parse.Input.stage_store inp s ctx = Result.ok (s', rest)) (native : NativeOK W' ⟨s', ev⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok s.verdict_known → NativeOK W' ⟨s, ev⟩) :
    ∃ G', StoreInv W' G' s' ev ∧ ((G' = G ∧ s'.context = s.context) ∨ (G' = Ghost.init ∧ s'.context = 0#u32)) := by
  obtain ⟨selected, _, hc, hfields⟩ := stage_store_fields hsel
  have oldInv := hs.mono_world_with_native hX (vs := s'.native) (by exact native)
  obtain ⟨G', hinv, _, hkeep, hreset⟩ := store_for_context_inv (fun _ => ⟨_, oldInv⟩) nativeOld hc
  have finalInv : StoreInv W' G' s' ev := by
    rw [hfields]
    exact hinv.mono_world_with_native (.refl W') (by exact native)
  have hsctx : s'.context = selected.context := by rw [hfields]
  refine ⟨G', finalInv, ?_⟩
  rw [hsctx]
  by_cases kept : s.generation = none ∨ s.generation = some ctx.generation
  · exact .inl (hkeep kept)
  · cases hg : s.generation with
    | none => exact (kept (.inl hg)).elim
    | some g =>
      have hne : g ≠ ctx.generation := fun h => kept (.inr (h ▸ hg))
      exact .inr ⟨(hreset g hg hne).1, (hreset g hg hne).2.1⟩

/-- A stage's continuing checker over the store `stage_store` selected from the previous checker's
store: its engine satisfies `Inv` and `OuterOK` in a world extending the previous checker's, with the
previous ghost locals at a retained generation and none at a new one. -/
theorem phase_selected {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker} {G : Ghost} {Δ : Ctx}
    {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp : parse.Input} {rest : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hE' : EnvOK ck.en.t ev' ctx' rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : ArenaExtends ck.en.env.names ev'.names)
    (hkn : nbe.Known.new ev' ctx' = Result.ok ck.en.known) (hKO : KnownOK ev' ctx' ck.en.known)
    (hauth : ∀ n, NativeMatch ck.en.t ck.en.env ck.en.context n → NativeMatch ck.en.t ev' ctx' n)
    (hsel : parse.Input.stage_store inp ck.en.s ctx' = Result.ok (s', rest))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.continuing ck.en.t ev' ctx' s' params unsafe_ ck.en.locals ck.en.local_binders = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      WorldExtends (engineWorld ck.en) (engineWorld ck2.en) ∧ (G'.locals = G.locals ∨ G'.locals = Ghost.init.locals) ∧
      ck2.en.locals = ck.en.locals ∧ ck2.en.local_binders = ck.en.local_binders ∧ ck2.en.t = ck.en.t ∧
      ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.gadgets = none ∧
      Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧ Δ'.partial_ = false := by
  have hX := continuing_extends ho hE' hsub hnames hkn hauth h
  obtain ⟨G', hst, hcase⟩ :=
    stage_store_inv (ev := ev') hX (StoreInv.env_grow hinv.toStoreInv ho.env hE' hsub) hsel native nativeOld
  have hopen : ∀ (lid : Nat) (l : LocalCode), G'.locals s'.context.val lid = some l →
      ∃ tyExpr, ck.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence (engineWorld ck2.en) G'.locals (.dependent s'.context.val) (.eval CEnv.empty tyExpr l.ty) := by
    rcases hcase with ⟨rfl, hc⟩ | ⟨rfl, -⟩
    · rw [hc]; exact hinv.openLocals_mono hX
    · intro _ _ hl; cases hl
  obtain ⟨G'', Δ', hinv2, ho2, -, hGl, rest⟩ :=
    phase_continuing ho hE' hsub hnames hkn hKO hauth hst hopen hNat h
  refine ⟨G'', Δ', hinv2, ho2, hX, ?_, rest⟩
  rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl hGl
  · exact .inr hGl
/-- A stage's fresh checker over the store `stage_store` selected from the previous checker's store,
at grown terms: its engine satisfies `Inv` and `OuterOK` in a world extending the previous checker's. -/
theorem phase_selected_fresh {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker} {G : Ghost} {Δ : Ctx}
    {t' : term.Terms} {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp : parse.Input} {rest : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hE' : EnvOK t' ev' ctx' rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hxN : TermArenasExtend ck.en.t.scope t'.scope) (hxL : ArenaExtends ck.en.t.u.levels t'.u.levels)
    (hnames : ArenaExtends ck.en.env.names ev'.names)
    (hkn : nbe.Known.new ev' ctx' = Result.ok ck.en.known) (hKO : KnownOK ev' ctx' ck.en.known)
    (hauth : ∀ n, NativeMatch ck.en.t ck.en.env ck.en.context n → NativeMatch t' ev' ctx' n)
    (hsel : parse.Input.stage_store inp ck.en.s ctx' = Result.ok (s', rest))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.with_safety t' ev' ctx' s' params unsafe_ = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      WorldExtends (engineWorld ck.en) (engineWorld ck2.en) ∧ StoreInv (engineWorld ck2.en) G' ck2.en.s ev' ∧
      ck2.en.t = t' ∧ ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.en.known = ck.en.known ∧
      ck2.en.locals.val = [] ∧ Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧
      Δ'.partial_ = false ∧ ck2.gadgets = none := by
  obtain ⟨ht, hev, hctx, hknew, -, -, -, -⟩ := checker_with_safety_fields h
  have hkn' : ck2.en.known = ck.en.known := Result.ok_injective (hknew.symm.trans hkn)
  have hW : WorldOf t' ev' ctx' ck.en.known (engineWorld ck2.en) := fun en ht' hev' hc' hk' =>
    engineWorld_congr (ht'.trans ht.symm) (hev'.trans hev.symm) (hc'.trans hctx.symm) (hk'.trans hkn'.symm)
  have hX : WorldExtends (engineWorld ck.en) (engineWorld ck2.en) :=
    engineWorld_extends_grow (by rw [ht]; exact hxN) (by rw [ht]; exact hxL) ho.env.table
      (by rw [hev]; exact hE'.table) hsub (by rw [hev]; exact hnames)
      hkn' (fun n ha => by rw [ht, hev, hctx]; exact hauth n ha)
  obtain ⟨G', hst, -⟩ :=
    stage_store_inv (ev := ev') hX (StoreInv.env_grow hinv.toStoreInv ho.env hE' hsub) hsel native nativeOld
  obtain ⟨G'', Δ', hinv2, ho2, -, hst2, ht2, hev2, hctx2, hkn2, hl, hpar, huns, hpart, hgad⟩ :=
    checker_with_safety_ok (rows := rows') h hok hlw hinst hE' hkn hKO hW hNat hst
  exact ⟨G'', Δ', hinv2, ho2, hX, hst2, ht2, hev2, hctx2, hkn2, hl, hpar, huns, hpart, hgad⟩
/-- The store `stage_store` selects at a context of a new generation, from a store of an older one: its
values start afresh, so it satisfies the store invariant under the initial ghost in any world that
authorizes its verdicts, with no relation to the previous store's world. -/
theorem stage_store_inv_reset {W' : World} {s s' : nbe.Store} {ev : env.Environment}
    {ctx : synthetic.Context} {inp : parse.Input} {rest : nbe.Store} {g : U64}
    (hg : s.generation = some g) (hne : g ≠ ctx.generation)
    (hsel : parse.Input.stage_store inp s ctx = Result.ok (s', rest)) (native : NativeOK W' ⟨s', ev⟩)
    (nativeOld : synthetic.Context.impl.known ctx = Result.ok s.verdict_known → NativeOK W' ⟨s, ev⟩) :
    StoreInv W' Ghost.init s' ev ∧ s'.context = 0#u32 := by
  obtain ⟨selected, _, hc, hfields⟩ := stage_store_fields hsel
  have noKeep : ¬ (s.generation = none ∨ s.generation = some ctx.generation) := by
    rw [hg]
    rintro (h | h)
    · cases h
    · exact hne (Option.some.inj h)
  obtain ⟨G', hinv, _, _, hreset⟩ := store_for_context_inv (G := Ghost.init)
    (fun h => (noKeep h).elim) nativeOld hc
  obtain ⟨rfl, hzero, _⟩ := hreset g hg hne
  have finalInv : StoreInv W' Ghost.init s' ev := by
    rw [hfields]
    exact hinv.mono_world_with_native (.refl W') (by exact native)
  exact ⟨finalInv, by rw [hfields]; exact hzero⟩

/-- A stage's continuing checker over the store `stage_store` selected at a context of a new generation:
its engine satisfies `Inv` and `OuterOK` in its own world, at the context's known record, under the initial
ghost, with no relation to the previous checker's world. No reopened local is materialized at entry; the
stage's run materializes a local on first use by evaluating its source type in the stage's own store and
world, which is all the invariant asks of a local (`OpenLocalsOK`). -/
theorem phase_selected_reset {rows rows' : U32 → Option env.Decl} {ck ck2 : check.Checker}
    {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp : parse.Input} {rest : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {kn' : nbe.Known} {g : U64}
    (ho : OuterOK rows ck.en) (hE' : EnvOK ck.en.t ev' ctx' rows')
    (hkn : nbe.Known.new ev' ctx' = Result.ok kn') (hKO : KnownOK ev' ctx' kn')
    (hg : ck.en.s.generation = some g) (hne : g ≠ ctx'.generation)
    (hsel : parse.Input.stage_store inp ck.en.s ctx' = Result.ok (s', rest))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.continuing ck.en.t ev' ctx' s' params unsafe_ ck.en.locals ck.en.local_binders = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧ G'.locals = Ghost.init.locals ∧
      ck2.en.locals = ck.en.locals ∧ ck2.en.local_binders = ck.en.local_binders ∧ ck2.en.t = ck.en.t ∧
      ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.en.known = kn' ∧ ck2.gadgets = none ∧
      Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧ Δ'.partial_ = false := by
  obtain ⟨ht2, hev2, hctx2, hkn2⟩ := checker_continuing_fields h
  have hkn2' : ck2.en.known = kn' := Result.ok_injective (hkn2.symm.trans hkn)
  have hW : WorldOf ck.en.t ev' ctx' kn' (engineWorld ck2.en) := fun en ht hev hc hk =>
    engineWorld_congr (ht.trans ht2.symm) (hev.trans hev2.symm) (hc.trans hctx2.symm) (hk.trans hkn2'.symm)
  obtain ⟨hst, -⟩ := stage_store_inv_reset (ev := ev') hg hne hsel native nativeOld
  obtain ⟨G'', Δ', hinv2, ho2, -, -, hGl, -, -, -, hloc, hlb, hte, heve, hgad, hpar, huns, hpart⟩ :=
    checker_continuing_ok (rows := rows') h ho.store ho.levels ho.inst hE' hkn hKO hW hNat hst
      (fun _ _ hl => by simp [Ghost.init] at hl)
  exact ⟨G'', Δ', hinv2, ho2, hGl, hloc, hlb, hte, heve, hctx2, hkn2', hgad, hpar, huns, hpart⟩
/-- A stage's fresh checker over the store `stage_store` selected at a context of a new generation: its
engine satisfies `Inv` and `OuterOK` in its own world, at the context's known record, under the initial
ghost. -/
theorem phase_selected_fresh_reset {rows' : U32 → Option env.Decl} {ck ck2 : check.Checker}
    {t' : term.Terms} {ev' : env.Environment} {ctx' : synthetic.Context} {s' : nbe.Store} {inp : parse.Input} {rest : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {kn' : nbe.Known} {g : U64}
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hE' : EnvOK t' ev' ctx' rows') (hkn : nbe.Known.new ev' ctx' = Result.ok kn') (hKO : KnownOK ev' ctx' kn')
    (hg : ck.en.s.generation = some g) (hne : g ≠ ctx'.generation)
    (hsel : parse.Input.stage_store inp ck.en.s ctx' = Result.ok (s', rest))
    (native : NativeOK (engineWorld ck2.en) ⟨s', ev'⟩)
    (nativeOld : synthetic.Context.impl.known ctx' = Result.ok ck.en.s.verdict_known →
      NativeOK (engineWorld ck2.en) ⟨ck.en.s, ev'⟩)
    (hNat : ∀ n, (engineWorld ck2.en).authorized n → NatReservedOK (engineWorld ck2.en))
    (h : check.Checker.with_safety t' ev' ctx' s' params unsafe_ = Result.ok ck2) :
    ∃ G' Δ', Inv (engineWorld ck2.en) G' Δ' ck2.en ∧ OuterOK rows' ck2.en ∧
      StoreInv (engineWorld ck2.en) G' ck2.en.s ev' ∧
      ck2.en.t = t' ∧ ck2.en.env = ev' ∧ ck2.en.context = ctx' ∧ ck2.en.known = kn' ∧
      ck2.en.locals.val = [] ∧ Δ'.params = params.val ∧ Δ'.unsafe_ = unsafe_ ∧
      Δ'.partial_ = false ∧ ck2.gadgets = none := by
  obtain ⟨ht, hev, hctx, hknew, -, -, -, -⟩ := checker_with_safety_fields h
  have hkn' : ck2.en.known = kn' := Result.ok_injective (hknew.symm.trans hkn)
  have hW : WorldOf t' ev' ctx' kn' (engineWorld ck2.en) := fun en ht' hev' hc' hk' =>
    engineWorld_congr (ht'.trans ht.symm) (hev'.trans hev.symm) (hc'.trans hctx.symm) (hk'.trans hkn'.symm)
  obtain ⟨hst, -⟩ := stage_store_inv_reset (ev := ev') hg hne hsel native nativeOld
  obtain ⟨G'', Δ', hinv2, ho2, -, hst2, ht2, hev2, hctx2, hkn2, hl, hpar, huns, hpart, hgad⟩ :=
    checker_with_safety_ok (rows := rows') h hok hlw hinst hE' hkn hKO hW hNat hst
  exact ⟨G'', Δ', hinv2, ho2, hst2, ht2, hev2, hctx2, hkn2, hl, hpar, huns, hpart, hgad⟩
end Layered.Check
