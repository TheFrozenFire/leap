import Layered.Check.Scoping
import Layered.Check.LitReplays
import Layered.MutualFixpoint
import Layered.Nbe.Physical.Failure
import Layered.Check.TermsPrivExt
import Layered.Check.WorldIn
import Layered.Check.MapFlat

/-!
# Quoting under the Engine Invariant (`nbe.rs`: `quote`, `quote_body`)

`Engine::quote` reads a value back into the term store. It interleaves engine calls (`lam_domain`,
`fresh`, `apply`, `instantiate`) with term store writes (`Terms::node`, `Terms::app`,
`Terms::constant`, `export_level`). Every engine call runs in the world of the engine at that point,
and every write moves `Inv` forward to the world of the written engine (`Inv.node_step`,
`Inv.level_step`). Quoting a value that reads in the current frame keeps `Inv` in the engine's own
world and `OuterOK`, only grows the store, the ghost state and the term arenas, and returns a term
of the written store.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

fixpoint_block Proof.Quote for Kernel.nbe.Engine.quote relative_to Kernel.nbe.Engine

namespace Layered.Check

variable {rows : U32 → Option env.Decl}

/-- What quoting and the checker's steps keep: `Inv` in the engine's own world, `OuterOK`, a store,
ghost state, term arenas, world and checker locals that only grow, and the engine's environment,
context, known constants and binder depth. -/
structure QuotePost (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (G' : Ghost) : Prop where
  inv : Inv (engineWorld en') G' Δ en'
  outer : OuterOK rows en'
  ext : StoreExtends (EngineRd en) (EngineRd en')
  ghost : GhostExtends G G' (EngineRd en)
  xN : TermArenasExtend en.t.scope en'.t.scope
  xL : ArenaExtends en.t.u.levels en'.t.u.levels
  env : en'.env = en.env
  context : en'.context = en.context
  known : en'.known = en.known
  locals : ∃ added, en'.locals.val = en.locals.val ++ added
  d : en'.d = en.d
  wx : WorldExtends (engineWorld en) (engineWorld en')
  generation : en'.s.generation = en.s.generation
  native : en'.s.native = en.s.native
  verdictKnown : en'.s.verdict_known = en.s.verdict_known

theorem QuotePost.refl {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv (engineWorld en) G Δ en)
    (ho : OuterOK rows en) : QuotePost rows G Δ en en G := by
  exact ⟨hinv, ho, .refl _, .refl _ _, .refl _, .refl _,
    rfl, rfl, rfl, ⟨[], by simp⟩, rfl, .refl _, rfl, rfl, rfl⟩

theorem QuotePost.trans {G G1 G2 : Ghost} {Δ : Ctx} {en en1 en2 : nbe.Engine}
    (h1 : QuotePost rows G Δ en en1 G1) (h2 : QuotePost rows G1 Δ en1 en2 G2) :
    QuotePost rows G Δ en en2 G2 := by
  refine ⟨h2.inv, h2.outer, h1.ext.trans h2.ext, h1.ghost.trans h2.ghost h1.ext, h1.xN.trans h2.xN,
    h1.xL.trans h2.xL, h2.env.trans h1.env, h2.context.trans h1.context,
    h2.known.trans h1.known, ?_, h2.d.trans h1.d, h1.wx.trans h2.wx,
    h2.generation.trans h1.generation, h2.native.trans h1.native, h2.verdictKnown.trans h1.verdictKnown⟩
  obtain ⟨a1, h1l⟩ := h1.locals
  obtain ⟨a2, h2l⟩ := h2.locals
  exact ⟨a1 ++ a2, by rw [h2l, h1l, List.append_assoc]⟩

/-- An engine call in the engine's world. -/
theorem QuotePost.of_engine {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (ho : OuterOK rows en)
    (hp : EnginePost (engineWorld en) G Δ en en' G') : QuotePost rows G Δ en en' G' := by
  obtain ⟨ho', hW⟩ := ho.of_post hp
  refine ⟨hW ▸ hp.inv, ho', hp.ext, hp.ghost, ?_, ?_, hp.sameEnv, hp.sameSynContext, hp.sameKnown,
    ⟨[], by rw [hp.sameLocalsVec]; simp⟩, hp.sameD, by rw [hW]; exact .refl _,
    hp.sameGeneration, hp.sameNative, hp.sameVerdictKnown⟩ <;> rw [hp.sameT] <;> exact .refl _

/-- A term store write. -/
theorem QuotePost.of_terms {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (engineWorld { en with t := t' }) G Δ { en with t := t' })
    (ho : OuterOK rows { en with t := t' })
    (hxN : TermArenasExtend en.t.scope t'.scope) (hxL : ArenaExtends en.t.u.levels t'.u.levels)
    (hX : WorldExtends (engineWorld en) (engineWorld { en with t := t' })) :
    QuotePost rows G Δ en { en with t := t' } G := by
  exact ⟨hinv, ho, .refl _, .refl _ _, hxN, hxL, rfl, rfl, rfl, ⟨[], by simp⟩,
    rfl, hX, rfl, rfl, rfl⟩

/-- A run on an engine whose binder and recursion depths were set, followed by setting them again. -/
theorem QuotePost.redepth {G G' : Ghost} {Δ : Ctx} {en e0 en' : nbe.Engine} {x y z w : U32}
    (h : QuotePost rows G Δ e0 en' G') (h0 : e0 = { en with d := x, depth := y }) (hw : w = en.d) :
    QuotePost rows G Δ en { en' with d := w, depth := z } G' := by
  subst h0 hw
  exact ⟨h.inv.with_depths en.d z, h.outer.with_depths en.d z, h.ext, h.ghost, h.xN, h.xL, h.env,
    h.context, h.known, h.locals, rfl, h.wx, h.generation, h.native, h.verdictKnown⟩

/-- Term arenas that grow by private writes: the private arenas and their bases are kept, the node and level arenas
extend, and so does the metadata arena. -/
def PrivGrow (t t' : term.Terms) : Prop := TermsPrivExt t t'

theorem PrivGrow.trans {a b c : term.Terms} (h1 : PrivGrow a b) (h2 : PrivGrow b c) : PrivGrow a c := by
  exact TermsPrivExt.trans h1 h2

theorem PrivGrow.of_outer {en : nbe.Engine} (ho : OuterOK rows en) : PrivGrow en.t en.t := by
  exact TermsPrivExt.of_base ho.store ho.levels ho.inst

theorem PrivGrow.of_eq {en : nbe.Engine} {t' : term.Terms} (ho : OuterOK rows en) (h : t' = en.t) :
    PrivGrow en.t t' := h ▸ PrivGrow.of_outer ho

/-- `Terms::node` writes privately and extends the metadata arena. -/
theorem node_privGrow {en : nbe.Engine} {n : expr_ast.Node} {i : U32} {t' : term.Terms} {r : RawTerm}
    (ho : OuterOK rows en) (hr : RawOfNode (termCell en.t.scope) n r)
    (h : term.Terms.node en.t n = Result.ok (i, t')) : PrivGrow en.t t' := by
  exact (terms_node_priv_ext (PrivGrow.of_outer ho) h hr).1

/-- Interning levels writes privately and keeps the metadata arena. -/
theorem LevelSteps.privExt {t t' : term.Terms} (h : LevelSteps t t') (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) : TermsPrivExt t t' := by
  induction h with
  | refl => exact TermsPrivExt.of_base hok hlw hinst
  | step _ hl ih => exact terms_level_priv_ext ih hl

theorem LevelSteps.privGrow {t t' : term.Terms} (h : LevelSteps t t') (hok : StoreOK t.u.levels t.scope)
    (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t) : PrivGrow t t' := by
  exact h.privExt hok hlw hinst

/-- `FailureOK` against an engine's terms: source terms are cells of its node arena. -/
abbrev FailureAt (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (_f : nbe.Fail := ()) : Prop :=
  ∀ f, en.failure = some f → FailureOK G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) f

/-- A refusal from inside the engine reads back against the engine's terms: a node of the engine's world is a
cell of its node arena. -/
theorem FailureIn.arena {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f : nbe.Fail}
    (ho : OuterOK rows en) (h : FailureIn (engineWorld en) G Δ en f) : FailureAt G Δ en f := by
  intro payload he
  exact FailureOK.mono (.refl _) (.refl _ _) (fun e he => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
    exact termCell_some_lt ho.store.terms.store.packed hx) (h payload he)

/-- An engine post-state that raises no new failure keeps the payload of every failure raised before it. -/
theorem FailureAt.post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Fail}
    (hp : EnginePost W G Δ en en' G') (hkeep : ∀ f', en'.failure = some f' → en.failure = some f')
    (h : FailureAt G Δ en f) : FailureAt G' Δ en' f := by
  sorry

/-- A refusal an engine call in the engine's world returns reads back against the terms it returns. -/
theorem FailureAt.of_engine {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Fail}
    (ho : OuterOK rows en) (hp : EnginePost (engineWorld en) G Δ en en' G')
    (h : FailureIn (engineWorld en) G' Δ en' f) : FailureAt G' Δ en' f := by
  intro payload he
  exact FailureOK.mono (.refl _) (.refl _ _) (fun e he => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
    rw [hp.sameT]
    exact termCell_some_lt ho.store.terms.store.packed hx) (h payload he)

/-- A refusal made from a message records nothing. -/
theorem into_failure_error {e : error_ast.Error error.Diagnostic} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromErrorDiagnostic e = Result.ok f) :
    ∃ e', f = .Error e' := by
  simp only [core.convert.IntoFrom.into, nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from] at h
  exact ⟨_, (Result.ok_injective h).symm⟩

theorem into_failure_str {m : Str} {f : nbe.Failure}
    (h : core.convert.IntoFrom.into nbe.Failure.Insts.CoreConvertFromShared0Str m = Result.ok f) : ∃ e, f = .Error e := by
  simp only [core.convert.IntoFrom.into, nbe.Failure.Insts.CoreConvertFromShared0Str.from] at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  exact ⟨e, (Result.ok_injective h).symm⟩

/-- A quoted term lies in the written store. -/
def QuoteOut (r : core.result.Result U32 nbe.Fail) (en' : nbe.Engine) : Prop :=
  ∀ e, r = .Ok e → e.val < termLen en'.t.scope

/-- A quoted term is clean in every clean world and local table extending the written engine's world
and ghost locals in which the quoted inputs `P` are clean. -/
def QuoteClean (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (U32 → Bool) → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T S_new F_ok, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
    CleanWorld W T Δ.context S_new F_ok → P W S_new F_ok → ∀ e, r = .Ok e → CleanTerm W S_new F_ok e

/-- The gate of string literals. -/
def strGate : LitGate := ⟨false, true⟩

/-- A quoted term holds no string literal in every world and local table extending the written engine's world and
ghost locals whose rows and locals in `F` hold none, when the quoted inputs `P` hold none. -/
def QuoteLit (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T F, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T → LitWorld W strGate F →
    LitTable W strGate F T Δ.context → P W F → ∀ e, r = .Ok e → LitTerm W strGate F e

/-- `quote` on a value that reads in the current frame. -/
def QuoteSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteClean en' G' Δ (fun W S F => CleanVal W S F a) r ∧ QuoteLit en' G' Δ (fun W F => LitVal W strGate F a) r ∧
      (∀ f, r = .Err f → FailureAt G' Δ en' f) ∧ PrivGrow en.t en'.t

/-! ### Helpers -/

theorem QuotePost.lt {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    (ho : OuterOK rows en) {e : U32} (he : e.val < termLen en.t.scope) :
    e.val < termLen en'.t.scope := by
  exact Nat.lt_of_lt_of_le he
    (arenaLen_le_of_extends ho.store.terms.store.packed h.outer.store.terms.store.packed h.xN.packed)

/-- A quoting step that raises no new failure keeps the payload of every failure raised before it. -/
theorem FailureAt.quote {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {f : nbe.Fail} (hp : QuotePost rows G Δ en en' G') (ho : OuterOK rows en)
    (hkeep : ∀ f', en'.failure = some f' → en.failure = some f') (h : FailureAt G Δ en f) :
    FailureAt G' Δ en' f := by
  sorry

theorem OuterOK.decodes {en : nbe.Engine} (ho : OuterOK rows en) {e : U32}
    (he : e.val < termLen en.t.scope) : ∃ raw, RawTermDenotes (termCell en.t.scope) e raw :=
  ho.store.terms.decodes e he

/-- `Terms::node` as a quoting step. -/
theorem QuotePost.node (hF : NativeAuthorizedFrame) {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {n : expr_ast.Node} {i : U32} {t' : term.Terms} {r : RawTerm}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hr : RawOfNode (termCell en.t.scope) n r) (_hfree : ∀ v, n = .Free v → en.locals.val ≠ [])
    (h : term.Terms.node en.t n = Result.ok (i, t')) :
    QuotePost rows G Δ en { en with t := t' } G ∧ i.val < termLen t'.scope ∧
      Found t'.scope n i := by
  obtain ⟨hinv', ho', hX, hxN, hxL, hraw⟩ := hinv.node_step hF ho hr h
  have hfd := (terms_node_spec ho.store.terms.store h).2.2.2.1
  refine ⟨QuotePost.of_terms hinv' ho' hxN hxL hX, ?_, hfd⟩
  exact rawTermDenotes_lt ho'.store.terms.store hraw

theorem QuotePost.later {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G')
    {W : World} {T : LocalTable} (hX : WorldExtends (engineWorld en') W) (hT : LocalTable.Grows G'.locals T) :
    WorldExtends (engineWorld en) W ∧ LocalTable.Grows G.locals T :=
  ⟨h.wx.trans hX, fun c i l hl => hT c i l (h.ghost.locals c i l hl)⟩

theorem QuotePost.locals_le {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : QuotePost rows G Δ en en' G') :
    en.locals.val.length ≤ en'.locals.val.length := by
  obtain ⟨ad, had⟩ := h.locals
  rw [had, List.length_append]
  omega

theorem QuoteClean.err {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {P : World → (U32 → Bool) → (Nat → Prop) → Prop}
    {f : nbe.Fail} : QuoteClean en G Δ P (.Err f) := fun _ _ _ _ _ _ _ _ _ he => by cases he

theorem QuoteClean.mono {G1 G2 : Ghost} {Δ : Ctx} {en1 en2 : nbe.Engine}
    {P Q : World → (U32 → Bool) → (Nat → Prop) → Prop} {r : core.result.Result U32 nbe.Fail}
    (h : QuoteClean en1 G1 Δ P r) (hp : QuotePost rows G1 Δ en1 en2 G2) (hPQ : ∀ W S F, Q W S F → P W S F) :
    QuoteClean en2 G2 Δ Q r := fun W T S F hX hT hW hQ =>
  h W T S F (hp.later hX hT).1 (hp.later hX hT).2 hW (hPQ W S F hQ)

/-- A node written to an engine's store is clean in a later world when its node is. -/
theorem clean_found {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} (hX : WorldExtends (engineWorld en) W)
    (h : TermNodeClean W S_new F_ok n) : CleanTerm W S_new F_ok i := by
  obtain ⟨old, hc, hs⟩ := hf
  exact CleanTerm.of_same (hX.node i old hc) hs h

theorem QuoteLit.err {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {P : World → (Nat → Prop) → Prop}
    {f : nbe.Fail} : QuoteLit en G Δ P (.Err f) := fun _ _ _ _ _ _ _ _ _ he => by cases he

theorem QuoteLit.mono {G1 G2 : Ghost} {Δ : Ctx} {en1 en2 : nbe.Engine}
    {P Q : World → (Nat → Prop) → Prop} {r : core.result.Result U32 nbe.Fail}
    (h : QuoteLit en1 G1 Δ P r) (hp : QuotePost rows G1 Δ en1 en2 G2) (hPQ : ∀ W F, Q W F → P W F) :
    QuoteLit en2 G2 Δ Q r := fun W T F hX hT hW hL hQ =>
  h W T F (hp.later hX hT).1 (hp.later hX hT).2 hW hL (hPQ W F hQ)

/-- What a term node needs to hold no string literal given its children. -/
def TermNodeLit (W : World) (F : Nat → Prop) : expr_ast.Node → Prop
  | .Free v => F v.val
  | .Proj _ _ r => LitTerm W strGate F r
  | .App f a => LitTerm W strGate F f ∧ LitTerm W strGate F a
  | .Lam d b => LitTerm W strGate F d ∧ LitTerm W strGate F b
  | .Pi d b => LitTerm W strGate F d ∧ LitTerm W strGate F b
  | .Let t v b => LitTerm W strGate F t ∧ LitTerm W strGate F v ∧ LitTerm W strGate F b
  | .Str _ => False
  | _ => True

theorem LitTerm.of_termNode {W : World} {F : Nat → Prop} {x : U32} {n : expr_ast.Node} (hx : W.node x = some n)
    (h : TermNodeLit W F n) : LitTerm W strGate F x := by
  refine ⟨fun ht => ?_, fun i hi => ?_⟩
  · cases ht with
    | nat hg _ => cases hg
    | str _ h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.1 hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs => rw [hx] at h0; cases h0; exact h.1.1 hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.1 hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.1 hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.1 hs
  · cases hi with
    | free h0 => rw [hx] at h0; cases h0; exact h
    | projRecv h0 hs => rw [hx] at h0; cases h0; exact h.2 _ hs
    | appL h0 hs | lamDom h0 hs | piDom h0 hs | letTy h0 hs => rw [hx] at h0; cases h0; exact h.1.2 _ hs
    | appR h0 hs | lamBody h0 hs | piBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2 _ hs
    | letVal h0 hs => rw [hx] at h0; cases h0; exact h.2.1.2 _ hs
    | letBody h0 hs => rw [hx] at h0; cases h0; exact h.2.2.2 _ hs

/-- A node written to an engine's store holds no string literal in a later world when its node holds none. -/
theorem lit_found {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {F : Nat → Prop} (hX : WorldExtends (engineWorld en) W) (h : TermNodeLit W F n) :
    LitTerm W strGate F i := by
  obtain ⟨old, hc, hs⟩ := hf
  refine LitTerm.of_termNode (hX.node i old hc) ?_
  cases old <;> cases n <;> simp_all [NodeSame, TermNodeLit]

theorem knownAgrees_self_str (k : nbe.Known) : KnownAgrees k k strGate := by
  simp [KnownAgrees, strGate]

/-- The outputs of evidence on string-free inputs hold no string literal in a later world whose rows and locals hold
none. -/
theorem lit_out_ev {W₀ W : World} {T₀ T : LocalTable} {o : LocalOrigin} {Δ : Ctx} {F : Nat → Prop} {f : Form}
    (hev : Evidence W₀ T₀ o f) (ho : o.Allows Δ) (hX : WorldExtends W₀ W) (hT : LocalTable.Grows T₀ T)
    (hW : LitWorld W strGate F) (hL : LitTable W strGate F T Δ.context) (hin : LitInputs W strGate F f) :
    LitOutputs W strGate F f :=
  Replays.lit_outputs (knownAgrees_self_str W.known) hW hL ((Evidence.replays hev ho).mono hX hT) hin
    (Δ' := { Δ with locals := T Δ.context }) ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem range_next_cases {iter iter' : core.ops.range.Range Usize} {o : Option Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (o, iter')) :
    (iter.«end».val ≤ iter.start.val ∧ o = none ∧ iter = iter') ∨
    (iter.start.val < iter.«end».val ∧ o = some iter.start ∧
      iter'.start.val = iter.start.val + 1 ∧ iter'.«end» = iter.«end») := by
  have hs := Leap.Refinement.Models.range_next_usize_spec h
  by_cases hlt : iter.start.val < iter.«end».val
  · obtain ⟨ho, hs', he'⟩ := hs.1 hlt
    exact .inr ⟨hlt, ho, hs', he'⟩
  · have hge : iter.«end».val ≤ iter.start.val := Nat.le_of_not_lt hlt
    obtain ⟨ho, hi'⟩ := hs.2 hge
    exact .inl ⟨hge, ho, hi'.symm⟩

theorem quote_loop0_frame (v : nbe.V) (h : nbe.Head) (sp n : U32) (l : nbe.List) (c : nbe.Class)
    (sp1 n1 : U32) (l1 : nbe.List) (e : env.Environment) (c1 : synthetic.Context) :
    ∀ (iter : core.ops.range.Range Usize) (en : nbe.Engine) (levels : alloc.vec.Vec U32)
      (out : nbe.Engine × alloc.vec.Vec U32),
      nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en h sp n l c sp1 n1 l1 levels e c1 = Result.ok out →
      ∃ t', out.1 = { en with t := t' } ∧ LevelSteps en.t t' := by
  partial_induct
    nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
  intro loop ih iter en levels out hl
  obtain ⟨⟨o, iter1⟩, _, hl⟩ := bind_eq_ok hl
  cases o with
  | none => cases Result.ok_injective hl; exact ⟨en.t, rfl, .refl⟩
  | some i =>
    obtain ⟨i1, _, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨i2, en1⟩, hex, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨_, back⟩, _, hl⟩ := bind_eq_ok hl
    obtain ⟨t1, ht1, hs1⟩ := export_level_frame _ _ _ hex
    obtain ⟨t2, ht2, hs2⟩ := ih _ _ _ _ hl
    simp only at ht1
    subst ht1
    exact ⟨t2, ht2, hs1.trans hs2⟩

/-- A value whose `Local` head is usable in the current frame belongs to the current context, whose
locals all come from the checker's locals. -/
theorem _root_.Layered.Nbe.Physical.Inv.locals_ne_of_local {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv W G Δ en)
    {v : nbe.V} {id sp : U32} {vs : List nbe.V} {li : nbe.LocalInfo}
    (hsv : (EngineRd en).slotVal v = some (.Neutral (.Local id) sp)) (hsp : SpineHandles (EngineRd en) sp vs)
    (hli : en.s.locals.val[id.val]? = some li) (ha : (G.handles.val v).Allows Δ) : en.locals.val ≠ [] := by
  obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Local id) sp vs hsv hsp
  rw [hGv] at ha
  have hh := LocalOrigin.join_allows_left ha
  have hhd : headOrigin G (EngineRd en) (.Local id) = G.handles.val li.head := by
    simp only [headOrigin]
    change (match en.s.locals.val[id.val]? with
      | some info => G.handles.val info.head
      | none => .independent) = _
    rw [hli]
  rw [hhd] at hh
  obtain ⟨c, ty, _, _, _, _, hhead, hloc⟩ := hinv.localHead id li hli
  rw [hhead] at hh
  have hc : Δ.context = c := hh
  subst hc
  obtain ⟨tyExpr, hget, _⟩ := hinv.extra.openLocals id.val _ hloc
  intro hnil
  rw [hnil] at hget
  simp at hget

/-- The spine arguments of a quoted neutral read in the current frame after quoting its head. -/
theorem spine_args_pre {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {v : nbe.V} {hd : nbe.Head}
    {sp : U32} {es : List CVal} (hinv : Inv (engineWorld en) G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hspr : Reads (EngineRd en) .spine sp es)
    (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hp : QuotePost rows G Δ en e G1) {s1 : nbe.Spine} (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j, j < s1.len.val → ∃ w a, e.s.spine_args.val[s1.start.val + j]? = some w ∧
      ReadsVal (EngineRd e) w a ∧ a.Below e.d.val ∧ (G1.handles.val w).Allows Δ := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    obtain ⟨_, husable⟩ := hinv.neuOrigin v hd sp vs hsv ⟨s1, hnd, hvlen, hargs⟩
    intro j hj
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    refine ⟨vs[j], es[j]'(hlen ▸ hjv), hp.ext.spine_args _ _ (hargs j hjv), (hreads j hjv).mono hp.ext,
      ?_, ?_⟩
    · rw [hp.d]; exact hbel _ (List.getElem_mem _)
    · rw [hp.ghost.valOrigin (hreads j hjv)]
      exact husable _ (List.getElem_mem _) Δ ha

/-- The spine arguments of a quoted neutral read as its spine's values. -/
theorem spine_args_mem {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {sp : U32} {es : List CVal}
    (hspr : Reads (EngineRd en) .spine sp es) (hp : QuotePost rows G Δ en e G1) {s1 : nbe.Spine}
    (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j w a, j < s1.len.val → e.s.spine_args.val[s1.start.val + j]? = some w → ReadsVal (EngineRd e) w a →
      a ∈ es := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    intro j w a hj hw hra
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    have hww := hp.ext.spine_args _ _ (hargs j hjv)
    rw [hw] at hww
    cases hww
    cases Reads.functional ((hreads j hjv).mono hp.ext) hra
    exact List.getElem_mem _

theorem engine_lam_domain_sound (W : World) :
    LamDomainSpec W nbe.Engine.lam_domain :=
  Proof.Core.lam_domain.eq_functions ▸ (core_fixpoint_contract W).lam_domain

theorem engine_instantiate_sound (W : World) :
    InstantiateSpec W nbe.Engine.instantiate :=
  Proof.Core.instantiate.eq_functions ▸ (core_fixpoint_contract W).instantiate

theorem LocalOrigin.join_allows {a b : LocalOrigin} {Δ : Ctx} (ha : a.Allows Δ) (hb : b.Allows Δ) :
    (a.join b).Allows Δ := by
  cases a <;> cases b <;> simp_all [LocalOrigin.join, LocalOrigin.Allows]

/-! ### Quoting under an authorization mode -/

/-- What quoting and reading back keep, in the world of the engine under a mode (`worldIn`): `Inv` there, what that
world needs to match the engine, a store and ghost state that only grow, term arenas that grow privately, and the
engine's checker locals, environment, context, known constants and binder depth. -/
structure ReadbackPostIn (A : Bool) (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (G' : Ghost) : Prop where
  inv : Inv (worldIn A en') G' Δ en'
  outer : OuterOKIn A rows en'
  ext : StoreExtends (EngineRd en) (EngineRd en')
  ghost : GhostExtends G G' (EngineRd en)
  xN : TermArenasExtend en.t.scope en'.t.scope
  xL : ArenaExtends en.t.u.levels en'.t.u.levels
  env : en'.env = en.env
  context : en'.context = en.context
  known : en'.known = en.known
  sameLocals : en'.locals = en.locals
  d : en'.d = en.d
  wx : WorldExtends (worldIn A en) (worldIn A en')
  generation : en'.s.generation = en.s.generation
  native : en'.s.native = en.s.native
  verdictKnown : en'.s.verdict_known = en.s.verdict_known
  grow : PrivGrow en.t en'.t
  map : ArcGetMutLaw → Layered.Session.MapKeep en.t en'.t

namespace ReadbackPostIn

variable {A : Bool}

theorem refl {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) :
    ReadbackPostIn A rows G Δ en en G := by
  exact ⟨hinv, ho, .refl _, .refl _ _, TermArenasExtend.refl _, ArenaExtends.refl _, rfl, rfl, rfl, rfl, rfl,
    WorldExtends.refl _, rfl, rfl, rfl, TermsPrivExt.of_base ho.store ho.levels ho.inst,
    fun _ => Layered.Session.MapKeep.refl _⟩

theorem trans {G G1 G2 : Ghost} {Δ : Ctx} {en en1 en2 : nbe.Engine} (h1 : ReadbackPostIn A rows G Δ en en1 G1)
    (h2 : ReadbackPostIn A rows G1 Δ en1 en2 G2) : ReadbackPostIn A rows G Δ en en2 G2 := by
  exact ⟨h2.inv, h2.outer, h1.ext.trans h2.ext, h1.ghost.trans h2.ghost h1.ext, h1.xN.trans h2.xN, h1.xL.trans h2.xL,
    h2.env.trans h1.env, h2.context.trans h1.context, h2.known.trans h1.known, h2.sameLocals.trans h1.sameLocals,
    h2.d.trans h1.d, h1.wx.trans h2.wx, h2.generation.trans h1.generation,
    h2.native.trans h1.native, h2.verdictKnown.trans h1.verdictKnown, h1.grow.trans h2.grow,
    fun hA => (h1.map hA).trans (h2.map hA)⟩

/-- An engine call in the engine's world under the mode. -/
theorem of_engine {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (ho : OuterOKIn A rows en)
    (hp : EnginePost (worldIn A en) G Δ en en' G') : ReadbackPostIn A rows G Δ en en' G' := by
  obtain ⟨ho', hW⟩ := ho.of_post hp
  have hg : PrivGrow en.t en'.t := by
    rw [hp.sameT]; exact TermsPrivExt.of_base ho.store ho.levels ho.inst
  refine ⟨hW ▸ hp.inv, ho', hp.ext, hp.ghost, ?_, ?_, hp.sameEnv, hp.sameSynContext, hp.sameKnown,
    hp.sameLocalsVec, hp.sameD, by rw [hW]; exact WorldExtends.refl _, hp.sameGeneration,
    hp.sameNative, hp.sameVerdictKnown, hg, fun _ => ?_⟩
  · rw [hp.sameT]; exact .refl _
  · rw [hp.sameT]; exact .refl _
  · unfold Layered.Session.MapKeep; rw [hp.sameT]

/-- A term store write that keeps the private arenas and grows the metadata arena. The metadata overlay reads in
the grown arena as it did before. -/
theorem of_write (hF : NativeAuthorizedFrame) {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hg : PrivGrow en.t t')
    (hm : ArcGetMutLaw → Layered.Session.MapKeep en.t t') :
    ReadbackPostIn A rows G Δ en { en with t := t' } G := by
  obtain ⟨hinv', ho', hX⟩ := hinv.term_stepIn (fun _ => hF) ho (lv := en.locals) (lb := en.local_binders)
    (xs := []) (by simp) hg.1 hg.2.1 hg.2.2.1 (TermsPrivExt.nodesExt hg) (TermsPrivExt.levelsExt hg)
  exact ⟨hinv', ho', .refl _, .refl _ _, TermsPrivExt.nodesExt hg, TermsPrivExt.levelsExt hg,
    rfl, rfl, rfl, rfl, rfl, hX, rfl, rfl, rfl, hg, hm⟩

/-- `Terms::node`. -/
theorem node (hF : NativeAuthorizedFrame) {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : expr_ast.Node} {i : U32}
    {t' : term.Terms} {r : RawTerm} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hr : RawOfNode (termCell en.t.scope) n r) (_hfree : ∀ v, n = .Free v → en.locals.val ≠ [])
    (h : term.Terms.node en.t n = Result.ok (i, t')) :
    ReadbackPostIn A rows G Δ en { en with t := t' } G ∧ i.val < termLen t'.scope ∧
      Found t'.scope n i := by
  have hfd := (terms_node_spec ho.store.terms.store h).2.2.2.1
  have hg := (terms_node_priv_ext (TermsPrivExt.of_base ho.store ho.levels ho.inst) h hr).1
  have hp := of_write hF hinv ho hg fun _ => Layered.Session.terms_node_mapKeep h
  exact ⟨hp, termCell_some_lt hp.outer.store.terms.store.packed hfd.choose_spec.1, hfd⟩

/-- Interning levels. -/
theorem of_levels (hF : NativeAuthorizedFrame) {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hls : LevelSteps en.t t') :
    ReadbackPostIn A rows G Δ en { en with t := t' } G :=
  of_write hF hinv ho (hls.privGrow ho.store ho.levels ho.inst) fun hA => Layered.Session.LevelSteps.mapKeep hA hls

/-- A run on an engine whose binder and recursion depths were set, followed by setting them again. -/
theorem redepth {G G' : Ghost} {Δ : Ctx} {en e0 en' : nbe.Engine} {x y z w : U32}
    (h : ReadbackPostIn A rows G Δ e0 en' G') (h0 : e0 = { en with d := x, depth := y }) (hw : w = en.d) :
    ReadbackPostIn A rows G Δ en { en' with d := w, depth := z } G' := by
  subst h0 hw
  exact ⟨h.inv.with_depths en.d z, h.outer.with_depths en.d z, h.ext, h.ghost, h.xN, h.xL, h.env,
    h.context, h.known, h.sameLocals, rfl, h.wx, h.generation, h.native, h.verdictKnown, h.grow, h.map⟩

theorem lt {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : ReadbackPostIn A rows G Δ en en' G')
    (ho : OuterOKIn A rows en) {e : U32} (he : e.val < termLen en.t.scope) :
    e.val < termLen en'.t.scope := by
  exact Nat.lt_of_lt_of_le he
    (arenaLen_le_of_extends ho.store.terms.store.packed h.outer.store.terms.store.packed h.xN.packed)

theorem later {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : ReadbackPostIn A rows G Δ en en' G')
    {W : World} {T : LocalTable} (hX : WorldExtends (worldIn A en') W) (hT : LocalTable.Grows G'.locals T) :
    WorldExtends (worldIn A en) W ∧ LocalTable.Grows G.locals T :=
  ⟨h.wx.trans hX, fun c i l hl => hT c i l (h.ghost.locals c i l hl)⟩

/-- With native authorization, a readback step is a quoting step. -/
theorem toQuotePost {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (h : ReadbackPostIn true rows G Δ en en' G') :
    QuotePost rows G Δ en en' G' := by
  exact ⟨h.inv, h.outer.toOuter, h.ext, h.ghost, h.xN, h.xL, h.env, h.context, h.known,
    ⟨[], by rw [h.sameLocals]; simp⟩, h.d, h.wx, h.generation, h.native, h.verdictKnown⟩

end ReadbackPostIn

theorem OuterOKIn.decodes {A : Bool} {en : nbe.Engine} (ho : OuterOKIn A rows en) {e : U32}
    (he : e.val < termLen en.t.scope) : ∃ raw, RawTermDenotes (termCell en.t.scope) e raw :=
  ho.store.terms.decodes e he

/-- A quoted term is clean in every clean world and local table extending the written engine's world under the mode
and ghost locals in which the quoted inputs `P` are clean. -/
def QuoteCleanIn (A : Bool) (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (U32 → Bool) → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T S_new F_ok, WorldExtends (worldIn A en') W → LocalTable.Grows G'.locals T →
    CleanWorld W T Δ.context S_new F_ok → P W S_new F_ok → ∀ e, r = .Ok e → CleanTerm W S_new F_ok e

theorem QuoteCleanIn.err {A : Bool} {en : nbe.Engine} {G : Ghost} {Δ : Ctx}
    {P : World → (U32 → Bool) → (Nat → Prop) → Prop} {f : nbe.Fail} : QuoteCleanIn A en G Δ P (.Err f) :=
  fun _ _ _ _ _ _ _ _ _ he => by cases he

/-- A node written to an engine's store is clean in a later world, under either mode, when its node is. -/
theorem clean_foundIn {A : Bool} {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} (hX : WorldExtends (worldIn A en) W)
    (h : TermNodeClean W S_new F_ok n) : CleanTerm W S_new F_ok i := by
  obtain ⟨old, hc, hs⟩ := hf
  exact CleanTerm.of_same (hX.node i old (by rw [worldIn_node]; exact hc)) hs h

/-- A quoted term holds no string literal in every world and local table extending the written engine's world under
the mode and ghost locals whose rows and locals in `F` hold none, when the quoted inputs `P` hold none. -/
def QuoteLitIn (A : Bool) (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (P : World → (Nat → Prop) → Prop)
    (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∀ W T F, WorldExtends (worldIn A en') W → LocalTable.Grows G'.locals T → LitWorld W strGate F →
    LitTable W strGate F T Δ.context → P W F → ∀ e, r = .Ok e → LitTerm W strGate F e

theorem QuoteLitIn.err {A : Bool} {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {P : World → (Nat → Prop) → Prop}
    {f : nbe.Fail} : QuoteLitIn A en G Δ P (.Err f) := fun _ _ _ _ _ _ _ _ _ he => by cases he

/-- A node written to an engine's store holds no string literal in a later world, under either mode, when its node
holds none. -/
theorem lit_foundIn {A : Bool} {en : nbe.Engine} {n : expr_ast.Node} {i : U32} (hf : Found en.t.scope n i)
    {W : World} {F : Nat → Prop} (hX : WorldExtends (worldIn A en) W) (h : TermNodeLit W F n) :
    LitTerm W strGate F i := by
  obtain ⟨old, hc, hs⟩ := hf
  refine LitTerm.of_termNode (hX.node i old (by rw [worldIn_node]; exact hc)) ?_
  cases old <;> cases n <;> simp_all [NodeSame, TermNodeLit]

/-- A refusal an engine call in the engine's world under the mode returns reads back against the terms it returns. -/
theorem FailureAt.of_engineIn {A : Bool} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Fail}
    (ho : OuterOKIn A rows en) (hp : EnginePost (worldIn A en) G Δ en en' G')
    (h : FailureIn (worldIn A en) G' Δ en' f) : FailureAt G' Δ en' f := by
  intro payload he
  exact FailureOK.mono (.refl _) (.refl _ _) (fun e he => by
    rw [worldIn_node] at he
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
    rw [hp.sameT]
    exact termCell_some_lt ho.store.terms.store.packed hx) (h payload he)

/-- A readback step that raises no new failure keeps the payload of every failure raised before it. -/
theorem FailureAt.quoteIn {A : Bool} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Fail}
    (hp : ReadbackPostIn A rows G Δ en en' G') (ho : OuterOKIn A rows en)
    (hkeep : ∀ f', en'.failure = some f' → en.failure = some f') (h : FailureAt G Δ en f) :
    FailureAt G' Δ en' f := by
  sorry

/-- The spine arguments of a quoted neutral read in the current frame after quoting its head. -/
theorem spine_args_preIn {A : Bool} {W : World} {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {v : nbe.V}
    {hd : nbe.Head} {sp : U32} {es : List CVal} (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hspr : Reads (EngineRd en) .spine sp es)
    (hbel : ∀ x ∈ es, x.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (hp : ReadbackPostIn A rows G Δ en e G1) {s1 : nbe.Spine} (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j, j < s1.len.val → ∃ w a, e.s.spine_args.val[s1.start.val + j]? = some w ∧
      ReadsVal (EngineRd e) w a ∧ a.Below e.d.val ∧ (G1.handles.val w).Allows Δ := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    obtain ⟨_, husable⟩ := hinv.neuOrigin v hd sp vs hsv ⟨s1, hnd, hvlen, hargs⟩
    intro j hj
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    refine ⟨vs[j], es[j]'(hlen ▸ hjv), hp.ext.spine_args _ _ (hargs j hjv), (hreads j hjv).mono hp.ext,
      ?_, ?_⟩
    · rw [hp.d]; exact hbel _ (List.getElem_mem _)
    · rw [hp.ghost.valOrigin (hreads j hjv)]
      exact husable _ (List.getElem_mem _) Δ ha

/-- The spine arguments of a quoted neutral read as its spine's values. -/
theorem spine_args_memIn {A : Bool} {G G1 : Ghost} {Δ : Ctx} {en e : nbe.Engine} {sp : U32} {es : List CVal}
    (hspr : Reads (EngineRd en) .spine sp es) (hp : ReadbackPostIn A rows G Δ en e G1) {s1 : nbe.Spine}
    (hs1 : e.s.spines.val[sp.val]? = some s1) :
    ∀ j w a, j < s1.len.val → e.s.spine_args.val[s1.start.val + j]? = some w → ReadsVal (EngineRd e) w a →
      a ∈ es := by
  cases hspr with
  | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
    have hns : s1 = node := Option.some.inj (hs1.symm.trans (hp.ext.spines _ _ hnd))
    subst hns
    intro j w a hj hw hra
    have hjv : j < vs.length := by rw [hvlen]; exact hj
    have hww := hp.ext.spine_args _ _ (hargs j hjv)
    rw [hw] at hww
    cases hww
    cases Reads.functional ((hreads j hjv).mono hp.ext) hra
    exact List.getElem_mem _

/-- `quote` on a value that reads in the current frame, under a mode. -/
def QuoteSpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a) r ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- The body of `quote`, under a mode. -/
def QuoteCallSpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : nbe.Engine.quote.closure → nbe.Engine → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) :
    Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn v en = Result.ok (r, en') →
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a) r ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- `quote_body` on a binder value and the fresh variable standing for its bound variable, under a mode. -/
def QuoteBodySpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v x : nbe.V} {a b : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en →
    ReadsVal (EngineRd en) v a → ((∃ d σ body, a = .lam d σ body) ∨ IsPi a) →
    ReadsVal (EngineRd en) x b → a.Below en.d.val → b.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val x).Allows Δ →
    fn en v x = Result.ok (r, en') →
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a ∧ CleanVal W S F b) r ∧
      QuoteLitIn A en' G' Δ (fun W F => LitVal W strGate F a ∧ LitVal W strGate F b) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- The spine arguments of `en` from `start + iter.start` to `start + iter.end` are clean. -/
def ArgsClean (en : nbe.Engine) (iter : core.ops.range.Range Usize) (start : U32) (W : World)
    (S_new : U32 → Bool) (F_ok : Nat → Prop) : Prop :=
  ∀ j w a, iter.start.val ≤ j → j < iter.«end».val → en.s.spine_args.val[start.val + j]? = some w →
    ReadsVal (EngineRd en) w a → CleanVal W S_new F_ok a

/-- The spine arguments of `en` from `start + iter.start` to `start + iter.end` hold no string literal. -/
def ArgsLit (en : nbe.Engine) (iter : core.ops.range.Range Usize) (start : U32) (W : World) (F : Nat → Prop) : Prop :=
  ∀ j w a, iter.start.val ≤ j → j < iter.«end».val → en.s.spine_args.val[start.val + j]? = some w →
    ReadsVal (EngineRd en) w a → LitVal W strGate F a

/-- The spine loop of `quote`, under a mode: the arguments still to quote read in the current frame. -/
def QuoteLoopSpecIn (A : Bool) (rows : U32 → Option env.Decl)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result (_root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine))) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {iter : core.ops.range.Range Usize} {en : nbe.Engine} {e start : U32}
    {out : _root_.Sum (nbe.Engine × U32) ((core.result.Result U32 nbe.Fail) × nbe.Engine)},
    Inv (worldIn A en) G Δ en → OuterOKIn A rows en → e.val < termLen en.t.scope →
    (∀ j, iter.start.val ≤ j → j < iter.«end».val → ∃ w a,
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧ a.Below en.d.val ∧
        (G.handles.val w).Allows Δ) →
    fn iter en e start = Result.ok out →
    match out with
    | .inl (en', e') => ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ e'.val < termLen en'.t.scope ∧
        QuoteCleanIn A en' G' Δ (fun W S F => CleanTerm W S F e ∧ ArgsClean en iter start W S F) (.Ok e') ∧
        QuoteLitIn A en' G' Δ (fun W F => LitTerm W strGate F e ∧ ArgsLit en iter start W F) (.Ok e')
    | .inr (r, en') => ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
        QuoteCleanIn A en' G' Δ (fun W S F => CleanTerm W S F e ∧ ArgsClean en iter start W S F) r ∧
        QuoteLitIn A en' G' Δ (fun W F => LitTerm W strGate F e ∧ ArgsLit en iter start W F) r ∧
        ∀ f, r = .Err f → FailureAt G' Δ en' f

/-- The contract of the `quote` block, under a mode. -/
structure QuoteContractIn (A : Bool) (rows : U32 → Option env.Decl) (fs : Proof.Quote.Functions) : Prop where
  quote : QuoteSpecIn A rows (Proof.Quote.quote fs)
  call : QuoteCallSpecIn A rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once fs)
  body : QuoteBodySpecIn A rows (Proof.Quote.quote_body fs)
  loop : QuoteLoopSpecIn A rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1 fs)

private theorem QuoteSpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteSpecIn A rows) := by
  unfold QuoteSpecIn; admissible_call_eq_ok
private theorem QuoteCallSpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteCallSpecIn A rows) := by
  unfold QuoteCallSpecIn; admissible_call_eq_ok
private theorem QuoteBodySpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteBodySpecIn A rows) := by
  unfold QuoteBodySpecIn; admissible_call_eq_ok
private theorem QuoteLoopSpecIn_adm (A : Bool) : Lean.Order.admissible (QuoteLoopSpecIn A rows) := by
  unfold QuoteLoopSpecIn; admissible_call_eq_ok

theorem QuoteContractIn_admissible (A : Bool) : Lean.Order.admissible (QuoteContractIn A rows) := by
  sorry

/-! ### Steps -/

variable (hF : NativeAuthorizedFrame) {A : Bool}

theorem quote_fn_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteSpecIn A rows (Proof.Quote.quote (Proof.Quote.body fs)) := by
  sorry

theorem quote_loop_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteLoopSpecIn A rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1
        (Proof.Quote.body fs)) := by
  sorry

theorem reads_shape_of_slot {R : Rd} {v : nbe.V} {a : CVal} {x : nbe.Val} (hr : ReadsVal R v a)
    (hsv : R.slotVal v = some x) (hn : ∀ h sp, x ≠ .Neutral h sp) (hs : ∀ l, x ≠ .«Sort» l)
    (hnat : ∀ i, x ≠ .Nat i) (hst : ∀ e, x ≠ .Str e) (hu : x ≠ .Unused) :
    (∃ d σ b, a = .lam d σ b) ∨ IsPi a := by
  cases hr with
  | neutral hv _ _ => rw [hsv] at hv; cases hv; exact absurd rfl (hn _ _)
  | lam _ _ => exact .inl ⟨_, _, _, rfl⟩
  | pi _ _ => exact .inr trivial
  | lamType _ _ _ => exact .inr trivial
  | sort hv _ => rw [hsv] at hv; cases hv; exact absurd rfl (hs _)
  | nat hv _ => rw [hsv] at hv; cases hv; exact absurd rfl (hnat _)
  | str hv => rw [hsv] at hv; cases hv; exact absurd rfl (hst _)
  | unused hv => rw [hsv] at hv; cases hv; exact absurd rfl hu

theorem reads_neutral_inv {R : Rd} {v : nbe.V} {a : CVal} {hd : nbe.Head} {sp : U32} (hr : ReadsVal R v a)
    (hsv : R.slotVal v = some (.Neutral hd sp)) :
    ∃ ch es, a = .neutral ch es ∧ Reads R .head hd ch ∧ Reads R .spine sp es := by
  cases hr with
  | neutral hv hh hs => rw [hsv] at hv; cases hv; exact ⟨_, _, rfl, hh, hs⟩
  | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
    rw [hsv] at hv; cases hv

theorem u32_sub_one_val {x y : U32}
    (h : lift (x.wrapping_sub 1#u32) = Result.ok y) (hx : 1 ≤ x.val) : y.val = x.val - 1 := by
  rw [← Result.ok_injective h]
  exact Leap.Refinement.Models.uscalar_wrapping_sub_val x 1#u32 hx

include hF in
theorem quote_call_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteCallSpecIn A rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once
        (Proof.Quote.body fs)) := by
  sorry

theorem quote_body_step (fs : Proof.Quote.Functions) (hc : QuoteContractIn A rows fs) :
    QuoteBodySpecIn A rows (Proof.Quote.quote_body (Proof.Quote.body fs)) := by
  intro G Δ en en' v x a b r hinv ho hrv hshape hrx hbv hbx hav hax h
  dsimp only [Proof.Quote.body, Proof.Quote.quote_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hxv
  have hj := LocalOrigin.join_allows hav hax
  split at h
  · obtain ⟨⟨r0, en1⟩, hap, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ := engine_apply_sound (worldIn A en) hinv hrv hrx hbv hbx hav hax hap
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ hf => by
        cases hf; exact FailureAt.of_engineIn ho hp1e hout)⟩
    | Ok val =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := hc.quote hp1.inv hp1.outer hvr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_, fun W T F hX hT hW hL hP => ?_, hfa2⟩
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hP)
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hli2 W T F hX hT hW hL (lit_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hL hP)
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
      engine_instantiate_sound (worldIn A en) hinv hrv hpi hrx hbv hbx hav hax hin
    have hp1 := ReadbackPostIn.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), QuoteCleanIn.err, QuoteLitIn.err, (fun _ hf => by
        cases hf; exact FailureAt.of_engineIn ho hp1e hout)⟩
    | Ok val =>
      obtain ⟨τ, hτr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hcl2, hli2, hfa2⟩ := hc.quote hp1.inv hp1.outer hτr (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩)
        (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2, fun W T S F hX hT hW hP => ?_, fun W T F hX hT hW hL hP => ?_, hfa2⟩
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hcl2 W T S F hX hT hW (clean_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hP)
      · obtain ⟨hX1, hT1⟩ := hp2.later hX hT
        exact hli2 W T F hX hT hW hL (lit_out_ev hev hj (hp1.later hX1 hT1).1 hT1 hW hL hP)

include hF in

/-- The `quote` block satisfies its contract, under either mode. -/
theorem quote_contractIn (A : Bool) : QuoteContractIn A rows Proof.Quote.functions := by
  sorry

/-- `Engine::quote` on a value that reads in the current frame keeps `Inv` in the engine's world under the mode and
what that world needs to match the engine, grows the term arenas privately, and returns a term of the written store
or a refusal that reads back against it. -/
theorem quote_invIn (A : Bool) : QuoteSpecIn A rows nbe.Engine.quote := by
  sorry

/-- `Engine::quote` on a value that reads in the current frame keeps `Inv` in the engine's own world and
`OuterOK`, and returns a term of the written store. -/
theorem quote_inv : QuoteSpec rows nbe.Engine.quote := by
  sorry

#print axioms quote_inv

theorem eval_term_ok (W : World) {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {e : U32} {v : nbe.V} (hinv : Inv W G Δ en)
    (h : nbe.Engine.eval_term en e = Result.ok (.Ok v, en')) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧ ReadsVal (EngineRd en') v a ∧ (∀ k, a.Below k) ∧
      (G'.handles.val v).Allows Δ ∧ Replays W G'.locals Δ (.eval CEnv.empty e a) := by
  sorry

theorem types_agree_true (W : World) {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal} (hinv : Inv W G Δ en)
    (hx : ReadsVal (EngineRd en) x ax) (hy : ReadsVal (EngineRd en) y ay) (hbx : ax.Below en.d.val)
    (hby : ay.Below en.d.val) (hax : (G.handles.val x).Allows Δ) (hay : (G.handles.val y).Allows Δ)
    (h : nbe.Engine.types_agree en x y = Result.ok (.Ok true, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ConvReplays W G'.locals Δ ax ay := by
  sorry

/-- `Checker::defeq` accepting: both terms evaluate, and their values convert. -/
theorem checker_defeq_true (W : World) {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {a b : U32} (hinv : Inv W G Δ ck.en)
    (h : check.Checker.defeq ck a b = Result.ok (.Ok true, ck')) :
    ∃ G' va vb, EnginePost W G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      Replays W G'.locals Δ (.eval CEnv.empty a va) ∧ Replays W G'.locals Δ (.eval CEnv.empty b vb) ∧
      ConvReplays W G'.locals Δ va vb := by
  unfold check.Checker.defeq at h
  obtain ⟨⟨r0, en1⟩, h0, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok va =>
    obtain ⟨G1, a1, hp1, hr1, hb1, ha1, hev1⟩ := eval_term_ok W hinv h0
    obtain ⟨⟨r1, en2⟩, h1, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      have := (Prod.mk.inj (Result.ok_injective h)).1
      cases this
    | Ok vb =>
      obtain ⟨G2, b2, hp2, hr2, hb2, ha2, hev2⟩ := eval_term_ok W hp1.inv h1
      obtain ⟨⟨r2, en3⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G3, hp3, hconv⟩ := types_agree_true W hp2.inv (hr1.mono hp2.ext) hr2 (hb1 _) (hb2 _)
        (by rw [hp2.ghost.valOrigin hr1]; exact ha1) ha2 h2
      have hp23 := hp2.trans hp3
      exact ⟨G3, a1, b2, (hp1.trans hp2).trans hp3, rfl,
        hev1.mono (WorldExtends.refl _) hp23.ghost.locals, hev2.mono (WorldExtends.refl _) hp3.ghost.locals,
        hconv⟩

include hF in
/-- `Checker::infer_sort` as a quoting step: an engine call, then interning the sort's level. -/
theorem infer_sort_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.infer_sort ck e true = Result.ok (.Ok l, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧ ∃ τ u,
      LvlEval (arenaCell ck'.en.t.u.levels) l u ∧
      Replays (engineWorld ck'.en) G'.locals Δ (.infer .full CEnv.empty e τ) ∧
      Replays (engineWorld ck'.en) G'.locals Δ (.whnf τ (.sort u)) := by
  sorry

/-- `Checker::certify` (`check.rs:398-412`): accepting a reduct `w` of `e` other than `e` certifies
that both are types whose values convert. -/
theorem certify_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (h : check.Checker.certify ck e w = Result.ok (.Ok (), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) := by
  sorry

/-- `Checker::reduce` (`check.rs:383-395`): the reduct is a term of the written store, clean in every
clean later world in which the term is. -/
theorem reduce_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.reduce ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧
      (∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w) ∧
      ∀ W T F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        LitWorld W strGate F → LitTable W strGate F T Δ.context → LitTerm W strGate F e → LitTerm W strGate F w := by
  sorry

/-- `Checker::whnf` (`check.rs:377-381`): the weak head normal form is a term of the written store,
and either the term itself or a certified reduct. -/
theorem checker_whnf_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.whnf ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧ (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) ∧
      (∀ W T S F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w) ∧
      ∀ W T F, WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        LitWorld W strGate F → LitTable W strGate F T Δ.context → LitTerm W strGate F e → LitTerm W strGate F w := by
  sorry

#print axioms checker_whnf_ok

/-- A checker step whose result is clean wherever its input is keeps the scoping of raw terms. -/
theorem QuotePost.scoped {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (hq : QuotePost rows G Δ en en' G')
    {e w : U32} (hcl : ∀ W T S F, WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
      CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w)
    (hw : w.val < termLen en'.t.scope) {F : Nat → Prop} (hFlt : ∀ i, F i → i < en.locals.val.length)
    (hLS : LocalsScoped en.t.scope en.locals.val F) (hRS : RawScoped en.t.scope e F) :
    RawScoped en'.t.scope w F := by
  obtain ⟨raw, hr⟩ := hq.outer.decodes hw
  exact RawScoped.of_clean hr (hcl _ _ _ F (WorldExtends.refl _) (fun _ _ _ h => h)
    (cleanWorld_of_scoped hq.inv hq.outer (hLS.grow hq.xN hq.locals hFlt))
    (RawScoped.clean (en := en') (hRS.mono hq.xN fun _ h => h)))

end Layered.Check
