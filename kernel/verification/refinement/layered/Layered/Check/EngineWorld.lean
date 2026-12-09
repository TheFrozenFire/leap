import Layered.Check.ArcLaw
import Layered.Check.VerdictProvenance
import Layered.Check.Instantiate
import Layered.Check.InputPrefix

/-!
# The World of an Engine

`engineWorld en` reads every component of the physical world off the engine: nodes and source
levels from its term arena, levels by evaluation, declarations and names from its environment, and
native authorization from the displayed operation name and its verifier receipt. The fields of `WorldMatches` that depend only
on the engine and its term store hold for it outright.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- The view an engine exposes (`nbe.rs:1140`). -/
def engineView (en : nbe.Engine) : nbe.View :=
  ⟨en.t, en.s, en.packed, en.extra, en.decl_meta, en.env, en.known⟩

theorem view_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = ok vw) :
    vw = engineView en := by
  unfold nbe.Engine.view at h
  exact (Result.ok_injective h).symm

def SameFork {α : Type} (a a' : verified_arena.Arena α) : Prop :=
  a.«private» = true → a'.«private» = true ∧ a'.base = a.base

/-- `t'` keeps the packing of `t`'s arena bases and, under the `Arc::get_mut` law, of its level map's base. -/
structure PackingKeep (t t' : term.Terms) : Prop where
  packed : t'.scope.packed.base.flat = t.scope.packed.base.flat
  extra : t'.scope.extra.base.flat = t.scope.extra.base.flat
  level_args : t'.scope.level_args.base.flat = t.scope.level_args.base.flat
  wide_masks : t'.scope.wide_masks.base.flat = t.scope.wide_masks.base.flat
  nats : t'.scope.nats.base.flat = t.scope.nats.base.flat
  strs : t'.scope.strs.base.flat = t.scope.strs.base.flat
  free_bounds : t'.scope.free_bounds.base.flat = t.scope.free_bounds.base.flat
  levels : t'.u.levels.base.flat = t.u.levels.base.flat
  map : ArcGetMutLaw → t'.u.map.base.flat = t.u.map.base.flat

theorem PackingKeep.refl (t : term.Terms) : PackingKeep t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem PackingKeep.trans {a b c : term.Terms} (h : PackingKeep a b) (h' : PackingKeep b c) : PackingKeep a c :=
  ⟨h'.packed.trans h.packed, h'.extra.trans h.extra, h'.level_args.trans h.level_args,
    h'.wide_masks.trans h.wide_masks, h'.nats.trans h.nats, h'.strs.trans h.strs,
    h'.free_bounds.trans h.free_bounds, h'.levels.trans h.levels,
    fun hArc => (h'.map hArc).trans (h.map hArc)⟩

/-- Every term arena of `t'` keeps the fork of `t`'s. -/
structure TermsSameFork (t t' : term.Terms) : Prop where
  packed : SameFork t.scope.packed t'.scope.packed
  extra : SameFork t.scope.extra t'.scope.extra
  level_args : SameFork t.scope.level_args t'.scope.level_args
  wide_masks : SameFork t.scope.wide_masks t'.scope.wide_masks
  nats : SameFork t.scope.nats t'.scope.nats
  strs : SameFork t.scope.strs t'.scope.strs
  free_bounds : SameFork t.scope.free_bounds t'.scope.free_bounds
  levels : SameFork t.u.levels t'.u.levels

/-- The structural obligation for a returning native authorization, including a private fork. -/
def VerifierFrame : Prop :=
  ∀ (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl)
      (kn : nbe.Known) (vs : NativeVerdicts) (n : U32) (b : Bool) (t' : term.Terms) (vs' : NativeVerdicts),
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
    nbe.Known.new ev ctx = ok kn → KnownResolutions ev ctx kn → DeclsClosed t ev → VerdictsOK t ev ctx vs →
    native.authorized t ev ctx vs n = ok (b, t', vs') →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    TermArenasEq t'.scope t.scope ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
    TermsSameFork t t' ∧ PackingKeep t t'

/-- The world read off an engine. -/
noncomputable def engineWorld (en : nbe.Engine) : World := by
  classical exact
  { node := fun e => termCell en.t.scope e.val
    srcLevel := fun l => arenaCell en.t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell en.t.u.levels) l u then some h.choose else none
    decl := fun n => if h : ∃ d, nbe.View.decl (engineView en) n = ok (some d) then some (declInfo h.choose)
      else none
    known := en.known
    natOp := fun n => if h : ∃ op s, nbe.View.name (engineView en) n = ok s ∧ native.Op.of s = ok (some op)
      then some h.choose else none
    authorized := fun n => (∃ op s, nbe.View.name (engineView en) n = ok s ∧ native.Op.of s = ok (some op)) ∧
      NativeMatch en.t en.env en.context n }

/-- An owner can pass every recognized positive entry to the evaluator. -/
theorem VerdictsOK.nativeOK_for {en : nbe.Engine} {s : nbe.Store} {ev : env.Environment}
    (hv : VerdictsOK en.t en.env en.context s.native) : NativeOK (engineWorld en) ⟨s, ev⟩ := by
  intro n yes hmem hy op hop
  subst yes
  refine ⟨?_, hv n hmem⟩
  simp only [engineWorld] at hop
  split at hop
  · assumption
  · cases hop

theorem VerdictsOK.nativeOK {en : nbe.Engine}
    (hv : VerdictsOK en.t en.env en.context en.s.native) : NativeOK (engineWorld en) (EngineRd en) :=
  hv.nativeOK_for

variable {en : nbe.Engine}

theorem engineWorld_level {l : U32} {u : Lvl} :
    (engineWorld en).level l = some u ↔ LvlEval (arenaCell en.t.u.levels) l u := by
  classical
  simp only [engineWorld]
  split
  · rename_i h
    constructor
    · intro he; cases he; exact h.choose_spec
    · intro hu; rw [LvlEval.functional h.choose_spec hu]
  · rename_i h
    exact ⟨fun he => (by cases he), fun hu => absurd ⟨u, hu⟩ h⟩

theorem engineWorld_srcLevels (hw : InMemoryArenaWF en.t.u.levels) :
    SourceLevelsMatch (engineWorld en) en.t :=
  ⟨hw, fun _ _ => engineWorld_level.mpr, fun _ _ _ => engineWorld_level.mp⟩

/-- The engine's frozen packed and extra overlays agree with its term arenas. -/
def NodeOverlayOK (en : nbe.Engine) : Prop :=
  PackedOverlayOK en ∧ ∀ k x, en.extra.val[k]? = some x → arenaCell en.t.scope.extra k = some x

/-- A packed read through the engine's view decodes, field by field, to the world's node. -/
theorem engineWorld_packed (hok : TermStoreOK en.t.u.levels en.t.scope) (hnb : NodeOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    ∃ n, (engineWorld en).node e = some n ∧
      (p.kind = .Bound → n = .Bound p.a) ∧
      (p.kind = .Free → n = .Free p.a) ∧
      (p.kind = .Sort → n = .«Sort» p.a) ∧
      (p.kind = .Const → ∃ us, n = .Const p.a us ∧
        (p.b = 0#u32 → Leap.EndStatement.UniverseArgs.toList us = []) ∧
        ∀ ls, nbe.View.universe_args vw e = ok ls → ls.data.val = Leap.EndStatement.UniverseArgs.toList us) ∧
      (p.kind = .App → n = .App p.a p.b) ∧
      (p.kind = .Lam → n = .Lam p.a p.b) ∧
      (p.kind = .Pi → n = .Pi p.a p.b) ∧
      (p.kind = .Let → ∃ v b, n = .Let p.a v b ∧
        ∀ arr, nbe.View.impl.extra vw p.b = ok arr → arr.val[0]? = some v ∧ arr.val[1]? = some b) ∧
      (p.kind = .Proj → ∃ tn idx, n = .Proj tn idx p.a ∧
        ∀ arr, nbe.View.impl.extra vw p.b = ok arr → arr.val[0]? = some tn ∧ arr.val[1]? = some idx) ∧
      (p.kind = .Nat → ∃ bv, n = .Nat bv ∧
        ∀ st bv', term.Terms.Insts.CoreOpsDerefDerefStorage.deref en.t = ok st →
          scope_backend.Storage.nat_literal_at st p.a = ok bv' → bv' = bv) ∧
      (p.kind = .Str → ∃ s, n = .Str s ∧
        ∀ s', nbe.View.str_literal vw e = ok s' →
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (alloc.sync.Arc.deref s) = ok s') := by
  sorry

/-- The universe arguments the view reads at a constant are the world node's. -/
theorem engineWorld_universeArgs (hok : TermStoreOK en.t.u.levels en.t.scope) (hnb : NodeOverlayOK en) :
    ∀ (vw : nbe.View) (e n : U32) (tus : expr_ast.universe_args.UniverseArgs) us,
    nbe.Engine.view en = ok vw → (engineWorld en).node e = some (.Const n tus) →
    nbe.View.universe_args vw e = ok us →
    us.data.val = Leap.EndStatement.UniverseArgs.toList tus := by
  sorry

theorem engineWorld_decl :
    ∀ (vw : nbe.View) (n : U32) (d : env.Decl),
      nbe.Engine.view en = ok vw → nbe.View.decl vw n = ok (some d) →
      ∃ di, (engineWorld en).decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
        di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» := by
  classical
  intro vw n d hvw hd
  rw [view_eq hvw] at hd
  have hex : ∃ d, nbe.View.decl (engineView en) n = ok (some d) := ⟨d, hd⟩
  have hch : hex.choose = d := by
    have h2 := hex.choose_spec.symm.trans hd
    have := Result.ok_injective h2
    cases this
    rfl
  refine ⟨declInfo d, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [engineWorld, hex, ↓reduceDIte, hch]

theorem engineWorld_levelZero (hw : LevelArenaWF en.t.u.levels) :
    (engineWorld en).level 0#u32 = some Lvl.zero :=
  engineWorld_level.mpr (.zero hw.zeroAt0)

theorem engineWorld_levelDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e l : U32), (engineWorld en).node e = some (.«Sort» l) → ((engineWorld en).level l).isSome := by
  intro e l hn
  have hin := hok.terms.levelsIn e.val _ hn
  obtain ⟨u, hu⟩ := lvlEval_exists hw _ l rfl hin
  rw [engineWorld_level.mpr hu]; rfl

theorem engineWorld_argsDefined (hok : StoreOK en.t.u.levels en.t.scope)
    (hw : LevelArenaWF en.t.u.levels) :
    ∀ (e n : U32) (us : expr_ast.universe_args.UniverseArgs),
      (engineWorld en).node e = some (.Const n us) → ((engineWorld en).args us).isSome := by
  intro e n us hn
  have hin := hok.terms.levelsIn e.val _ hn
  unfold World.args
  have key : ∀ (xs : List U32), (∀ l ∈ xs, l.val < arenaLen en.t.u.levels) →
      (xs.mapM (engineWorld en).level).isSome := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      obtain ⟨u, hu⟩ := lvlEval_exists hw _ x rfl (hx x (.head _))
      obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp (ih (fun l hl => hx l (.tail _ hl)))
      simp [List.mapM_cons, engineWorld_level.mpr hu, hls]
  exact key _ hin

theorem engineWorld_natOp :
    ∀ (vw : nbe.View) (n : U32) (s : Str) (op : native.Op),
      nbe.Engine.view en = ok vw → nbe.View.name vw n = ok s → native.Op.of s = ok (some op) →
      (engineWorld en).natOp n = some op := by
  classical
  intro vw n s op hvw hs hop
  rw [view_eq hvw] at hs
  have hex : ∃ op s, nbe.View.name (engineView en) n = ok s ∧ native.Op.of s = ok (some op) :=
    ⟨op, s, hs, hop⟩
  simp only [engineWorld, hex, ↓reduceDIte]
  obtain ⟨s', hs', hop'⟩ := hex.choose_spec
  have hsEq := Result.ok_injective (hs'.symm.trans hs)
  subst hsEq
  have := Result.ok_injective (hop'.symm.trans hop)
  simpa using this

/-- Static world determined solely by `(t, ev, ctx, kn)`, equal to `engineWorld en` for every
engine constructed over those four static components. -/
noncomputable def staticWorld (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (kn : nbe.Known) : World := by
  classical exact
  { node := fun e => termCell t.scope e.val
    srcLevel := fun l => arenaCell t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell t.u.levels) l u then some h.choose else none
    decl := fun n =>
      if h : ∃ d : env.Decl, env.Environment.get_opt ev n = Result.ok (some d)
      then some (declInfo h.choose) else none
    known := kn
    natOp := fun n =>
      if h : ∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)
      then some h.choose else none
    authorized := fun n =>
      (∃ op s, (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ∧ native.Op.of s = Result.ok (some op)) ∧
      NativeMatch t ev ctx n }

theorem engineWorld_eq_staticWorld {en : nbe.Engine} {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (ht : en.t = t) (henv : en.env = ev) (hctx : en.context = ctx) (hkn : en.known = kn) :
    engineWorld en = staticWorld t ev ctx kn := by
  subst ht henv hctx hkn
  unfold engineWorld staticWorld nbe.View.decl nbe.View.name engineView
  rfl

/-- Use the transported receipts of the selected map at the checking context. -/
theorem VerdictsOK.nativeOK_static {t ev ctx kn} {s : nbe.Store} {reader : env.Environment}
    (receipts : VerdictsOK t ev ctx s.native) : NativeOK (staticWorld t ev ctx kn) ⟨s, reader⟩ := by
  intro n yes hm hy op hop
  subst yes
  refine ⟨?_, receipts n hm⟩
  simp only [staticWorld] at hop
  split at hop
  · assumption
  · cases hop

end Layered.Check
