import Layered.Check.EnvInvariant
import Layered.Check.Instantiate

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
  ⟨en.t, en.s, en.nodes, en.«meta», en.env, en.context, en.known⟩

theorem view_eq {en : nbe.Engine} {vw : nbe.View} (h : nbe.Engine.view en = ok vw) :
    vw = engineView en := by
  unfold nbe.Engine.view at h
  exact (Result.ok_injective h).symm

abbrev NativeVerdicts :=
  std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global

/-- A successful verifier run and the transports from its origin to the current state. -/
inductive NativeMatch : term.Terms → env.Environment → synthetic.Context → U32 → Prop
  | run {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
      {rows : U32 → Option env.Decl} {k : nbe.Known} {vs vs' : NativeVerdicts} {n : U32} :
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
      nbe.Known.new ev ctx = ok k → KnownResolutions ev ctx k → DeclsClosed t ev →
      (∀ m, (m, true) ∈ vs.contents.entries → NativeMatch t ev ctx m) →
      native.verify t ev ctx vs n = ok (true, t', vs') → NativeMatch t ev ctx n
  | grow {ts tt : term.Terms} {evs evt : env.Environment} {ctxs ctxt : synthetic.Context} {n : U32} :
      ArenaExtends ts.scope.nodes tt.scope.nodes → ArenaExtends ts.u.levels tt.u.levels →
      IndexExtends evs.name_keys evt.name_keys → IndexExtends evs.names evt.names →
      HeadsKept evs ctxs evt ctxt → RowsKept evs evt →
      NativeMatch ts evs ctxs n → NativeMatch tt evt ctxt n
  | shrink {ts tt : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
      {rows : U32 → Option env.Decl} {n : U32} :
      StoreOK tt.u.levels tt.scope → LevelArenaWF tt.u.levels → EnvOK tt ev ctx rows →
      ArenaExtends tt.scope.nodes ts.scope.nodes → ArenaExtends tt.u.levels ts.u.levels →
      NativeMatch ts ev ctx n → NativeMatch tt ev ctx n

def VerdictsOK (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (vs : NativeVerdicts) : Prop :=
  ∀ m, (m, true) ∈ vs.contents.entries → NativeMatch t ev ctx m

/-- The positive resolutions recorded by a verifier cache key. -/
def HeadsAt (ev : env.Environment) (ctx : synthetic.Context) (hs : nbe.Known) : Prop :=
  ∀ (i : Nat) text m, (knownTexts.map toStr)[i]? = some text →
    (knownOptions hs)[i]? = some (some m) → synthetic.resolve ev ctx text = ok (some m)

/-- Each positive map entry has a receipt in every context matching the holder's key. -/
def HolderOK (t : term.Terms) (ev : env.Environment) (hs : nbe.Known) (vs : NativeVerdicts) : Prop :=
  ∀ ctx, HeadsAt ev ctx hs → VerdictsOK t ev ctx vs

theorem VerdictsOK.grow {ts tt : term.Terms} {evs evt : env.Environment}
    {ctxs ctxt : synthetic.Context} {vs : NativeVerdicts}
    (h : VerdictsOK ts evs ctxs vs)
    (hn : ArenaExtends ts.scope.nodes tt.scope.nodes) (hl : ArenaExtends ts.u.levels tt.u.levels)
    (hk : IndexExtends evs.name_keys evt.name_keys) (hm : IndexExtends evs.names evt.names)
    (hHeads : HeadsKept evs ctxs evt ctxt) (hRows : RowsKept evs evt) : VerdictsOK tt evt ctxt vs :=
  fun n hmem => .grow hn hl hk hm hHeads hRows (h n hmem)

def SameFork {α : Type} (a a' : verified_arena.Arena α) : Prop :=
  a.«private» = true → a'.«private» = true ∧ a'.base = a.base

/-- The structural obligation for a returning native authorization, including a private fork. -/
def VerifierFrame : Prop :=
  ∀ (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl)
      (kn : nbe.Known) (vs : NativeVerdicts) (n : U32) (b : Bool) (t' : term.Terms) (vs' : NativeVerdicts),
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
    nbe.Known.new ev ctx = ok kn → KnownResolutions ev ctx kn → DeclsClosed t ev → VerdictsOK t ev ctx vs →
    native.authorized t ev ctx vs n = ok (b, t', vs') →
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    arenaVals t'.scope.nodes = arenaVals t.scope.nodes ∧
    arenaVals t'.scope.«meta» = arenaVals t.scope.«meta» ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
    SameFork t.scope.nodes t'.scope.nodes ∧ SameFork t.scope.«meta» t'.scope.«meta» ∧
    SameFork t.u.levels t'.u.levels

/-- The world read off an engine. -/
noncomputable def engineWorld (en : nbe.Engine) : World := by
  classical exact
  { node := fun e => arenaCell en.t.scope.nodes e.val
    srcLevel := fun l => arenaCell en.t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell en.t.u.levels) l u then some h.choose else none
    decl := fun n => if h : ∃ d, nbe.View.decl (engineView en) n = ok (.Ok d) then some (declInfo h.choose)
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

/-- The engine's node overlay agrees with its term arena. -/
def NodeOverlayOK (en : nbe.Engine) : Prop :=
  ∀ k x, en.nodes.val[k]? = some x → arenaCell en.t.scope.nodes k = some x

private theorem slice_get_eq' {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

theorem engineWorld_node (hwf : InMemoryArenaWF en.t.scope.nodes) (hnb : NodeOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (n : expr_ast.Node),
      nbe.Engine.view en = ok vw → nbe.View.node vw e = ok n → (engineWorld en).node e = some n := by
  intro vw e n hvw h
  rw [view_eq hvw] at h
  unfold nbe.View.node at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have ho' := slice_get_eq' ho
  rw [cast_usize_val] at ho'
  cases o with
  | none =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    have := arena_index_cell hwf h
    rwa [cast_usize_val] at this
  | some x =>
    cases Result.ok_injective h
    exact hnb _ _ ho'.symm

theorem engineWorld_decl :
    ∀ (vw : nbe.View) (n : U32) (d : env.Decl),
      nbe.Engine.view en = ok vw → nbe.View.decl vw n = ok (.Ok d) →
      ∃ di, (engineWorld en).decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
        di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial» := by
  classical
  intro vw n d hvw hd
  rw [view_eq hvw] at hd
  have hex : ∃ d, nbe.View.decl (engineView en) n = ok (.Ok d) := ⟨d, hd⟩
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

end Layered.Check
