import Layered.Check.TermStep

/-!
# An engine's world under an authorization mode

The checker's engine reads native arithmetic as its world authorizes it (`engineWorld`); the native verifier's engine
authorizes none (`natFree`). `worldIn A en` is the one or the other. `OuterOKIn A rows en` is what that world needs to
match the engine: the facts of `OuterOK`, with the reserved-safety condition on authorized operations only where
operations are authorized. Term store writes and engine calls keep both in either mode.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A world without native authorization. -/
def natFree (W : World) : World := { W with authorized := fun _ => False }

/-- The world of an engine with native authorization (`true`) or without (`false`). -/
noncomputable def worldIn (A : Bool) (en : nbe.Engine) : World := cond A (engineWorld en) (natFree (engineWorld en))

theorem worldIn_node (A : Bool) (en : nbe.Engine) : (worldIn A en).node = (engineWorld en).node := by
  cases A <;> rfl

theorem worldIn_congr (A : Bool) {en en' : nbe.Engine} (h : engineWorld en' = engineWorld en) :
    worldIn A en' = worldIn A en := by
  cases A <;> simp only [worldIn, cond, h]

/-- The reserved-safety condition on authorized operations, under a mode. -/
def NatIn : Bool → nbe.Engine → Prop
  | true, en => ∀ n, (engineWorld en).authorized n → NatReservedOK (engineWorld en)
  | false, _ => True

/-- What the world of an engine needs to match it under a mode. -/
structure OuterOKIn (A : Bool) (rows : U32 → Option env.Decl) (en : nbe.Engine) : Prop where
  store : StoreOK en.t.u.levels en.t.scope
  levels : LevelArenaWF en.t.u.levels
  inst : InstOK en.t
  nodes : NodeOverlayOK en
  metas : MetaOverlayOK en
  env : EnvOK en.t en.env en.context rows
  known : KnownOK en.env en.context en.known
  nat : NatIn A en

theorem OuterOK.toIn {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOK rows en) :
    ∀ A, OuterOKIn A rows en
  | true => ⟨h.store, h.levels, h.inst, h.nodes, h.metas, h.env, h.known, h.nat⟩
  | false => ⟨h.store, h.levels, h.inst, h.nodes, h.metas, h.env, h.known, trivial⟩

theorem OuterOKIn.toOuter {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOKIn true rows en) :
    OuterOK rows en :=
  ⟨h.store, h.levels, h.inst, h.nodes, h.metas, h.env, h.known, h.nat⟩

theorem OuterOKIn.world {A : Bool} {rows : U32 → Option env.Decl} {en : nbe.Engine} (h : OuterOKIn A rows en) :
    WorldMatches (worldIn A en) en := by
  cases A with
  | true => exact h.toOuter.world
  | false =>
    exact engineWorld_matches_with_authorization h.store h.levels h.nodes h.metas h.env h.known _
      (fun _ hn => hn.elim)

/-- An engine call keeps the engine's world under a mode, and what it needs to match the engine. -/
theorem OuterOKIn.of_post {A : Bool} {rows : U32 → Option env.Decl} {W : World} {G G' : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} (ho : OuterOKIn A rows en) (hp : EnginePost W G Δ en en' G') :
    OuterOKIn A rows en' ∧ worldIn A en' = worldIn A en := by
  have hW : engineWorld en' = engineWorld en :=
    engineWorld_congr hp.sameT hp.sameEnv hp.sameSynContext hp.sameKnown
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, worldIn_congr A hW⟩
  · rw [hp.sameT]; exact ho.store
  · rw [hp.sameT]; exact ho.levels
  · rw [hp.sameT]; exact ho.inst
  · intro k x hx; rw [hp.sameNodes] at hx; rw [hp.sameT]; exact ho.nodes k x hx
  · intro k x hx; rw [hp.sameMeta] at hx; rw [hp.sameT]; exact ho.metas k x hx
  · rw [hp.sameT, hp.sameEnv, hp.sameSynContext]; exact ho.env
  · rw [hp.sameEnv, hp.sameSynContext, hp.sameKnown]; exact ho.known
  · cases A with
    | true => change ∀ n, (engineWorld en').authorized n → _; rw [hW]; exact ho.nat
    | false => trivial

theorem OuterOKIn.with_depths {A : Bool} {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (h : OuterOKIn A rows en) (d depth : U32) : OuterOKIn A rows { en with d := d, depth := depth } :=
  { h with nat := by cases A <;> exact h.nat }

/-- A term store write that extends the arenas, together with appending checker locals, keeps `OuterOKIn` and
carries `Inv` to the world of the written engine under the same mode, which extends the world of the original one. -/
theorem _root_.Layered.Nbe.Physical.Inv.term_stepIn (hF : NativeAuthorizedFrame) {A : Bool}
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    {lv : alloc.vec.Vec (U32 × Option U32)} {lb : alloc.vec.Vec (U32 × U32)} {xs : List (U32 × Option U32)}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hlv : lv.val = en.locals.val ++ xs)
    (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels) (hinst : InstOK t')
    (hxN : ArenaExtends en.t.scope.nodes t'.scope.nodes) (hxL : ArenaExtends en.t.u.levels t'.u.levels)
    (hmb : MetaOverlayOK { en with t := t', locals := lv, local_binders := lb }) :
    Inv (worldIn A { en with t := t', locals := lv, local_binders := lb }) G Δ
        { en with t := t', locals := lv, local_binders := lb } ∧
      OuterOKIn A rows { en with t := t', locals := lv, local_binders := lb } ∧
      WorldExtends (worldIn A en) (worldIn A { en with t := t', locals := lv, local_binders := lb }) := by
  cases A with
  | true =>
    obtain ⟨hinv', ho', hX⟩ := hinv.term_step hF ho.toOuter hlv hok hlw hinst hxN hxL hmb
    exact ⟨hinv', ho'.toIn true, hX⟩
  | false =>
    let en' : nbe.Engine := { en with t := t', locals := lv, local_binders := lb }
    have grow : WorldExtends (engineWorld en) (engineWorld en') :=
      engineWorld_extends hxN hxL rfl rfl (fun n run =>
        NativeMatch.mono hxN hxL (IndexExtends.refl _) (IndexExtends.refl _) (fun _ _ h => h) (fun _ _ h => h) run)
    have ext : WorldExtends (natFree (engineWorld en)) (natFree (engineWorld en')) :=
      { grow with authorized := fun _ h => False.elim h }
    have ho' : OuterOKIn false rows en' :=
      ⟨hok, hlw, hinst, fun k x h => hxN _ _ (ho.nodes k x h), hmb, ho.env.grow hxN ho.levels.mem hlw.mem hxL,
        ho.known, trivial⟩
    have world : WorldMatches (natFree (engineWorld en')) en' := ho'.world
    have prefixMatch := engineWorld_matches_prefix_with_authorization (M := en) (F := en')
      _ _ world ho.store ho.levels ho.nodes ho.metas ho.env hxN hxL rfl rfl rfl ext
    exact ⟨Inv.withLocals (hinv.mono_world ext (fun _ _ h => h) prefixMatch) t' lv lb xs hlv world, ho', ext⟩

/-- `Terms::node` on an engine's terms, under a mode. -/
theorem _root_.Layered.Nbe.Physical.Inv.node_stepIn (hF : NativeAuthorizedFrame) {A : Bool}
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : expr_ast.Node} {i : U32}
    {t' : term.Terms} {r : RawTerm} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hr : RawOfNode (arenaCell en.t.scope.nodes) n r) (h : term.Terms.node en.t n = ok (i, t')) :
    Inv (worldIn A { en with t := t' }) G Δ { en with t := t' } ∧ OuterOKIn A rows { en with t := t' } ∧
      WorldExtends (worldIn A en) (worldIn A { en with t := t' }) ∧
      ArenaExtends en.t.scope.nodes t'.scope.nodes ∧ ArenaExtends en.t.u.levels t'.u.levels ∧
      ArenaExtends en.t.scope.«meta» t'.scope.«meta» ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  obtain ⟨hok', hxN, hu, hraw⟩ := terms_node_store_ok ho.store hr h
  obtain ⟨-, -, -, -, hxM, -⟩ := terms_node_spec ho.store.terms.wf h
  have hxL : ArenaExtends en.t.u.levels t'.u.levels := by rw [hu]; exact ArenaExtends.refl _
  have hlw : LevelArenaWF t'.u.levels := by rw [hu]; exact ho.levels
  have hinst : InstOK t' := ho.inst.scope_grow (terms_node_scopeOnly h) hxN
  obtain ⟨hinv', ho', hX⟩ := hinv.term_stepIn hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' hlw hinst hxN hxL (fun k x h => hxM _ _ (ho.metas k x h))
  exact ⟨hinv', ho', hX, hxN, hxL, hxM, hraw⟩

/-- Interning levels into an engine's terms, under a mode. -/
theorem _root_.Layered.Nbe.Physical.Inv.level_stepIn (hF : NativeAuthorizedFrame) {A : Bool}
    {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {t' : term.Terms}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (h : LevelSteps en.t t') :
    Inv (worldIn A { en with t := t' }) G Δ { en with t := t' } ∧ OuterOKIn A rows { en with t := t' } ∧
      WorldExtends (worldIn A en) (worldIn A { en with t := t' }) ∧
      t'.scope = en.t.scope ∧ ArenaExtends en.t.u.levels t'.u.levels := by
  obtain ⟨hs, hok', hlw, hinst, hxL⟩ := h.ok ho.store ho.levels ho.inst
  have hxN : ArenaExtends en.t.scope.nodes t'.scope.nodes := by rw [hs]; exact ArenaExtends.refl _
  have hxM : ArenaExtends en.t.scope.«meta» t'.scope.«meta» := by rw [hs]; exact ArenaExtends.refl _
  obtain ⟨hinv', ho', hX⟩ := hinv.term_stepIn hF ho (lv := en.locals) (lb := en.local_binders) (xs := [])
    (by simp) hok' hlw hinst hxN hxL (fun k x h => hxM _ _ (ho.metas k x h))
  exact ⟨hinv', ho', hX, hs, hxL⟩

end Layered.Check
