import Proof.Nbe.Fresh
import Proof.Nbe.CongruentBinder

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The state supplied to a binder callback has one more rigid level and preserves the caller's handles and local frame. -/
structure BinderEntry (W : World) (names : verified_arena.Arena env.NameKey)
    (G : Ghost) (Δ : Ctx) (source : nbe.Engine) (dom : nbe.V) (D : CVal)
    (G1 : Ghost) (Δ1 : Ctx) (en : nbe.Engine) (x : nbe.V) : Prop where
  ghost : GhostExtends G G1 (Rd.ofEngine names source)
  frame : FrameGrows Δ {Δ1 with depth := Δ.depth}
  store : EngineExtends G G1 (Rd.ofEngine names source) (Rd.ofEngine names en)
  inv : Inv W G1 Δ1 names en
  depth : Δ1.depth = Δ.depth + 1
  reads : ReadsVal (Rd.ofEngine names en) x (.rigidVar Δ.depth D)
  usable : UsableBy (G.handles.val dom) (G1.handles.val x)

/-- Captured values retain their readings, scope bounds and usability on binder entry. -/
theorem BinderEntry.val {W names G Δ self dom D G1 Δ1 en x v a}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (read : ReadsVal (Rd.ofEngine names self) v a) (bound : a.Below Δ.depth)
    (usable : G.UsableVal Δ v) :
    ReadsVal (Rd.ofEngine names en) v a ∧ a.Below Δ1.depth ∧ G1.UsableVal Δ1 v := by
  refine ⟨read.mono h.store, bound.mono (by rw [h.depth]; omega), ?_⟩
  have use := h.ghost.usableVal h.frame read usable
  simpa only [Ghost.UsableVal, LocalOrigin.allows_depth] using use

/-- Captured environments retain their readings, scope bounds and usability on binder entry. -/
theorem BinderEntry.env {W names G Δ self dom D G1 Δ1 en x e σ}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (read : EnvRep (Rd.ofEngine names self) e σ) (bound : σ.Below Δ.depth)
    (usable : G.UsableEnv Δ e) :
    EnvRep (Rd.ofEngine names en) e σ ∧ σ.Below Δ1.depth ∧ G1.UsableEnv Δ1 e := by
  refine ⟨read.mono h.store, bound.mono (by rw [h.depth]; omega), ?_⟩
  obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp read.isSome
  unfold Ghost.UsableEnv
  rw [h.ghost.envs _ _ hn]
  have use := h.frame.allows usable
  simpa only [LocalOrigin.allows_depth] using use

/-- The fresh argument is in scope and usable wherever the caller's domain is usable. -/
theorem BinderEntry.argument {W names G Δ self dom D G1 Δ1 en x}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (bound : D.Below Δ.depth) (usable : G.UsableVal Δ dom) :
    (CVal.rigidVar Δ.depth D).Below Δ1.depth ∧ G1.UsableVal Δ1 x := by
  refine ⟨⟨⟨by rw [h.depth]; omega, bound.mono (by rw [h.depth]; omega)⟩, trivial⟩, ?_⟩
  apply h.usable
  have use := h.frame.allows usable
  simpa only [LocalOrigin.allows_depth] using use

/-- Existing value handles keep their origins on binder entry. -/
theorem BinderEntry.valOrigin {W names G Δ self dom D G1 Δ1 en x v a}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (read : ReadsVal (Rd.ofEngine names self) v a) : G1.handles.val v = G.handles.val v := by
  obtain ⟨raw, hr⟩ := Option.isSome_iff_exists.mp read.isSome
  exact h.ghost.vals _ _ hr

/-- Existing environment handles keep their origins on binder entry. -/
theorem BinderEntry.envOrigin {W names G Δ self dom D G1 Δ1 en x e σ}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (read : EnvRep (Rd.ofEngine names self) e σ) : G1.handles.env e = G.handles.env e := by
  obtain ⟨raw, hr⟩ := Option.isSome_iff_exists.mp read.isSome
  exact h.ghost.envs _ _ hr

/-- A callback's captured-value origin is usable wherever the original value and domain are usable. -/
theorem BinderEntry.pairRefines {W names G Δ self dom D G1 Δ1 en x p P}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (read : ReadsVal (Rd.ofEngine names self) p P)
    (up : G.UsableVal Δ p) (ud : G.UsableVal Δ dom) :
    (G1.pairOrigin p x).Refines (G.pairOrigin p dom) := by
  unfold Ghost.pairOrigin
  rw [h.valOrigin read]
  exact LocalOrigin.Refines.join (.join_left _ _) (h.usable.trans (.join_right up ud))

/-- A callback's two captured values and argument are usable wherever the captures and original domain are usable. -/
theorem BinderEntry.tripleRefines {W names G Δ self dom D G1 Δ1 en x p P q Q}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (hp : ReadsVal (Rd.ofEngine names self) p P) (hq : ReadsVal (Rd.ofEngine names self) q Q)
    (up : G.UsableVal Δ p) (uq : G.UsableVal Δ q) (ud : G.UsableVal Δ dom) :
    ((G1.pairOrigin p q).join (G1.handles.val x)).Refines
      ((G.pairOrigin p q).join (G.handles.val dom)) := by
  unfold Ghost.pairOrigin
  rw [h.valOrigin hp, h.valOrigin hq]
  exact LocalOrigin.Refines.join (.join_left _ _)
    (h.usable.trans (.join_right (LocalOrigin.join_allows up uq) ud))

/-- A body callback's environment, argument and term origin refine the original domain, environment and term origin. -/
theorem BinderEntry.envRefines {W names G Δ self dom D G1 Δ1 en x e σ}
    (h : BinderEntry W names G Δ self dom D G1 Δ1 en x)
    (read : EnvRep (Rd.ofEngine names self) e σ)
    (ue : G.UsableEnv Δ e) (ud : G.UsableVal Δ dom) (body : U32) :
    (((G1.handles.env e).join (G1.handles.val x)).join (termOrigin W Δ1 body)).Refines
      (((G.handles.val dom).join (G.handles.env e)).join (termOrigin W Δ body)) := by
  have ht : termOrigin W Δ1 body = termOrigin W Δ body := by
    unfold termOrigin
    rw [h.frame.context]
  rw [h.envOrigin read, ht]
  have left := LocalOrigin.Refines.join_left
    ((G.handles.val dom).join (G.handles.env e)) (termOrigin W Δ body)
  exact LocalOrigin.Refines.join
    (LocalOrigin.Refines.join ((LocalOrigin.Refines.join_right ud ue).trans left)
      (h.usable.trans ((LocalOrigin.Refines.join_left _ _).trans left)))
    (LocalOrigin.Refines.join_right (LocalOrigin.join_allows ud ue) (termOrigin_allows W Δ body))

/-- A postcondition can forget return evidence without changing engine preservation. -/
theorem EnginePost.map {α : Type} {W names G Δ self out}
    {Q Q' : Ctx → Ghost → Rd → α → Prop}
    (h : EnginePost W names G Δ self out Q)
    (hq : ∀ Δ G R x, Q Δ G R x → Q' Δ G R x) : EnginePost W names G Δ self out Q' := by
  obtain ⟨G', Δ', hg, hf, hi, hs, hret⟩ := h
  exact ⟨G', Δ', hg, hf, hi, hs, fun x hx => hq _ _ _ _ (hret x hx)⟩

/-- The generated binder helper allocates its argument, invokes the callback one level deeper, and restores the caller's depth on every Rust result. -/
theorem under_contract {α β : Type} {W names G Δ self dom D capture out}
    (fn : core.ops.function.FnOnce β (nbe.Engine × nbe.V)
      (core.result.Result α nbe.Failure × nbe.Engine))
    (Q : Ctx → Ghost → Rd → α → Prop)
    (call : nbe.Engine.under fn self dom capture = ok out)
    (inv : Inv W G Δ names self) (read : ReadsVal (Rd.ofEngine names self) dom D)
    (active : G.UsableVal Δ dom)
    (restore : ∀ Δ' g R a, Q Δ' g R a → Q {Δ' with depth := Δ.depth} g R a)
    (callback : ∀ en x G1 Δ1 result,
      BinderEntry W names G Δ self dom D G1 Δ1 en x →
      fn.call_once capture (en, x) = ok result → EnginePost W names G1 Δ1 en result Q) :
    EnginePost W names G Δ self out Q := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨x, en1⟩, allocated, call⟩ := bind_eq_ok call
  obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, result1⟩ :=
    fresh_spec W names self self.d dom x en1 allocated G Δ D inv read active
  obtain ⟨rx, ux⟩ := result1 x rfl
  obtain ⟨up, incremented, call⟩ := bind_eq_ok call
  have hu : up.val = Δ.depth + 1 := by
    have h := UScalar.add_equiv en1.d 1#u32
    rw [incremented] at h
    simpa only [← hi1.frame.depth, hf1.depth, UScalar.ofNatCore_val_eq] using h.2.1
  let Δup := {Δ1 with depth := up.val}
  have entry : BinderEntry W names G Δ self dom D G1 Δup {en1 with d := up} x :=
    ⟨hg1, ⟨rfl, hf1.scope, hf1.context, ⟨hf1.extends_.params, hf1.extends_.locals⟩, hf1.termLocals⟩, hs1,
      hi1.withDepth up, hu, by simpa only [← inv.frame.depth] using rx, ux⟩
  obtain ⟨⟨r, en2⟩, invoked, call⟩ := bind_eq_ok call
  obtain ⟨G2, Δ2, hg2, hf2, hi2, hs2, result2⟩ := callback _ _ _ _ _ entry invoked
  obtain ⟨down, decremented, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  have hdown : down.val = Δ.depth := by
    have h := UScalar.sub_equiv en2.d 1#u32
    rw [decremented] at h
    have hdepth : Δ2.depth = en2.d.val := hi2.frame.depth
    have hinner := hf2.depth
    dsimp only [Δup] at hinner
    have hone : (1#u32 : U32).val = 1 := rfl
    rw [hone] at h
    have hsub : en2.d.val = down.val + 1 := h.2.1
    omega
  refine ⟨G2, {Δ2 with depth := down.val}, hg1.trans hg2 hs1,
    ⟨hdown, hf2.scope.trans hf1.scope, hf2.context.trans hf1.context,
      ⟨hf2.extends_.params.trans hf1.extends_.params,
        fun i l h => hf2.extends_.locals i l (hf1.extends_.locals i l h)⟩,
      hf2.termLocals.trans hf1.termLocals⟩,
    hi2.withDepth down, hs1.trans hs2, ?_⟩
  intro v returned
  simpa only [hdown] using restore _ _ _ _ (result2 v returned)

end Kernel.Proof.Nbe
