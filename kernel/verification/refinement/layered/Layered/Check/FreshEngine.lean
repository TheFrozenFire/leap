import Layered.Check.Continuing
import Layered.Check.TermStep

/-!
# Fresh Checkers over an Input

`Checker::with_safety` and `Checker::continuing` build an engine over a term store, an environment and
the live synthetic context, with no node or metadata overlays. Such an engine satisfies `OuterOK`
from the store's and the environment's invariants, and its world is the world of every engine over
the same static parts.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `W` is the world of every engine over the terms `t`, the environment `ev`, the live context and
the known names `kn`. -/
def WorldOf (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) (W : World) : Prop :=
  ∀ en : nbe.Engine, en.t = t → en.env = ev → en.context = synthetic.Context.LIVE → en.known = kn →
    engineWorld en = W

/-- An engine over a store, an environment and the live context with no overlays satisfies `OuterOK`. -/
theorem fresh_engine_outer {rows : U32 → Option env.Decl} {en : nbe.Engine} {t : term.Terms}
    {ev : env.Environment} {kn : nbe.Known} {W : World}
    (ht : en.t = t) (hev : en.env = ev) (hctx : en.context = synthetic.Context.LIVE) (hkn : en.known = kn)
    (hn : en.nodes.val = []) (hm : en.«meta».val = [])
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hpin : en.locals.val = [] → ∀ (k : Nat) (m : scope_backend.Meta),
      arenaCell t.scope.«meta» k = some m → m.free.val = 0)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hK : nbe.Known.new ev synthetic.Context.LIVE = ok kn)
    (hW : WorldOf t ev kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W) (hPinD2 : PinD2StringFallback W) :
    OuterOK rows en ∧ engineWorld en = W := by
  have hWe : engineWorld en = W := hW en ht hev hctx hkn
  subst ht hev hkn
  refine ⟨⟨hok, hlw, hinst, fun k x hx => by simp [hn] at hx, fun k x hx => by simp [hm] at hx, hpin,
    by rw [hctx]; exact hE, by rw [hctx]; exact knownOK_live hK, by rw [hWe]; exact hNat,
    by rw [hWe]; exact hPinD2⟩, hWe⟩

/-- `Checker::with_safety` (`check.rs:160-177`) over an input: the checker's engine satisfies `Inv` in a
root frame and `OuterOK`, its world is the input's, and its store keeps `StoreInv`. -/
theorem checker_with_safety_ok {rows : U32 → Option env.Decl} {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker} {kn : nbe.Known}
    {W : World} {G : Ghost}
    (h : check.Checker.with_safety t ev synthetic.Context.LIVE s params unsafe_ = ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hpin : ∀ (k : Nat) (m : scope_backend.Meta), arenaCell t.scope.«meta» k = some m → m.free.val = 0)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hK : nbe.Known.new ev synthetic.Context.LIVE = ok kn)
    (hW : WorldOf t ev kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W) (hPinD2 : PinD2StringFallback W)
    (hstore : StoreInv W G s ev) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows ck.en ∧ engineWorld ck.en = W ∧
      StoreInv W G' ck.en.s ev ∧ ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = synthetic.Context.LIVE ∧
      ck.en.known = kn ∧ ck.en.locals.val = [] ∧ ck.en.«meta».val = [] ∧ Δ.params = params.val ∧
      Δ.unsafe_ = unsafe_ ∧ Δ.partial_ = false ∧ ck.gadgets = none := by
  have h0 := h
  unfold check.Checker.with_safety at h0
  obtain ⟨store1, -, h0⟩ := bind_eq_ok h0
  obtain ⟨en, hnew, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  obtain ⟨ht, hev, hctx, hknew, hn, hm, hl⟩ := engine_new_fields hnew
  have hkn : en.known = kn := Result.ok_injective (hknew.symm.trans hK)
  obtain ⟨ho, hWe⟩ := fresh_engine_outer (rows := rows) ht hev hctx hkn hn hm hok hlw hinst (fun _ => hpin) hE hK
    hW hNat hPinD2
  have hwm : WorldMatches W en := hWe ▸ ho.world
  obtain ⟨G', Δ, hinv, hst, -, -, hpar, huns, hpart, -, hgad⟩ := checker_with_safety_inv hstore h hwm
  exact ⟨G', Δ, hWe ▸ hinv, ho, hWe, hst, ht, hev, hctx, hkn, hl, hm, hpar, huns, hpart, hgad⟩

/-- `Checker::continuing` (`check.rs`) over an input: the checker's engine with the saved locals
satisfies `Inv` and `OuterOK`, its world is the input's, and its store keeps `StoreInv`. -/
theorem checker_continuing_ok {rows : U32 → Option env.Decl} {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker} {kn : nbe.Known}
    {W : World} {G : Ghost} {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing t ev synthetic.Context.LIVE s params unsafe_ locals lbs = ok ck)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (hpin : locals.val = [] →
      ∀ (k : Nat) (m : scope_backend.Meta), arenaCell t.scope.«meta» k = some m → m.free.val = 0)
    (hE : EnvOK t ev synthetic.Context.LIVE rows) (hK : nbe.Known.new ev synthetic.Context.LIVE = ok kn)
    (hW : WorldOf t ev kn W) (hNat : ∀ n, W.authorized n → NatReservedOK W) (hPinD2 : PinD2StringFallback W)
    (hstore : StoreInv W G s ev)
    (hopen : ∀ (lid : Nat) (l : LocalCode), G.locals s.context.val lid = some l →
      ∃ tyExpr, locals.val[l.index]? = some (tyExpr, l.value) ∧
        Evidence W G.locals (.dependent s.context.val) (.eval CEnv.empty tyExpr l.ty)) :
    ∃ G' Δ, Inv (engineWorld ck.en) G' Δ ck.en ∧ OuterOK rows ck.en ∧ engineWorld ck.en = W ∧
      StoreInv W G' ck.en.s ev ∧ G'.locals = G.locals ∧ ck.en.s.context = s.context ∧
      Δ.context = s.context.val ∧ Δ.locals = G.locals s.context.val ∧ ck.en.locals = locals ∧
      ck.en.local_binders = lbs ∧ ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.«meta».val = [] ∧ ck.gadgets = none := by
  have h0 := h
  unfold check.Checker.continuing at h0
  obtain ⟨e, hnew, h0⟩ := bind_eq_ok h0
  obtain ⟨e1, hil, h0⟩ := bind_eq_ok h0
  cases Result.ok_injective h0
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨ht, hev, hctx, hknew, hn, hm, -⟩ := engine_new_fields hnew
  have hkn : e.known = kn := Result.ok_injective (hknew.symm.trans hK)
  obtain ⟨ho, hWe⟩ := fresh_engine_outer (rows := rows)
    (en := { { e with locals := locals } with local_binders := lbs }) ht hev hctx hkn hn hm hok hlw hinst hpin hE
    hK hW hNat hPinD2
  have hwm : WorldMatches W _ := hWe ▸ ho.world
  obtain ⟨G', Δ, hinv, hst, hGl, hctxs, hΔc, hΔl, hloc, hlb, hte, heve, -, -⟩ :=
    checker_continuing_inv hstore hopen h hwm
  exact ⟨G', Δ, hWe ▸ hinv, ho, hWe, hst, hGl, hctxs, hΔc, hΔl, hloc, hlb, hte, heve, hm, rfl⟩

#print axioms checker_with_safety_ok
#print axioms checker_continuing_ok

#print axioms fresh_engine_outer

end Layered.Check
