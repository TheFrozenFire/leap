import Layered.Check.TermsPrivExt
import Layered.Check.VerifierTermStep
import Layered.Check.SchemaCert

/-! Framing the reverse binder loop of a native verifier schema. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

def InNodes (t : term.Terms) (e : U32) : Prop := e.val < termLen t.scope

theorem nodes_mono {t u : term.Terms} (wf : StoreOK t.u.levels t.scope) (ext : TermsPrivExt t u)
    {e : U32} (h : InNodes t e) : InNodes u e := by
  sorry

private theorem verifier_binder {v w : native.Verifier} {p dom b i : U32}
    (call : native.Verifier.pi v p dom b = Result.ok (i, w) ∨ native.Verifier.lam v p dom b = Result.ok (i, w))
    (base : TermsPrivExt v.en.t v.en.t) (hd : InNodes v.en.t dom) (hb : InNodes v.en.t b) :
    w = { v with en := { v.en with t := w.en.t } } ∧ TermsPrivExt v.en.t w.en.t ∧ InNodes w.en.t i ∧
      w.en.t.u = v.en.t.u := by
  sorry

theorem holds_loop_frame (ctx : Slice (U32 × U32)) :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
    native.Verifier.holds_loop ctx v pi l r i = Result.ok out →
    TermsPrivExt v.en.t v.en.t → InNodes v.en.t pi → InNodes v.en.t l → InNodes v.en.t r →
    (∀ pair ∈ ctx.val, InNodes v.en.t pair.2) →
    out.1 = { v with en := { v.en with t := out.1.en.t } } ∧ TermsPrivExt v.en.t out.1.en.t ∧
    out.1.en.t.u = v.en.t.u := by
  sorry

/-- Physical state shared by consecutive schemas in one verifier engine. -/
structure VerifierState (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop where
  inv : Inv (natFree (engineWorld en)) G Δ en
  store : StoreOK en.t.u.levels en.t.scope
  levels : LevelArenaWF en.t.u.levels
  inst : InstOK en.t
  envOK : EnvOK en.t en.env en.context rows
  known : KnownOK en.env en.context en.known
  noNodes : en.packed.val = [] ∧ en.extra.val = []
  noLocals : en.locals.val = []

/-- The checker used by the verifier starts over the recorded store, in a closed checking frame. -/
theorem verifier_state_new {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {kn hb depth en}
    {rows : U32 → Option env.Decl} (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (inst : InstOK t) (envOK : EnvOK t ev ctx rows) (known : nbe.Known.new ev ctx = Result.ok kn)
    (resolutions : KnownResolutions ev ctx kn) (call : nbe.Engine.without_native t ev ctx hb depth = Result.ok en) :
    ∃ G Δ, VerifierState rows G Δ en ∧ Δ.params = [] ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
      Δ.depth = 0 ∧ Δ.context = 0 ∧ en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ en.known = kn := by
  sorry

theorem VerifierState.empty_table {rows G Δ en} (state : VerifierState rows G Δ en) :
    ∀ lid, G.locals Δ.context lid = none := by
  intro lid
  cases h : G.locals Δ.context lid with
  | none => rfl
  | some l =>
    obtain ⟨_, found, _⟩ := state.inv.extra.openLocals lid l h
    rw [state.noLocals] at found
    cases found

/-- A returning schema keeps the verifier ready for the next one and yields its certificate in the returned world. -/
theorem holds_verifier_state {v out : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    {rows G Δ} (state : VerifierState rows G Δ v.en)
    (ht : ty.val < termLen v.en.t.scope) (hl : lhs.val < termLen v.en.t.scope)
    (hr : rhs.val < termLen v.en.t.scope)
    (domains : ∀ pair ∈ ctx.val, pair.2.val < termLen v.en.t.scope)
    (call : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), out)) :
    ∃ built pi l r G', native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = Result.ok (built, pi, l, r) ∧
      out.en.t = built.en.t ∧ TermsPrivExt v.en.t out.en.t ∧
      out.en.t.u = v.en.t.u ∧ VerifierState rows G' Δ out.en ∧
      WorldExtends (natFree (engineWorld v.en)) (natFree (engineWorld out.en)) ∧
      SchemaCert (natFree (engineWorld out.en)) G'.locals Δ pi l r := by
  sorry

end Layered.Check
