import Layered.Nbe.Physical.OuterNbe

/-!
# Declaration Checking (`check.rs`: `check_typed`)

`check_typed` (`check.rs:72-137`) checks a definition, theorem, opaque constant or axiom on an
engine under the declaration's universe parameters. An accepted declaration has a certificate: its
type infers to a type whose weak head is a sort (the sort of a proposition for a theorem), and its
value, if any, checks against the type, in every frame of the engine's checking scope.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Leap.Refinement.Levels
open Leap.EndStatement hiding World

namespace Layered.Check

/-! ### 1. `verdict` at the checking boundary -/

theorem verdict_ok {T : Type} {en en' : nbe.Engine} {v : T}
    {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (h : nbe.diagnostic.verdict en (.Ok v) = ok (r, en')) : r = .Ok v ∧ en' = en := by
  unfold nbe.diagnostic.verdict at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-! ### 2. The certificate of an accepted declaration -/

/-- What `check_typed` establishes for declaration `d` in the frames of `Δ`'s scope current
under `T`: the type infers to `τ` whose weak head is the sort of `u` (`u = 0` for a theorem),
and the value, if any, checks against the type. -/
def DeclCertificate (W : World) (T : LocalTable) (Δ : Ctx) (d : env.Decl) (value : Option U32)
    (thm : Bool) : Prop :=
  ∃ τ u, (∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ' (.whnf τ (.sort u))) ∧
    (thm = true → u = Lvl.zero) ∧
    (∀ v, value = some v → ∀ Δ', ScopeFrame T Δ Δ' →
      Derives W Δ' (.checkValue true CEnv.empty v d.ty))

theorem replay_mono_and {W : World} {T T' : LocalTable} {Δ : Ctx} {f g : Form}
    (hg : LocalTable.Grows T T')
    (h : ∀ Δ', ScopeFrame T Δ Δ' → Derives W Δ' f ∧ Derives W Δ' g) :
    ∀ Δ', ScopeFrame T' Δ Δ' → Derives W Δ' f ∧ Derives W Δ' g := fun _ hf =>
  let ⟨hs, he⟩ := ScopeFrame.shrink hg hf
  let ⟨h1, h2⟩ := h _ hs
  ⟨h1.mono_locals he, h2.mono_locals he⟩

private theorem grows_post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (hp : EnginePost W G Δ en en' G') : LocalTable.Grows G.locals G'.locals :=
  fun c i l h => hp.ghost.locals c i l h

private theorem grows_trans {T T' T'' : LocalTable} (h1 : LocalTable.Grows T T')
    (h2 : LocalTable.Grows T' T'') : LocalTable.Grows T T'' :=
  fun c i l h => h2 c i l (h1 c i l h)

set_option hygiene false in
/-- The rejecting tail of `check_typed` after a type mismatch (`check.rs:101-133`). -/
local macro "mismatch_tail" : tactic => `(tactic| (
  obtain ⟨⟨r3, en5⟩, _, h⟩ := bind_eq_ok h
  cases r3 with
  | Err _ => cases Result.ok_injective h
  | Ok _ =>
    obtain ⟨⟨r4, en6⟩, _, h⟩ := bind_eq_ok h
    cases r4 with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h))

/-! ### 3. `check_typed` -/

theorem check_typed_sound (W : World)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {d : env.Decl} {value : Option U32} {thm : Bool}
    (hinv : Inv W G Δ en) (h : check.check_typed en d value thm = ok (.Ok (), en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ DeclCertificate W G'.locals Δ d value thm := by
  sorry

#print axioms check_typed_sound

end Layered.Check
