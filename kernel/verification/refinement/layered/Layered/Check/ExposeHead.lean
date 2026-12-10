import Layered.Check.QuotientSteps
import Layered.Check.EnvOK
import Layered.Terms.Substitute
import Layered.Terms.Spine

/-!
# Exposing a Head (`inductive::expose_head`)

`expose_head` contracts the head of a term's spine by source β, ζ or δ, by substitution and level
instantiation only. An exposed result reads a raw term related to the input by `ExposeStep`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `raw'` contracts the head of `raw`: β of a λ head applied to an argument, ζ of a `let` head, or
δ of a safe, total definition applied at as many levels as it has universe parameters. -/
def ExposeStep (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) (raw raw' : RawTerm) : Prop :=
  (∃ ty b a rest, RawTerm.spine raw = (.lam ty b, a :: rest) ∧ raw' = rest.foldl .app (b.substOne a 0)) ∨
  (∃ ty v b, (RawTerm.spine raw).1 = .letE ty v b ∧ raw' = (RawTerm.spine raw).2.foldl .app (b.substOne v 0)) ∨
  (∃ n us d value hints vals V V', (RawTerm.spine raw).1 = .const n us ∧ rows n = some d ∧
    d.kind = .Definition value hints ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
    List.Forall₂ (LvlEval levels) us vals ∧ d.params.val.length = us.length ∧
    RawTermDenotes nodes value V ∧ RawLvlMap (LevelMapped levels d.params.val us vals) V V' ∧
    raw' = (RawTerm.spine raw).2.foldl .app V')

theorem split_first_some {α : Type} {s r : Slice α} {x : α}
    (h : core.slice.Slice.split_first s = Result.ok (some (x, r))) : s.val = x :: r.val := by
  unfold core.slice.Slice.split_first at h
  split at h
  · cases Result.ok_injective h
  · rename_i y ys hy
    cases Result.ok_injective h
    simpa [Slice.from_val] using hy

/-- Every level of a list below the length of a well-formed level arena evaluates. -/
theorem lvlEval_list {L : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF L) :
    ∀ us : List U32, (∀ l ∈ us, l.val < arenaLen L) → ∃ vals, List.Forall₂ (LvlEval (arenaCell L)) us vals
  | [], _ => ⟨[], .nil⟩
  | l :: us, h => by
    obtain ⟨u, hu⟩ := lvlEval_exists hw l.val l rfl (h l (by simp))
    obtain ⟨vals, hv⟩ := lvlEval_list hw us (fun x hx => h x (by simp [hx]))
    exact ⟨u :: vals, .cons hu hv⟩

/-- `inductive::expose_head` (`inductive.rs:295-318`). -/
theorem expose_head_ok {ck ck' : check.Checker} {e : U32} {o : Option U32} {raw : RawTerm}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t) (hE : EnvOK ck.en.t ck.en.env ctx rows)
    (hr : RawTermDenotes (termCell ck.en.t.scope) e raw)
    (h : inductive.expose_head ck e = Result.ok (o, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (termCell ck'.en.t.scope) i raw' ∧
        ExposeStep (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows raw raw' := by
  sorry

#print axioms expose_head_ok

end Layered.Check
