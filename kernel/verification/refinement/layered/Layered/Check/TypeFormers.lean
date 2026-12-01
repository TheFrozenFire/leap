import Layered.Check.QuoteInv

/-!
# Type Formers of an Inductive Block (`inductive.rs`: `check_type_formers`)

`Checker::ensure_sort` reduces a type to weak head normal form and reads a sort off it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {rows : U32 → Option env.Decl} (hF : NativeAuthorizedFrame)

include hF in
/-- `Checker::ensure_sort` (`check.rs:340-351`): the weak head normal form of `e` is a sort node, and
either `e` itself or a certified reduct of it. -/
theorem ensure_sort_ok {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e l : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < arenaLen ck.en.t.scope.nodes) (h : check.Checker.ensure_sort ck e = ok (.Ok l, ck')) :
    ∃ G' w, QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      arenaCell ck'.en.t.scope.nodes w.val = some (.«Sort» l) ∧
      (w = e ∨ WhnfCert (engineWorld ck'.en) G'.locals Δ e w) := by
  unfold check.Checker.ensure_sort at h
  obtain ⟨⟨r0, ck1⟩, hw, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ =>
    have := (Prod.mk.inj (Result.ok_injective h)).1
    cases this
  | Ok w =>
    obtain ⟨G1, hq, hck, hlt, hc⟩ := checker_whnf_ok hF hinv ho he hw
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    simp only [lift] at hi
    cases Result.ok_injective hi
    have hcell := arena_index_cell hq.outer.store.terms.nodesWF hn
    rw [cast_usize_val] at hcell
    cases n with
    | «Sort» l0 =>
      obtain ⟨hl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases hl
      exact ⟨G1, w, hq, hck, hcell, hc⟩
    | _ =>
      all_goals
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have := (Prod.mk.inj (Result.ok_injective h)).1
        cases this

include hF in
/-- `Checker::local` (`check.rs`): appending a checker local writes its free variable; the engine
invariant moves to the world of the written engine. -/
theorem checker_local_inv {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hmeta : ck.en.«meta».val = [])
    (h : check.Checker.local ck ty val binder = ok (r, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧ ck'.en.locals.val = ck.en.locals.val ++ [(ty, val)] ∧
      ArenaExtends ck.en.t.scope.nodes ck'.en.t.scope.nodes ∧ ScopeOnly ck.en.t ck'.en.t ∧
      arenaCell ck'.en.t.scope.nodes r.val = some (.Free x) ∧
      ck' = { ck with en := { ck.en with t := ck'.en.t, locals := ck'.en.locals, local_binders := ck'.en.local_binders } } ∧
      Inv (engineWorld ck'.en) G Δ ck'.en ∧ OuterOK rows ck'.en ∧ ck'.en.«meta».val = [] := by
  have hsc := checker_local_scope h
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hst, hxt, hu, hcell⟩ := checker_local_ok ho.store h
  obtain ⟨hinv', ho', -⟩ := hinv.term_step hF ho hlv hst (by rw [hu]; exact ho.levels)
    (ho.inst.scope_grow hsc hxt) hxt (by rw [hu]; exact ArenaExtends.refl _)
    (fun k y hk => by
      change ck.en.«meta».val[k]? = some y at hk
      rw [hmeta] at hk
      simp at hk)
    (fun hnil => by rw [hlv] at hnil; simp at hnil)
  exact ⟨x, hx, hlv, hxt, hsc, hcell, rfl, hinv', ho', hmeta⟩

/-- `Terms::max` (`term.rs`) interns the maximum of two levels. -/
theorem terms_max_ok {t t' : term.Terms} {a b i : U32} {u v : Lvl} (hw : LevelArenaWF t.u.levels)
    (ha : LvlEval (arenaCell t.u.levels) a u) (hb : LvlEval (arenaCell t.u.levels) b v)
    (h : term.Terms.max t a b = ok (i, t')) :
    t' = { t with u := t'.u } ∧ LevelArenaWF t'.u.levels ∧ ArenaExtends t.u.levels t'.u.levels ∧
      LvlEval (arenaCell t'.u.levels) i (u.max v) := by
  unfold term.Terms.max at h
  obtain ⟨⟨i0, u0⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold term.Universes.max at hu
  obtain ⟨⟨o, a1, mp⟩, hmm, hu⟩ := bind_eq_ok hu
  obtain ⟨i1, hexp, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  cases o with
  | none => simp [core.option.Option.expect] at hexp
  | some idx =>
    simp only [core.option.Option.expect] at hexp
    cases Result.ok_injective hexp
    obtain ⟨hw', hx, he⟩ := make_max_lvlEval hw ha hb hmm
    exact ⟨rfl, hw', hx, he⟩

include hF in
/-- Interning levels only: the term scope is unchanged and the level arena only grows. -/
theorem _root_.Layered.Nbe.Physical.Inv.levels_step {G : Ghost} {Δ : Ctx} {en : nbe.Engine}
    {t' : term.Terms} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hs : t'.scope = en.t.scope) (hw : LevelArenaWF t'.u.levels)
    (hx : ArenaExtends en.t.u.levels t'.u.levels) (hinst : InstOK t') :
    Inv (engineWorld { en with t := t' }) G Δ { en with t := t' } ∧ OuterOK rows { en with t := t' } ∧
      WorldExtends (engineWorld en) (engineWorld { en with t := t' }) := by
  have hok : StoreOK t'.u.levels t'.scope := by rw [hs]; exact ho.store.mono_levels hx hw.mem
  exact hinv.term_step hF ho (lv := en.locals) (lb := en.local_binders) (xs := []) (by simp) hok hw hinst
    (by rw [hs]; exact ArenaExtends.refl _) hx
    (fun k y hk => by rw [hs]; exact ho.metas k y hk) (fun hnil => by rw [hs]; exact ho.pin hnil)

#print axioms ensure_sort_ok

end Layered.Check
