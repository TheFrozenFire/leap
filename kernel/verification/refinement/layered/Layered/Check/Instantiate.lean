import Layered.Check.WorldMeta
import Layered.Terms.Abstract
import Layered.Nbe.LevelPrimitiveBE

/-!
# Level Instantiation (`term.rs`: `instantiate_levels`)

`Terms::instantiate_levels e ps us` substitutes the universe parameters `ps` by the levels `us` in
every level of `e`. On raw terms its effect is `RawLvlMap (LevelSubst …)`: the term with each level
handle replaced by a handle of the substituted level.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Level handle `l'` denotes the level of `l` with parameters `ps` substituted by `vals`. -/
def LevelSubst (levels : Nat → Option level_ast.Univ) (ps : List U32) (vals : List Lvl)
    (l l' : U32) : Prop :=
  ∃ lv, LvlEval levels l lv ∧ LvlEval levels l' (fun φ => lv (substOf ps vals φ))

theorem LevelSubst.mono {a b : Nat → Option level_ast.Univ}
    (hx : ∀ i x, a i = some x → b i = some x) {ps : List U32} {vals : List Lvl} {l l' : U32}
    (h : LevelSubst a ps vals l l') : LevelSubst b ps vals l l' := by
  obtain ⟨lv, h1, h2⟩ := h
  exact ⟨lv, h1.mono hx, h2.mono hx⟩

/-- Two raw terms equal up to the level-handle relation `R`. -/
inductive RawLvlMap (R : U32 → U32 → Prop) : RawTerm → RawTerm → Prop where
  | bound {i : Nat} : RawLvlMap R (.bound i) (.bound i)
  | free {v : U32} : RawLvlMap R (.free v) (.free v)
  | sort {l l' : U32} : R l l' → RawLvlMap R (.sort l) (.sort l')
  | const {n : U32} {ls ls' : List U32} : List.Forall₂ R ls ls' → RawLvlMap R (.const n ls) (.const n ls')
  | app {f a f' a' : RawTerm} : RawLvlMap R f f' → RawLvlMap R a a' → RawLvlMap R (.app f a) (.app f' a')
  | lam {t b t' b' : RawTerm} : RawLvlMap R t t' → RawLvlMap R b b' →
      RawLvlMap R (.lam t b) (.lam t' b')
  | pi {t b t' b' : RawTerm} : RawLvlMap R t t' → RawLvlMap R b b' → RawLvlMap R (.pi t b) (.pi t' b')
  | letE {t v b t' v' b' : RawTerm} : RawLvlMap R t t' → RawLvlMap R v v' → RawLvlMap R b b' →
      RawLvlMap R (.letE t v b) (.letE t' v' b')
  | proj {n i : U32} {s s' : RawTerm} : RawLvlMap R s s' → RawLvlMap R (.proj n i s) (.proj n i s')
  | natLit {n : Nat} : RawLvlMap R (.natLit n) (.natLit n)
  | strLit {s : String} : RawLvlMap R (.strLit s) (.strLit s)

theorem RawLvlMap.mono {R R' : U32 → U32 → Prop} (hR : ∀ l l', R l l' → R' l l')
    {a b : RawTerm} (h : RawLvlMap R a b) : RawLvlMap R' a b := by
  induction h with
  | bound => exact .bound
  | free => exact .free
  | sort h => exact .sort (hR _ _ h)
  | const h => exact .const (h.imp hR)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | proj _ ih => exact .proj ih
  | natLit => exact .natLit
  | strLit => exact .strLit

/-- A term whose levels are closed is unchanged by any level substitution. -/
theorem RawLvlMap.refl_closed {levels : Nat → Option level_ast.Univ} {ps : List U32} {vals : List Lvl} :
    ∀ (t : RawTerm), t.LevelsOK (LevelClosedA levels) → RawLvlMap (LevelSubst levels ps vals) t t
  | .bound _, _ => .bound
  | .free _, _ => .free
  | .natLit _, _ => .natLit
  | .strLit _, _ => .strLit
  | .sort l, h => .sort (by
      obtain ⟨u, hu, ha⟩ := closed_eval h
      refine ⟨u, hu, ?_⟩
      have : (fun φ => u (substOf ps vals φ)) = u := funext fun φ => ha _ _ (fun _ h => by cases h)
      rw [this]; exact hu)
  | .const _ ls, h => .const (by
      induction ls with
      | nil => exact .nil
      | cons l ls ih =>
        refine .cons ?_ (ih (fun x hx => h x (.tail _ hx)))
        obtain ⟨u, hu, ha⟩ := closed_eval (h l (.head _))
        refine ⟨u, hu, ?_⟩
        have : (fun φ => u (substOf ps vals φ)) = u := funext fun φ => ha _ _ (fun _ h => by cases h)
        rw [this]; exact hu)
  | .app f a, h => .app (refl_closed f h.1) (refl_closed a h.2)
  | .lam f a, h => .lam (refl_closed f h.1) (refl_closed a h.2)
  | .pi f a, h => .pi (refl_closed f h.1) (refl_closed a h.2)
  | .letE t v b, h => .letE (refl_closed t h.1) (refl_closed v h.2.1) (refl_closed b h.2.2)
  | .proj _ _ s, h => .proj (refl_closed s h)

/-- Every in-range handle of a well-formed level arena evaluates. -/
theorem lvlEval_exists {L : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF L) :
    ∀ (n : Nat) (l : U32), l.val = n → l.val < arenaLen L → ∃ u, LvlEval (arenaCell L) l u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hlt
    obtain ⟨node, hnode⟩ : ∃ node, arenaCell L l.val = some node := by
      rw [arenaCell_eq_append hw.mem]
      refine ⟨_, List.getElem?_eq_getElem ?_⟩
      unfold arenaLen at hlt
      simp only [List.length_append, ← hw.mem.baseLen]
      exact hlt
    have hear := hw.earlier _ _ hnode
    cases node with
    | Zero => exact ⟨_, .zero hnode⟩
    | Param p => exact ⟨_, .param hnode⟩
    | Succ a =>
      have ha : a.val < l.val := hear
      obtain ⟨u, hu⟩ := ih a.val (by omega) a rfl (by omega)
      exact ⟨_, .succ hnode hu⟩
    | Max a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      obtain ⟨u, hu⟩ := ih a.val (by omega) a rfl (by omega)
      obtain ⟨v, hv⟩ := ih b.val (by omega) b rfl (by omega)
      exact ⟨_, .max hnode hu hv⟩
    | IMax a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hear
      obtain ⟨u, hu⟩ := ih a.val (by omega) a rfl (by omega)
      obtain ⟨v, hv⟩ := ih b.val (by omega) b rfl (by omega)
      exact ⟨_, .imax hnode hu hv⟩

theorem arenaLen_le_of_extends {α : Type} {a b : verified_arena.Arena α} (ha : InMemoryArenaWF a)
    (hb : InMemoryArenaWF b) (hx : ArenaExtends a b) : arenaLen a ≤ arenaLen b := by
  rcases Nat.eq_zero_or_pos (arenaLen a) with h0 | hpos
  · omega
  · obtain ⟨x, hxc⟩ : ∃ x, arenaCell a (arenaLen a - 1) = some x := by
      rw [arenaCell_eq_append ha]
      refine ⟨_, List.getElem?_eq_getElem ?_⟩
      have := hpos
      unfold arenaLen at this ⊢
      simp only [List.length_append, ← ha.baseLen]
      omega
    have := arenaCell_some_lt hb (hx _ _ hxc)
    omega

/-- The term store invariant transfers to an extended level arena. -/
theorem _root_.Layered.Terms.StoreOK.mono_levels {L L' : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (h : StoreOK L s) (hx : ArenaExtends L L') (hw : InMemoryArenaWF L') : StoreOK L' s where
  terms :=
    { levelsWF := hw
      nodesWF := h.terms.nodesWF
      metasWF := h.terms.metasWF
      len := h.terms.len
      decodes := h.terms.decodes
      exact := h.terms.exact
      poly := fun e m raw hm hr hp =>
        RawTerm.LevelsOK.mono (fun _ hl => hl.mono hx) raw (h.terms.poly e m raw hm hr hp)
      levelsIn := fun e n hn => by
        have hle := arenaLen_le_of_extends h.terms.levelsWF hw hx
        have := h.terms.levelsIn e n hn
        cases n <;> simp only [NodeLevelsOK] at this ⊢
        · omega
        · exact fun l hl => by have := this l hl; omega }
  freeNames := h.freeNames
  abstracts := h.abstracts

end Layered.Check
