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

/-! ### `subst_levels` -/

private theorem universe_args_slice {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (h : expr_ast.universe_args.UniverseArgs.as_slice us = ok sl) : sl.val = UniverseArgs.toList us := by
  unfold expr_ast.universe_args.UniverseArgs.as_slice at h
  cases us with
  | none =>
    cases Result.ok_injective h
    rw [Array.val_to_slice]; rfl
  | some v =>
    simp only [lift, bind_ok] at h
    unfold alloc.vec.Vec.as_slice at h
    cases Result.ok_injective h
    rfl

private theorem vec_push_val'' {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- `instantiate_levels::subst_levels` loop (`term.rs:367-369`): each level is substituted. -/
theorem subst_levels_loop_ok (ps us : Slice U32) (vals : List Lvl) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (out : alloc.vec.Vec U32)
      (res : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = ok res →
      LevelArenaWF t.u.levels → List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals →
      (∀ l ∈ iter.slice.val.drop iter.i, l.val < arenaLen t.u.levels) →
      res.1 = { t with u := res.1.u } ∧ LevelArenaWF res.1.u.levels ∧
        ArenaExtends t.u.levels res.1.u.levels ∧
        ∃ outs, res.2.val = out.val ++ outs ∧
          List.Forall₂ (LevelSubst (arenaCell res.1.u.levels) ps.val vals)
            (iter.slice.val.drop iter.i) outs := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t out res h hw hvals hin
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨⟨i, t1⟩, hsl, h⟩ := bind_eq_ok h
    obtain ⟨out1, hout1, hloop⟩ := bind_eq_ok h
    unfold term.Terms.subst_level at hsl
    obtain ⟨⟨i', u1⟩, hsu, hsl⟩ := bind_eq_ok hsl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsl)
    have hl0 := hin _ (by rw [hdrop]; exact .head _)
    obtain ⟨lv, hlv⟩ := lvlEval_exists hw _ _ rfl hl0
    obtain ⟨hw1, hx1, hres⟩ := universes_subst_level_lvlEval hw hvals hlv hsu
    have hvals1 : List.Forall₂ (LvlEval (arenaCell u1.levels)) us.val vals :=
      hvals.imp (fun _ _ hr => hr.mono hx1)
    have hin1 : ∀ l ∈ iter.slice.val.drop (iter.i + 1), l.val < arenaLen u1.levels := fun l hl => by
      have := hin l (by rw [hdrop]; exact .tail _ hl)
      have := arenaLen_le_of_extends hw.mem hw1.mem hx1
      omega
    obtain ⟨heq2, hw2, hx2, outs, hout2, hfor⟩ :=
      ih { iter with i := iter.i + 1 } { t with u := u1 } out1 res hloop hw1 hvals1 hin1
    refine ⟨by rw [heq2], hw2, hx1.trans hx2, i' :: outs, ?_, ?_⟩
    · rw [hout2, vec_push_val'' hout1]; simp
    · rw [hdrop]
      refine .cons ⟨lv, hlv.mono (fun _ _ h => hx1.trans hx2 _ _ h), hres.mono (fun _ _ h => hx2 _ _ h)⟩ ?_
      simpa using hfor
  · rename_i hnlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hnil : iter.slice.val.drop iter.i = [] :=
      List.drop_eq_nil_of_le (by simp [Slice.len] at hnlt; omega)
    rw [hnil]
    exact ⟨rfl, hw, ArenaExtends.refl _, [], by simp, .nil⟩

theorem subst_levels_ok {t t1 : term.Terms} {ls ps us : Slice U32} {vals : List Lvl}
    {ua : expr_ast.universe_args.UniverseArgs}
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = ok (ua, t1))
    (hw : LevelArenaWF t.u.levels) (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hin : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels) :
    t1 = { t with u := t1.u } ∧ LevelArenaWF t1.u.levels ∧ ArenaExtends t.u.levels t1.u.levels ∧
      List.Forall₂ (LevelSubst (arenaCell t1.u.levels) ps.val vals) ls.val (UniverseArgs.toList ua) := by
  unfold term.Terms.instantiate_levels.subst_levels at h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  cases Result.ok_injective hiter
  obtain ⟨⟨t2, out1⟩, hloop, h⟩ := bind_eq_ok h
  obtain ⟨ua', hua, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨heq, hw2, hx2, outs, hout, hfor⟩ :=
    subst_levels_loop_ok ps us vals _ t _ _ hloop hw hvals (by simpa using hin)
  refine ⟨heq, hw2, hx2, ?_⟩
  have hout' : out1.val = outs := by simpa [alloc.vec.Vec.with_capacity] using hout
  have hua' : UniverseArgs.toList ua = out1.val := by
    unfold expr_ast.universe_args.UniverseArgs.new at hua
    obtain ⟨b, hb, hua⟩ := bind_eq_ok hua
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hua
    · rename_i he
      cases Result.ok_injective hua
      simp at he
      simp [UniverseArgs.toList, he]
    · simp only [lift, bind_ok] at hua
      cases Result.ok_injective hua
      rfl
  rw [hua', hout']
  simpa using hfor

end Layered.Check
