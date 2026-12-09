import Layered.Check.InstantiationInvariant
import Layered.Check.WorldMeta
import Layered.Terms.AbstractRange
import Layered.Nbe.LevelPrimitiveBE

/-!
# Level Instantiation (`term.rs`: `instantiate_levels`)

`Terms::instantiate_levels e ps us` substitutes the universe parameters `ps` by the levels `us` in
every level of `e`. On raw terms its effect is `RawLvlMap (LevelMapped …)`: the term with each level
handle replaced by a handle of the substituted level.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical Metalean
open Leap.Refinement.Models

namespace Layered.Check

theorem LevelSubst.mono {a b : Nat → Option level_ast.Univ}
    (hx : ∀ i x, a i = some x → b i = some x) {ps : List U32} {vals : List Lvl} {l l' : U32}
    (h : LevelSubst a ps vals l l') : LevelSubst b ps vals l l' := by
  obtain ⟨lv, h1, h2⟩ := h
  exact ⟨lv, h1.mono hx, h2.mono hx⟩

theorem rawUnivDenotes_fmono {a b : Nat → Option level_ast.Univ}
    (hx : ∀ i x, a i = some x → b i = some x) {ps : List U32} {hps : ps.Nodup} {l : U32}
    {r : RawLevel ps.length} (h : RawUnivDenotes a ps hps l r) : RawUnivDenotes b ps hps l r := by
  induction h with
  | zero hc => exact .zero (hx _ _ hc)
  | param hc hp => exact .param (hx _ _ hc) hp
  | succ hc _ ih => exact .succ (hx _ _ hc) ih
  | max hc _ _ iha ihb => exact .max (hx _ _ hc) iha ihb
  | imax hc _ _ iha ihb => exact .imax (hx _ _ hc) iha ihb

/-- A reading over a larger table of a handle a well-formed arena holds is a reading over the arena. -/
theorem rawUnivDenotes_down {A : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF A)
    {levels : Nat → Option level_ast.Univ} (hx : ∀ i x, arenaCell A i = some x → levels i = some x)
    {ps : List U32} {hps : ps.Nodup} {l : U32} {r : RawLevel ps.length}
    (h : RawUnivDenotes levels ps hps l r) (hl : l.val < arenaLen A) : RawUnivDenotes (arenaCell A) ps hps l r := by
  have cell : ∀ (l : U32) (c : level_ast.Univ), levels l.val = some c → l.val < arenaLen A →
      arenaCell A l.val = some c := fun l c hc hl => by
    obtain ⟨x, hx0⟩ : ∃ x, arenaCell A l.val = some x := by
      rw [arenaCell_eq_append hw.mem]
      refine ⟨_, List.getElem?_eq_getElem ?_⟩
      unfold arenaLen at hl
      simp only [List.length_append, ← hw.mem.baseLen]
      exact hl
    have := hx _ _ hx0
    rw [hc] at this
    cases this
    exact hx0
  induction h with
  | zero hc => exact .zero (cell _ _ hc hl)
  | param hc hp => exact .param (cell _ _ hc hl) hp
  | succ hc _ ih =>
    have hc' := cell _ _ hc hl
    have hear : _ < _ := hw.earlier _ _ hc'
    exact .succ hc' (ih (by omega))
  | max hc _ _ iha ihb =>
    have hc' := cell _ _ hc hl
    obtain ⟨h1, h2⟩ : _ ∧ _ := hw.earlier _ _ hc'
    exact .max hc' (iha (by omega)) (ihb (by omega))
  | imax hc _ _ iha ihb =>
    have hc' := cell _ _ hc hl
    obtain ⟨h1, h2⟩ : _ ∧ _ := hw.earlier _ _ hc'
    exact .imax hc' (iha (by omega)) (ihb (by omega))

/-- A reading over `ps` reads over `qs` when every parameter of `ps` is one of `qs` and `σ` renames it
so. -/
theorem rawUnivDenotes_rename {levels : Nat → Option level_ast.Univ} {ps qs : List U32} {hps : ps.Nodup}
    {hqs : qs.Nodup} {σ : Param ps.length → Level qs.length}
    (hσ : ∀ i : Fin ps.length, ∃ j : Fin qs.length, qs[j] = ps[i] ∧ σ i = Level.param j) {l : U32}
    {r : RawLevel ps.length} (h : RawUnivDenotes levels ps hps l r) :
    ∃ r', RawUnivDenotes levels qs hqs l r' ∧ (⟦r'⟧ : Level qs.length) = (⟦r⟧ : Level ps.length){σ} := by
  induction h with
  | zero hc => exact ⟨.zero, .zero hc, rfl⟩
  | @param _ p i hc hp =>
    obtain ⟨j, hj, hσj⟩ := hσ i
    exact ⟨.param j, .param hc (hj.trans hp), hσj.symm⟩
  | succ hc _ ih =>
    obtain ⟨a', ha', he⟩ := ih
    refine ⟨.succ a', .succ hc ha', ?_⟩
    change Level.succ ⟦a'⟧ = (Level.succ ⟦_⟧){σ}
    rw [Level.inst_succ, he]
  | max hc _ _ iha ihb =>
    obtain ⟨a', ha', hea⟩ := iha
    obtain ⟨b', hb', heb⟩ := ihb
    refine ⟨.max a' b', .max hc ha' hb', ?_⟩
    change Level.max ⟦a'⟧ ⟦b'⟧ = (Level.max ⟦_⟧ ⟦_⟧){σ}
    rw [hea, heb]
    rfl
  | imax hc _ _ iha ihb =>
    obtain ⟨a', ha', hea⟩ := iha
    obtain ⟨b', hb', heb⟩ := ihb
    refine ⟨.imax a' b', .imax hc ha' hb', ?_⟩
    change Level.imax ⟦a'⟧ ⟦b'⟧ = (Level.imax ⟦_⟧ ⟦_⟧){σ}
    rw [Level.inst_imax, hea, heb]

/-- A reading over `ps` of a level without parameters reads over any `qs`, as its instantiation. -/
theorem rawUnivDenotes_closed {levels : Nat → Option level_ast.Univ} {ps qs : List U32} {hps : ps.Nodup}
    {hqs : qs.Nodup} {σ : Param ps.length → Level qs.length} {l : U32} {r : RawLevel ps.length}
    (h : RawUnivDenotes levels ps hps l r) (hc : LevelClosedA levels l) :
    ∃ r', RawUnivDenotes levels qs hqs l r' ∧ (⟦r'⟧ : Level qs.length) = (⟦r⟧ : Level ps.length){σ} := by
  induction h with
  | zero hz => exact ⟨.zero, .zero hz, rfl⟩
  | param hc0 _ => cases hc <;> simp_all
  | @succ _ a0 _ hc0 _ ih =>
    have ha : LevelClosedA levels a0 := by
      cases hc with
      | succ hc1 ha => rw [hc0] at hc1; cases hc1; exact ha
      | _ => simp_all
    obtain ⟨a', ha', he⟩ := ih ha
    refine ⟨.succ a', .succ hc0 ha', ?_⟩
    change Level.succ ⟦a'⟧ = (Level.succ ⟦_⟧){σ}
    rw [Level.inst_succ, he]
  | @max _ a0 b0 _ _ hc0 _ _ iha ihb =>
    have hab : LevelClosedA levels a0 ∧ LevelClosedA levels b0 := by
      cases hc with
      | max hc1 ha hb => rw [hc0] at hc1; cases hc1; exact ⟨ha, hb⟩
      | _ => simp_all
    obtain ⟨a', ha', hea⟩ := iha hab.1
    obtain ⟨b', hb', heb⟩ := ihb hab.2
    refine ⟨.max a' b', .max hc0 ha' hb', ?_⟩
    change Level.max ⟦a'⟧ ⟦b'⟧ = (Level.max ⟦_⟧ ⟦_⟧){σ}
    rw [hea, heb]
    rfl
  | @imax _ a0 b0 _ _ hc0 _ _ iha ihb =>
    have hab : LevelClosedA levels a0 ∧ LevelClosedA levels b0 := by
      cases hc with
      | imax hc1 ha hb => rw [hc0] at hc1; cases hc1; exact ⟨ha, hb⟩
      | _ => simp_all
    obtain ⟨a', ha', hea⟩ := iha hab.1
    obtain ⟨b', hb', heb⟩ := ihb hab.2
    refine ⟨.imax a' b', .imax hc0 ha' hb', ?_⟩
    change Level.imax ⟦a'⟧ ⟦b'⟧ = (Level.imax ⟦_⟧ ⟦_⟧){σ}
    rw [Level.inst_imax, hea, heb]

theorem LevelInst.mono {a b : Nat → Option level_ast.Univ}
    (hx : ∀ i x, a i = some x → b i = some x) {ps us : List U32} {l l' : U32}
    (h : LevelInst a ps us l l') : LevelInst b ps us l l' := by
  obtain ⟨L0, hw, hx0, hl, hus, hd⟩ := h
  refine ⟨L0, hw, fun i x h => hx i x (hx0 i x h), hl, hus, fun qs hqs hps σ hσ lv hlv => ?_⟩
  obtain ⟨r, hr, he⟩ := hd qs hqs hps σ hσ lv hlv
  exact ⟨r, rawUnivDenotes_fmono hx hr, he⟩

/-- A substituted level denotes the instantiation of what its source denotes. -/
theorem LevelInst.apply {levels : Nat → Option level_ast.Univ} {ps us : List U32} {l l' : U32}
    (h : LevelInst levels ps us l l') {qs : List U32} {hqs : qs.Nodup} {hps : ps.Nodup}
    {σ : Param ps.length → Level qs.length}
    (hus : ∀ (i : Fin ps.length) (hi : i.val < us.length), UnivDenotes levels qs hqs (us[i.val]'hi) (σ i))
    {lv : Level ps.length} (hl : UnivDenotes levels ps hps l lv) : UnivDenotes levels qs hqs l' (lv{σ}) := by
  obtain ⟨L0, hw, hx, hlt, husl, hd⟩ := h
  refine hd qs hqs hps σ (fun i hi => ?_) lv ?_
  · obtain ⟨r, hr, he⟩ := hus i hi
    exact ⟨r, rawUnivDenotes_down hw hx hr (husl _ (List.getElem_mem hi)), he⟩
  · obtain ⟨r, hr, he⟩ := hl
    exact ⟨r, rawUnivDenotes_down hw hx hr hlt, he⟩

theorem LevelMapped.mono {a b : Nat → Option level_ast.Univ}
    (hx : ∀ i x, a i = some x → b i = some x) {ps us : List U32} {vals : List Lvl} {l l' : U32}
    (h : LevelMapped a ps us vals l l') : LevelMapped b ps us vals l l' :=
  ⟨h.1.mono hx, h.2.mono hx⟩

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

/-- A term each of whose levels relates to itself relates to itself. -/
theorem RawLvlMap.refl_of {R : U32 → U32 → Prop} {P : U32 → Prop} (hP : ∀ l, P l → R l l) :
    ∀ (t : RawTerm), t.LevelsOK P → RawLvlMap R t t
  | .bound _, _ => .bound
  | .free _, _ => .free
  | .natLit _, _ => .natLit
  | .strLit _, _ => .strLit
  | .sort l, h => .sort (hP l h)
  | .const _ ls, h => .const (by
      induction ls with
      | nil => exact .nil
      | cons l ls ih => exact .cons (hP l (h l (.head _))) (ih (fun x hx => h x (.tail _ hx))))
  | .app f a, h => .app (refl_of hP f h.1) (refl_of hP a h.2)
  | .lam f a, h => .lam (refl_of hP f h.1) (refl_of hP a h.2)
  | .pi f a, h => .pi (refl_of hP f h.1) (refl_of hP a h.2)
  | .letE t v b, h => .letE (refl_of hP t h.1) (refl_of hP v h.2.1) (refl_of hP b h.2.2)
  | .proj _ _ s, h => .proj (refl_of hP s h)

theorem _root_.Leap.Refinement.Terms.RawTerm.LevelsOK.and {P Q : U32 → Prop} :
    ∀ (t : RawTerm), t.LevelsOK P → t.LevelsOK Q → t.LevelsOK (fun l => P l ∧ Q l)
  | .sort _, h, h' => ⟨h, h'⟩
  | .const _ _, h, h' => fun l hl => ⟨h l hl, h' l hl⟩
  | .app f a, h, h' => ⟨and f h.1 h'.1, and a h.2 h'.2⟩
  | .lam f a, h, h' => ⟨and f h.1 h'.1, and a h.2 h'.2⟩
  | .pi f a, h, h' => ⟨and f h.1 h'.1, and a h.2 h'.2⟩
  | .letE t v b, h, h' => ⟨and t h.1 h'.1, and v h.2.1 h'.2.1, and b h.2.2 h'.2.2⟩
  | .proj _ _ s, h, h' => and s h h'
  | .bound _, h, _ => h
  | .free _, h, _ => h
  | .natLit _, h, _ => h
  | .strLit _, h, _ => h

theorem forall₂_mem_right_mem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, hy => by cases hy
  | _, _, .cons hr h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨x, hx, hxy⟩ := forall₂_mem_right_mem h y hy
      exact ⟨x, .tail _ hx, hxy⟩

/-- Levels substituted from levels that denote over `qs` when the substituted levels
do. -/
theorem RawLvlMap.levelsOK_inst {levels : Nat → Option level_ast.Univ} {R : U32 → U32 → Prop}
    {ps us qs : List U32} {hps : ps.Nodup} {hqs : qs.Nodup} {σ : Param ps.length → Level qs.length}
    (hR : ∀ l l', R l l' → LevelInst levels ps us l l')
    (hus : ∀ (i : Fin ps.length) (hi : i.val < us.length), UnivDenotes levels qs hqs (us[i.val]'hi) (σ i))
    {a b : RawTerm} (h : RawLvlMap R a b) :
    a.LevelsOK (fun l => ∃ u, UnivDenotes levels ps hps l u) →
      b.LevelsOK (fun l => ∃ u, UnivDenotes levels qs hqs l u) := by
  have one : ∀ l l', R l l' → (∃ u, UnivDenotes levels ps hps l u) → ∃ u, UnivDenotes levels qs hqs l' u :=
    fun l l' hr ⟨u, hu⟩ => ⟨_, (hR l l' hr).apply hus hu⟩
  induction h with
  | bound | free | natLit | strLit => exact fun _ => trivial
  | sort hr => exact one _ _ hr
  | const hf =>
    intro ha l' hl'
    obtain ⟨l, hl, hr⟩ := forall₂_mem_right_mem hf l' hl'
    exact one _ _ hr (ha l hl)
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact fun ha => ⟨ih1 ha.1, ih2 ha.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact fun ha => ⟨ih1 ha.1, ih2 ha.2.1, ih3 ha.2.2⟩
  | proj _ ih => exact ih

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

theorem lvlEval_lt {L : verified_arena.Arena level_ast.Univ} (hw : InMemoryArenaWF L) {l : U32} {u : Lvl}
    (h : LvlEval (arenaCell L) l u) : l.val < arenaLen L := by
  cases h <;> exact arenaCell_some_lt hw ‹_›

theorem forall2_lvlEval_lt {L : verified_arena.Arena level_ast.Univ} (hw : InMemoryArenaWF L) :
    ∀ {us : List U32} {vals : List Lvl}, List.Forall₂ (LvlEval (arenaCell L)) us vals →
      ∀ u ∈ us, u.val < arenaLen L
  | _, _, .nil, _, hu => by cases hu
  | _, _, .cons hr h, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact lvlEval_lt hw hr
    · exact forall2_lvlEval_lt hw h u hu

theorem levelSubst_closed {levels : Nat → Option level_ast.Univ} {ps : List U32} {vals : List Lvl} {l : U32}
    (h : LevelClosedA levels l) : LevelSubst levels ps vals l l := by
  obtain ⟨u, hu, ha⟩ := closed_eval h
  refine ⟨u, hu, ?_⟩
  have : (fun φ => u (substOf ps vals φ)) = u := funext fun φ => ha _ _ (fun _ h => by cases h)
  rw [this]; exact hu

theorem levelSubst_id {levels : Nat → Option level_ast.Univ} {ps : List U32} {vals : List Lvl} {l : U32}
    (hid : ∀ φ, substOf ps vals φ = φ) {lv : Lvl} (h : LvlEval levels l lv) : LevelSubst levels ps vals l l := by
  refine ⟨lv, h, ?_⟩
  have : (fun φ => lv (substOf ps vals φ)) = lv := funext fun φ => by rw [hid]
  rw [this]; exact h

/-- `Universes::subst_level` substitutes a level of a well-formed arena by levels the arena holds. -/
theorem levelInst_subst {u0 u1 : term.Universes} {ps us : Slice U32} {l res : U32}
    (hw : LevelArenaWF u0.levels) (hx : ArenaExtends u0.levels u1.levels) (hl : l.val < arenaLen u0.levels)
    (hus : ∀ u ∈ us.val, u.val < arenaLen u0.levels)
    (h : term.Universes.subst_level u0 l ps us = Result.ok (res, u1)) :
    LevelInst (arenaCell u1.levels) ps.val us.val l res :=
  ⟨u0.levels, hw, hx, hl, hus, fun _ _ _ _ hσ _ hlv => (universes_subst_level_spec rfl hw hσ hlv h).2.2⟩

/-- Substituting each parameter by itself keeps a level. -/
theorem levelInst_refl {A : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF A) {ps us : List U32}
    {l : U32} (hl : l.val < arenaLen A) (hus : ∀ u ∈ us, u.val < arenaLen A)
    (hcell : ∀ i : Fin ps.length, ∃ hi : i.val < us.length,
      arenaCell A (us[i.val]'hi).val = some (.Param ps[i])) :
    LevelInst (arenaCell A) ps us l l := by
  refine ⟨A, hw, fun _ _ h => h, hl, hus, fun qs hqs hps σ hσ lv hlv => ?_⟩
  have hren : ∀ i : Fin ps.length, ∃ j : Fin qs.length, qs[j] = ps[i] ∧ σ i = Level.param j := fun i => by
    obtain ⟨hi, hc⟩ := hcell i
    obtain ⟨r, hr, he⟩ := hσ i hi
    cases hr with
    | param hc' hp => rw [hc] at hc'; cases hc'; exact ⟨_, hp, he⟩
    | zero hc' | succ hc' _ | max hc' _ _ | imax hc' _ _ => rw [hc] at hc'; cases hc'
  obtain ⟨r, hr, rfl⟩ := hlv
  obtain ⟨r', hr', he⟩ := rawUnivDenotes_rename hren hr
  exact ⟨r', hr', he.symm⟩

/-- A level without parameters is kept by any substitution. -/
theorem levelInst_closed {A : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF A) {ps us : List U32}
    {l : U32} (hl : l.val < arenaLen A) (hus : ∀ u ∈ us, u.val < arenaLen A)
    (hc : LevelClosedA (arenaCell A) l) : LevelInst (arenaCell A) ps us l l :=
  ⟨A, hw, fun _ _ h => h, hl, hus, fun qs hqs _ σ _ _ hlv => by
    obtain ⟨r, hr, rfl⟩ := hlv
    obtain ⟨r', hr', he⟩ := rawUnivDenotes_closed (qs := qs) (hqs := hqs) (σ := σ) hr hc
    exact ⟨r', hr', he.symm⟩⟩

open Lean Elab Tactic Meta in
/-- Substitute each variable that a recorded `x = (a, b)` names the components of. -/
partial def substPairs : TacticM Unit := withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars ld.type).eq? | continue
    if l.isFVar && r.consumeMData.isAppOf ``Prod.mk then
      liftMetaTactic1 fun g => return some (← subst g ld.fvarId)
      substPairs
      return

/-- Substitute each variable that a recorded `x = (a, b)` names the components of. -/
elab "subst_pairs" : tactic => substPairs

/-- `unwind h using [ls]`, splitting each `if` by its condition. -/
macro "wind_using " h:ident " [" ls:ident,* "]" : tactic =>
  `(tactic| repeat' (first | ite_step $h:ident | unwind_step $h:ident $(ls.getElems)*))

open Lean Elab Tactic Meta in
/-- Record what `f` concludes from each recorded step `hv : … = Result.ok …` it applies to. -/
elab "steps_with " f:term : tactic => withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let some (_, _, r) := (← instantiateMVars ld.type).eq? | continue
    unless r.consumeMData.isAppOf ``Aeneas.Std.Result.ok do continue
    let hv ← Term.exprToSyntax ld.toExpr
    let saved ← saveState
    try evalTactic (← `(tactic| have := $f $hv)) catch _ => saved.restore

theorem arenaLen_le_of_extends {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (ha : InMemoryArenaWF a)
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
      store := h.terms.store
      decodes := h.terms.decodes
      cells := fun e p raw hp hr =>
        { h.terms.cells e p raw hp hr with
          poly := fun hf => RawTerm.LevelsOK.mono (fun _ hl => hl.mono hx) raw
            ((h.terms.cells e p raw hp hr).poly hf) }
      levelsIn := fun e n hn => by
        have hle := arenaLen_le_of_extends h.terms.levelsWF hw hx
        have := h.terms.levelsIn e n hn
        cases n <;> simp only [NodeLevelsOK] at this ⊢
        · omega
        · exact fun l hl => by have := this l hl; omega
      tailBase := h.terms.tailBase
      freeBounds := h.terms.freeBounds }
  freeNames := h.freeNames
  abstracts := h.abstracts
  substs := h.substs
  blocks := h.blocks
  values := h.values

/-! ### `subst_levels` -/

theorem universe_args_slice {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (h : expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok sl) : sl.val = UniverseArgs.toList us := by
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
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- `instantiate_levels::subst_levels` loop (`term.rs:367-369`): each level is substituted. -/
theorem subst_levels_loop_ok (ps us : Slice U32) (vals : List Lvl) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (out : alloc.vec.Vec U32)
      (res : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = Result.ok res →
      LevelArenaWF t.u.levels → List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals →
      (∀ l ∈ iter.slice.val.drop iter.i, l.val < arenaLen t.u.levels) →
      res.1 = { t with u := res.1.u } ∧ LevelArenaWF res.1.u.levels ∧
        ArenaExtends t.u.levels res.1.u.levels ∧
        ∃ outs, res.2.val = out.val ++ outs ∧
          List.Forall₂ (LevelMapped (arenaCell res.1.u.levels) ps.val us.val vals)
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
      refine .cons ⟨⟨lv, hlv.mono (fun _ _ h => hx1.trans hx2 _ _ h), hres.mono (fun _ _ h => hx2 _ _ h)⟩,
        (levelInst_subst hw hx1 hl0 (forall2_lvlEval_lt hw.mem hvals) hsu).mono (fun _ _ h => hx2 _ _ h)⟩ ?_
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
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok (ua, t1))
    (hw : LevelArenaWF t.u.levels) (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hin : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels) :
    t1 = { t with u := t1.u } ∧ LevelArenaWF t1.u.levels ∧ ArenaExtends t.u.levels t1.u.levels ∧
      List.Forall₂ (LevelMapped (arenaCell t1.u.levels) ps.val us.val vals) ls.val (UniverseArgs.toList ua) := by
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

theorem raw_levels_in {nodes : Nat → Option expr_ast.Node} {P : U32 → Prop}
    (hin : ∀ e n, nodes e = some n → NodeLevelsOK P n) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → raw.LevelsOK P := by
  intro e raw h
  induction h with
  | bound _ => trivial
  | free _ => trivial
  | sort hc => exact hin _ _ hc
  | const hc => exact hin _ _ hc
  | app _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lam _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | pi _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ ih => exact ih
  | natLit _ => trivial
  | strLit _ => trivial

/-! ### The recursion `go` -/

/-- `t'` extends the node and level arenas of `t` and keeps its instantiation memo. -/
def InstGrow (t t' : term.Terms) : Prop :=
  TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels ∧
    t'.instantiated = t.instantiated ∧ t'.instance_params = t.instance_params ∧
    t'.instance_levels = t.instance_levels

theorem InstGrow.refl (t : term.Terms) : InstGrow t t :=
  ⟨TermArenasExtend.refl _, ArenaExtends.refl _, rfl, rfl, rfl⟩

theorem InstGrow.trans {a b c : term.Terms} (h1 : InstGrow a b) (h2 : InstGrow b c) : InstGrow a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem CacheInst.mono {t t' : term.Terms} {ps us : List U32} {vals : List Lvl} {c : InstMap}
    (h : CacheInst t ps us vals c) (hn : TermArenasExtend t.scope t'.scope)
    (hl : ArenaExtends t.u.levels t'.u.levels) : CacheInst t' ps us vals c := fun e r hlk => by
  obtain ⟨raw, raw', h1, h2, h3⟩ := h e r hlk
  exact ⟨raw, raw', h1.mono hn.cells, h2.mono hn.cells,
    h3.mono (fun _ _ hs => hs.mono (fun i x hx => hl i x hx))⟩

private theorem inst_get {cache : InstMap} {e : U32} {o : Option U32}
    (h : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 cache e = Result.ok o) :
    o = cache.contents.lookup e := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩] at h
  simp only [bind_ok] at h
  rw [← Result.ok_injective h]
  rfl

theorem CacheInst.insert {t : term.Terms} {ps us : List U32} {vals : List Lvl} {c c' : InstMap}
    {e r : U32} {old : Option U32} {raw raw' : RawTerm} (h : CacheInst t ps us vals c)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher c e r = Result.ok (old, c'))
    (he : RawTermDenotes (termCell t.scope) e raw)
    (hr : RawTermDenotes (termCell t.scope) r raw')
    (hm : RawLvlMap (LevelMapped (arenaCell t.u.levels) ps us vals) raw raw') : CacheInst t ps us vals c' := by
  intro e' r' hl
  unfold std.collections.hash.map.HashMap.insert at hins
  rw [KernelModel.search_identity _ Leap.Refinement.Models.eqSpec_u32] at hins
  simp only [bind_ok] at hins
  obtain ⟨m2, hm2, hins⟩ := bind_eq_ok hins
  cases Result.ok_injective hins
  have hcont : c'.contents = c.contents.put e r := by
    unfold KernelModel.withContents at hm2
    split at hm2
    · split at hm2
      · cases Result.ok_injective hm2; rfl
      · simp at hm2
    · rename_i p hp
      have hpk : p.1 = e := by
        have := List.find?_some hp
        simpa using this
      split at hm2
      · cases Result.ok_injective hm2; simp only [hpk]
      · simp at hm2
  rw [hcont] at hl
  by_cases hk : e' = e
  · subst hk
    rw [KernelModel.FiniteMap.lookup_put_same] at hl
    cases hl
    exact ⟨raw, raw', he, hr, hm⟩
  · rw [KernelModel.FiniteMap.lookup_put_other _ _ _ _ hk] at hl
    exact h e' r' hl

private theorem terms_node_shape {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.node t n = Result.ok (i, t')) : t' = { t with scope := t'.scope } := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- `instantiate_levels::go` (`term.rs:325-359`): substitutes the levels of `e`, keeping the term
store invariant and the memo. -/
theorem inst_go_ok (ps us : Slice U32) (vals : List Lvl) :
    ∀ (t : term.Terms) (e : U32) (cache : InstMap) (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels →
      List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals → CacheInst t ps.val us.val vals cache →
      InstGrow t out.2.1 ∧ StoreOK out.2.1.u.levels out.2.1.scope ∧ LevelArenaWF out.2.1.u.levels ∧
        CacheInst out.2.1 ps.val us.val vals out.2.2 ∧
        ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
          RawTermDenotes (termCell out.2.1.scope) out.1 raw' ∧
          RawLvlMap (LevelMapped (arenaCell out.2.1.u.levels) ps.val us.val vals) raw raw' := by
  sorry

/-! ### Identity substitutions -/

theorem substOf_params {ps : List U32} {vals : List Lvl}
    (h : List.Forall₂ (fun p v => v = Lvl.param p) ps vals) (φ : Assign) : substOf ps vals φ = φ := by
  funext q
  unfold substOf
  induction h with
  | nil => rfl
  | @cons p v ps vals hv _ ih =>
    simp only [List.zip_cons_cons, List.find?_cons]
    by_cases hpq : p = q
    · subst hpq; subst hv; simp [Lvl.param]
    · have : (p == q) = false := by simpa using hpq
      simp only [this]
      exact ih

theorem substOf_nil (vals : List Lvl) (φ : Assign) : substOf ([] : List _) vals φ = φ := by
  funext q; rfl

/-- In a store whose level arena is well formed, every term decodes with decodable levels. -/
theorem raw_levels_eval {t : term.Terms} (hok : StoreOK t.u.levels t.scope)
    (hw : LevelArenaWF t.u.levels) {e : U32} {raw : RawTerm}
    (hraw : RawTermDenotes (termCell t.scope) e raw) :
    raw.LevelsOK (fun l => ∃ lv, LvlEval (arenaCell t.u.levels) l lv) :=
  RawTerm.LevelsOK.mono (fun l hl => lvlEval_exists hw _ l rfl hl) raw
    (raw_levels_in (fun e n hn => hok.terms.levelsIn e n hn) hraw)

private theorem slice_eq_u32 {a b : Slice U32} {r : Bool}
    (h : StdModel.sliceEq core.cmp.PartialEqU32 a b = Result.ok r) : r = true ↔ a.val = b.val := by
  unfold StdModel.sliceEq at h
  split at h
  · rename_i hlen
    have key : ∀ (xs ys : List U32), xs.length = ys.length →
        ∀ r, List.allM (fun (p : U32 × U32) => core.cmp.PartialEqU32.eq p.1 p.2) (xs.zip ys) = Result.ok r →
          (r = true ↔ xs = ys) := by
      intro xs
      induction xs with
      | nil => intro ys hl r hr; cases ys <;> simp at hl; cases Result.ok_injective hr; simp
      | cons x xs ih =>
        intro ys hl r hr
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.zip_cons_cons, List.allM_cons] at hr
          obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
          have hbv : b = decide (x = y) := by
            simp [liftFun2, core.cmp.impls.PartialEqU32.eq] at hb
            exact hb.symm
          subst hbv
          by_cases hxy : x = y
          · simp only [hxy, decide_true, ↓reduceIte] at hr
            rw [ih ys (by simpa using hl) r hr]
            simp [hxy]
          · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hr
            cases Result.ok_injective hr
            simp [hxy]
    exact key _ _ hlen r h
  · rename_i hlen
    cases Result.ok_injective h
    exact ⟨fun h' => (by cases h'), fun he => absurd (congrArg List.length he) hlen⟩

theorem vec_ne_u32 {v : alloc.vec.Vec U32} {sl : Slice U32} {b : Bool}
    (h : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne alloc.alloc.Global core.cmp.PartialEqU32 v sl
      = Result.ok b) : b = true ↔ v.val ≠ sl.val := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne at h
  obtain ⟨eq, heq, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have := slice_eq_u32 heq
  have hs : v.slice.val = v.val := rfl
  rw [hs] at this
  cases eq with
  | true => have h1 := this.mp rfl; simp [h1]
  | false =>
    have h1 : ¬ v.val = sl.val := fun he => by have := this.mpr he; cases this
    simp [h1]

private theorem slice_index_eq' {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

theorem identity_loop_ok (params args : Slice U32) :
    ∀ (source : verified_arena.Arena level_ast.Univ) (i : Usize),
      verified_level_subst.identity_loop params args source i = Result.ok (.inr ()) →
      InMemoryArenaWF source →
      ∀ k, i.val ≤ k → k < params.val.length → ∃ (hk : k < args.val.length),
        ∃ (hp : k < params.val.length),
          arenaCell source (args.val[k]'hk).val = some (.Param (params.val[k]'hp)) := by
  partial_induct verified_level_subst.identity_loop
  intro loop ih source i h hw k hik hk
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    simp only [hi2, lift, bind_ok] at h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
    have hget2 := slice_index_eq' hi2
    have hilt : i.val < args.val.length := (List.getElem?_eq_some_iff.mp hget2).1
    cases sm with
    | inl _ => cases Result.ok_injective h
    | inr p =>
      obtain ⟨a, i5⟩ := p
      split at hsm
      · cases Result.ok_injective hsm
      · obtain ⟨u, hu, hsm⟩ := bind_eq_ok hsm
        obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
        have hcell := arena_get hu hw
        rw [cast_usize_val] at hcell
        cases u with
        | Param nm =>
          obtain ⟨i6, hi6, hs1⟩ := bind_eq_ok hs1
          have hget6 := slice_index_eq' hi6
          split at hs1
          · cases Result.ok_injective hs1; cases Result.ok_injective hsm
          · rename_i heq
            have hnm : nm = i6 := UScalar.eq_of_val_eq (by simpa using heq)
            cases Result.ok_injective hs1
            have hsm' := Result.ok_injective hsm
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hsm'
            obtain ⟨rfl, rfl⟩ := hsm'
            have hv7 := usize_wrapping_succ_val i hilt
              args.property
            by_cases hki : k = i.val
            · subst hki
              have hplt : i.val < params.val.length := (List.getElem?_eq_some_iff.mp hget6).1
              refine ⟨hilt, hplt, ?_⟩
              rw [List.getElem?_eq_getElem hilt] at hget2
              rw [List.getElem?_eq_getElem hplt] at hget6
              rw [Option.some.inj hget2, hcell, Option.some.inj hget6, hnm]
            · exact ih source _ h hw k (by omega) hk
        | _ => cases Result.ok_injective hs1; cases Result.ok_injective hsm
  · rename_i hge
    have : ¬ i.val < params.val.length := by simpa [Slice.len] using hge
    omega

theorem identity_ok {source : verified_arena.Arena level_ast.Univ} {params args : Slice U32}
    (hw : InMemoryArenaWF source) (h : verified_level_subst.identity source params args = Result.ok true) :
    params.val.length = args.val.length ∧
      ∀ k (hk : k < args.val.length) (hp : k < params.val.length),
        arenaCell source (args.val[k]'hk).val = some (.Param (params.val[k]'hp)) := by
  unfold verified_level_subst.identity at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  · rename_i hne
    have hlen : params.val.length = args.val.length := by simpa using hne
    obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
    cases sm with
    | inl _ => cases Result.ok_injective h
    | inr u =>
      cases u
      refine ⟨hlen, fun k hk hp => ?_⟩
      obtain ⟨_, _, hc⟩ := identity_loop_ok params args source 0#usize hsm hw k (Nat.zero_le _) hp
      exact hc

/-- `verified_level_subst::identity_loop` on arguments that are the `Param` levels of the parameters
answers that the substitution is the identity. -/
theorem identity_loop_cells (params args : Slice U32) :
    ∀ (source : verified_arena.Arena level_ast.Univ) (i : Usize) r,
      verified_level_subst.identity_loop params args source i = Result.ok r → InMemoryArenaWF source →
      (∀ k, i.val ≤ k → ∀ hk : k < params.val.length, ∃ hka : k < args.val.length,
        arenaCell source (args.val[k]'hka).val = some (.Param (params.val[k]'hk))) →
      r = .inr () := by
  partial_induct verified_level_subst.identity_loop
  intro loop ih source i r h hw hcell
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : i.val < params.val.length := by simpa [Slice.len] using hlt
    obtain ⟨hka, hc⟩ := hcell i.val le_rfl hlt'
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hget2 := slice_index_eq' hi2
    rw [List.getElem?_eq_getElem hka] at hget2
    cases Option.some.inj hget2
    simp only [hi2, lift, bind_ok] at h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hlen := arena_len_spec hw hi4
    obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
    have hsm' : ∃ i7 : Usize, sm = .inr (source, i7) ∧ i7.val = i.val + 1 := by
      split at hsm
      · rename_i hge
        exfalso
        have h1 := arenaCell_some_lt hw hc
        have h2 : (UScalar.cast .Usize (args.val[i.val]'hka)).val ≥ i4.val := hge
        rw [cast_usize_val] at h2
        omega
      · obtain ⟨u, hu, hsm⟩ := bind_eq_ok hsm
        have hcu := arena_get hu hw
        rw [cast_usize_val, hc] at hcu
        cases hcu
        obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
        obtain ⟨i6, hi6, hs1⟩ := bind_eq_ok hs1
        have hget6 := slice_index_eq' hi6
        rw [List.getElem?_eq_getElem hlt'] at hget6
        cases Option.some.inj hget6
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hsm
        exact ⟨_, rfl, usize_wrapping_succ_val i hlt'
          params.property⟩
    obtain ⟨i7, rfl, hv7⟩ := hsm'
    simp only at h
    exact ih source i7 r h hw (fun k hk hlt => hcell k (by omega) hlt)
  · exact (Result.ok_injective h).symm

theorem identity_cells {source : verified_arena.Arena level_ast.Univ} {params args : Slice U32} {b : Bool}
    (hw : InMemoryArenaWF source) (h : verified_level_subst.identity source params args = Result.ok b)
    (hc : List.Forall₂ (fun l p => arenaCell source l.val = some (.Param p)) args.val params.val) : b = true := by
  have hlen : args.val.length = params.val.length := hc.length_eq
  unfold verified_level_subst.identity at h
  dsimp only at h
  split at h
  · rename_i hne
    have heq : Slice.len params = Slice.len args := UScalar.eq_of_val_eq (by simpa [Slice.len] using hlen.symm)
    simp [heq] at hne
  · obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
    have := identity_loop_cells params args source 0#usize sm hsm hw (fun k _ hk => by
      have hka : k < args.val.length := by omega
      exact ⟨hka, by simpa using (List.forall₂_iff_get.mp hc).2 k hka (by omega)⟩)
    subst this
    exact (Result.ok_injective h).symm

/-- `Terms::instantiate_levels` (`term.rs:324-390`) at the `Param` levels of the parameters returns its
term unchanged. -/
theorem instantiate_levels_identity {t t' : term.Terms} {e r : U32} {ps us : Slice U32}
    (hw : LevelArenaWF t.u.levels)
    (hc : List.Forall₂ (fun l p => arenaCell t.u.levels l.val = some (.Param p)) us.val ps.val)
    (h : term.Terms.instantiate_levels t e ps us = Result.ok (r, t')) : r = e ∧ t' = t := by
  unfold term.Terms.instantiate_levels at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  · obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨m, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      have hb1t := identity_cells hw.mem hb1 hc
      subst hb1t
      simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact ⟨rfl, rfl⟩
    · cases Result.ok_injective h
      exact ⟨rfl, rfl⟩

theorem params_of_identity {levels : Nat → Option level_ast.Univ} {ps us : List U32}
    {vals : List Lvl} (hlen : ps.length = us.length)
    (hcell : ∀ k (hk : k < us.length) (hp : k < ps.length), levels (us[k]'hk).val = some (.Param (ps[k]'hp)))
    (hvals : List.Forall₂ (LvlEval levels) us vals) :
    List.Forall₂ (fun p v => v = Lvl.param p) ps vals := by
  induction hvals generalizing ps with
  | nil => cases ps with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | @cons u v us vs hu _ ih =>
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      refine .cons ?_ (ih (by simpa using hlen) (fun k hk hp => hcell (k + 1) (by simpa using hk) (by simpa using hp)))
      have h0 := hcell 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      cases hu with
      | param hc => rw [h0] at hc; cases hc; rfl
      | zero hc | succ hc _ | max hc _ _ | imax hc _ _ => rw [h0] at hc; cases hc

/-! ### `instantiate_levels` -/

theorem forall2_lvl_functional {levels : Nat → Option level_ast.Univ} :
    ∀ {us : List U32} {xs ys : List Lvl}, List.Forall₂ (LvlEval levels) us xs →
      List.Forall₂ (LvlEval levels) us ys → xs = ys
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [LvlEval.functional h1 h2, forall2_lvl_functional t1 t2]

private theorem extend_val {v v' : alloc.vec.Vec U32} {sl : Slice U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v sl = Result.ok v') : v'.val = v.val ++ sl.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    have := List.clone_spec (clone := core.clone.CloneU32.clone) (l := sl.val) (fun _ _ => rfl)
    rw [hs', WP.spec_ok] at this
    cases Result.ok_injective h
    simp only [this.1]
    exact alloc.vec.Vec.from_val _ _
  · simp at h

private theorem cache_empty (t : term.Terms) (ps us : List U32) (vals : List Lvl) {c : InstMap}
    (h : c.contents = KernelModel.FiniteMap.empty) : CacheInst t ps us vals c := fun e r hl => by
  rw [h] at hl
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

/-- A cell `Storage::polymorphic_at` reads as not polymorphic mentions only closed levels. -/
theorem polymorphic_at_closed {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hok : TermStoreOK L s) {e : U32} {b : Bool}
    (h : scope_backend.Storage.polymorphic_at s e = Result.ok b) (hb : ¬ b = true) {raw : RawTerm}
    (hr : RawTermDenotes (termCell s) e raw) : raw.LevelsOK (LevelClosedA (arenaCell L)) := by
  unfold scope_backend.Storage.polymorphic_at at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell s.packed e.val = some p := by
    have := arenaCell_of_index (α := scope_backend.PackedNode) hp
    rwa [cast_usize_val] at this
  rw [polymorphic_eq] at h
  have hpb := Result.ok_injective h
  subst hpb
  exact (hok.cells e p raw hcell hr).poly (by by_contra hne; exact hb (bne_iff_ne.mpr hne))

/-- `Terms::instantiate_levels` (`term.rs:324-390`): substitutes the parameters `ps` by the levels
`us` in every level of `e`, keeping the term store invariant and the instantiation memo. Each level
handle is replaced by a handle of the substituted level, semantically and as a reading over parameter
lists (`LevelMapped`). -/
theorem instantiate_levels_ok {t t' : term.Terms} {e r : U32} {ps us : Slice U32} {vals : List Lvl}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals) (hinst : InstOK t)
    (h : term.Terms.instantiate_levels t e ps us = Result.ok (r, t')) :
    TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels ∧
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
        RawTermDenotes (termCell t'.scope) r raw' ∧
        RawLvlMap (LevelMapped (arenaCell t'.u.levels) ps.val us.val vals) raw raw' := by
  have hid_refl : ∀ (hid : ∀ φ, substOf ps.val vals φ = φ)
      (hcell : ∀ i : Fin ps.val.length, ∃ hi : i.val < us.val.length,
        arenaCell t.u.levels (us.val[i.val]'hi).val = some (.Param ps.val[i])),
      TermArenasExtend t.scope t.scope ∧ ArenaExtends t.u.levels t.u.levels ∧
      StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
        RawTermDenotes (termCell t.scope) e raw' ∧
        RawLvlMap (LevelMapped (arenaCell t.u.levels) ps.val us.val vals) raw raw' := fun hid hcell =>
    ⟨TermArenasExtend.refl _, ArenaExtends.refl _, hok, hw, hinst, fun raw hraw =>
      ⟨raw, hraw, RawLvlMap.refl_of (fun l hl => ⟨levelSubst_id hid hl.1.choose_spec,
          levelInst_refl hw hl.2 (forall2_lvlEval_lt hw.mem hvals) hcell⟩) raw
        (RawTerm.LevelsOK.and raw (raw_levels_eval hok hw hraw)
          (raw_levels_in (fun e n hn => hok.terms.levelsIn e n hn) hraw))⟩⟩
  unfold term.Terms.instantiate_levels at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · rename_i hemp
    cases Result.ok_injective h
    have hnil : ps.val = [] := by simpa [Slice.length] using hemp
    exact hid_refl (fun φ => by rw [hnil]; exact substOf_nil vals φ)
      (fun i => absurd (lt_of_lt_of_eq i.isLt (congrArg List.length hnil)) (by simp))
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      split at h
      · rename_i hb1t
        cases Result.ok_injective h
        obtain ⟨hlen, hcell⟩ := identity_ok hw.mem (hb1t ▸ hb1)
        exact hid_refl (substOf_params (params_of_identity hlen hcell hvals))
          (fun i => ⟨by rw [← hlen]; exact i.isLt, hcell i.val _ i.isLt⟩)
      · obtain ⟨⟨cache, hm0⟩, htake, h⟩ := bind_eq_ok h
        unfold core.mem.take at htake
        obtain ⟨hm1, hdef, htake⟩ := bind_eq_ok htake
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
        obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
        -- The fresh-cache branch, shared by both "instance changed" cases.
        have fresh : ∀ (c1 : InstMap) (v1 v3 : alloc.vec.Vec U32) (out : U32 × term.Terms × InstMap),
            c1.contents = KernelModel.FiniteMap.empty → v1.val = ps.val → v3.val = us.val →
            term.Terms.instantiate_levels.go
              { t with instantiated := hm1, instance_params := v1, instance_levels := v3 } e ps us c1
              = Result.ok out →
            TermArenasExtend t.scope { out.2.1 with instantiated := out.2.2 }.scope ∧
            ArenaExtends t.u.levels { out.2.1 with instantiated := out.2.2 }.u.levels ∧
            StoreOK { out.2.1 with instantiated := out.2.2 }.u.levels
              { out.2.1 with instantiated := out.2.2 }.scope ∧
            LevelArenaWF { out.2.1 with instantiated := out.2.2 }.u.levels ∧
            InstOK { out.2.1 with instantiated := out.2.2 } ∧
            ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
              RawTermDenotes (termCell { out.2.1 with instantiated := out.2.2 }.scope) out.1 raw' ∧
              RawLvlMap (LevelMapped (arenaCell { out.2.1 with instantiated := out.2.2 }.u.levels)
                ps.val us.val vals) raw raw' := by
          intro c1 v1 v3 out hc1 hv1 hv3 hgo
          obtain ⟨hg, hok', hw', hc', hr'⟩ := inst_go_ok ps us vals _ e c1 out hgo hok hw hvals
            (cache_empty _ _ _ _ hc1)
          have hlev : out.2.1.instance_levels.val = us.val := by rw [hg.2.2.2.2]; exact hv3
          have hpar : out.2.1.instance_params.val = ps.val := by rw [hg.2.2.2.1]; exact hv1
          refine ⟨hg.1, hg.2.1, hok', hw', ⟨vals, ?_, ?_⟩, hr'⟩
          · change List.Forall₂ _ out.2.1.instance_levels.val vals
            rw [hlev]
            exact hvals.imp (fun _ _ h => h.mono (fun i x hx => hg.2.1 i x hx))
          · change CacheInst out.2.1 out.2.1.instance_params.val out.2.1.instance_levels.val vals out.2.2
            rw [hpar, hlev]
            exact hc'
        split at h
        · rename_i hb2t
          obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
          obtain ⟨v, hv, h⟩ := bind_eq_ok h
          obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
          obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
          obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
          obtain ⟨⟨res, self1, cache2⟩, hgo, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          unfold std.collections.hash.map.HashMap.clear at hc1
          unfold alloc.vec.Vec.clear at hv hv2
          cases Result.ok_injective hc1; cases Result.ok_injective hv; cases Result.ok_injective hv2
          exact fresh _ v1 v3 _ (by rfl) (by rw [extend_val hv1]; rfl) (by rw [extend_val hv3]; rfl) hgo
        · rename_i hb2f
          obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
            obtain ⟨v, hv, h⟩ := bind_eq_ok h
            obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
            obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
            obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
            obtain ⟨⟨res, self1, cache2⟩, hgo, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            unfold std.collections.hash.map.HashMap.clear at hc1
            unfold alloc.vec.Vec.clear at hv hv2
            cases Result.ok_injective hc1; cases Result.ok_injective hv; cases Result.ok_injective hv2
            exact fresh _ v1 v3 _ (by rfl) (by rw [extend_val hv1]; rfl) (by rw [extend_val hv3]; rfl) hgo
          · rename_i hb3f
            obtain ⟨⟨res, self1, cache1⟩, hgo, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            have hpar : t.instance_params.val = ps.val := by
              have := (vec_ne_u32 hb2).not.mp hb2f; simpa using this
            have hlev : t.instance_levels.val = us.val := by
              have := (vec_ne_u32 hb3).not.mp hb3f; simpa using this
            have hc0 : CacheInst { t with instantiated := hm1 } ps.val us.val vals t.instantiated := by
              obtain ⟨vals0, hv0, this⟩ := hinst
              have heq : vals0 = vals := forall2_lvl_functional (by rw [hlev] at hv0; exact hv0) hvals
              subst heq
              rw [hpar, hlev] at this
              exact this
            obtain ⟨hg, hok', hw', hc', hr'⟩ :=
              inst_go_ok ps us vals _ e t.instantiated _ hgo hok hw hvals hc0
            refine ⟨hg.1, hg.2.1, hok', hw', ⟨vals, ?_, ?_⟩, hr'⟩
            · change List.Forall₂ _ self1.instance_levels.val vals
              rw [hg.2.2.2.2]
              change List.Forall₂ _ t.instance_levels.val vals
              rw [hlev]
              exact hvals.imp (fun _ _ h => h.mono (fun i x hx => hg.2.1 i x hx))
            · change CacheInst self1 self1.instance_params.val self1.instance_levels.val vals cache1
              rw [hg.2.2.2.1, hg.2.2.2.2]
              change CacheInst self1 t.instance_params.val t.instance_levels.val vals cache1
              rw [hpar, hlev]
              exact hc'
    · rename_i hp
      cases Result.ok_injective h
      exact ⟨TermArenasExtend.refl _, ArenaExtends.refl _, hok, hw, hinst, fun raw hraw =>
        ⟨raw, hraw, RawLvlMap.refl_of (fun l hl => ⟨levelSubst_closed hl.1,
            levelInst_closed hw hl.2 (forall2_lvlEval_lt hw.mem hvals) hl.1⟩) raw
          (RawTerm.LevelsOK.and raw (polymorphic_at_closed hok.terms hm hp hraw)
            (raw_levels_in (fun e n hn => hok.terms.levelsIn e n hn) hraw))⟩⟩


/-! ### Scope-only term operations keep the instantiation memo -/

/-- `t'` only replaces the term storage of `t`. -/
def ScopeOnly (t t' : term.Terms) : Prop := t' = { t with scope := t'.scope }

theorem ScopeOnly.refl (t : term.Terms) : ScopeOnly t t := rfl

theorem ScopeOnly.trans {a b c : term.Terms} (h1 : ScopeOnly a b) (h2 : ScopeOnly b c) :
    ScopeOnly a c := by
  unfold ScopeOnly at *
  rw [h2]; conv_lhs => rw [h1]

theorem ScopeOnly.u {t t' : term.Terms} (h : ScopeOnly t t') : t'.u = t.u := by rw [h]

theorem InstOK.scope_grow {t t' : term.Terms} (h : InstOK t) (hs : ScopeOnly t t')
    (hx : TermArenasExtend t.scope t'.scope) : InstOK t' := by
  rw [hs]
  obtain ⟨vals, hv, hc⟩ := h
  exact ⟨vals, hv, hc.mono hx (ArenaExtends.refl _)⟩

/-- Adding levels keeps the instantiation memo. -/
theorem InstOK.level_grow {t : term.Terms} {u : term.Universes} (h : InstOK t)
    (hx : ArenaExtends t.u.levels u.levels) : InstOK { t with u := u } := by
  obtain ⟨vals, hv, hc⟩ := h
  exact ⟨vals, hv.imp (fun _ _ h => h.mono (fun i x hc => hx i x hc)), hc.mono (TermArenasExtend.refl _) hx⟩

theorem terms_node_scope {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.node t n = Result.ok (i, t')) : ScopeOnly t t' := terms_node_shape h

private theorem terms_node_scope' {t : term.Terms} {n : expr_ast.Node} {r : U32 × term.Terms}
    (h : term.Terms.node t n = Result.ok r) : ScopeOnly t r.2 := terms_node_shape (i := r.1) h

theorem abstract_range_go_scope (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = Result.ok out → ScopeOnly t out.2.1 := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  wind_using h [terms_node_scope']
  all_goals steps_with (ih _ _ _ _ _)
  all_goals
    subst_pairs
    cases Result.ok_injective h
    repeat (first | exact ScopeOnly.refl _ | refine ScopeOnly.trans ?_ ‹ScopeOnly _ _›)

theorem abstract_range_scope {t t' : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t e lo hi = Result.ok (r, t')) : ScopeOnly t t' := by
  unfold term.Terms.abstract_range at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, t1, c⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact abstract_range_go_scope _ _ _ _ _ _ hgo

theorem abstract_free_scope {t t' : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t e var depth = Result.ok (r, t')) : ScopeOnly t t' := by
  unfold term.Terms.abstract_free at h
  obtain ⟨s, _, h⟩ := bind_eq_ok h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ScopeOnly.refl t
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, t1⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, s⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (terms_node_scope hnode).trans rfl

theorem apps_loop_scope :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (f : U32) (out : U32 × term.Terms),
      term.Terms.apps_loop iter t f = Result.ok out → ScopeOnly t out.2 := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out h
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact ScopeOnly.refl t
  | some a =>
    obtain ⟨⟨f1, t1⟩, happ, h⟩ := bind_eq_ok h
    unfold term.Terms.app at happ
    exact (terms_node_scope happ).trans (ih _ _ _ _ h)

theorem apps_scope {t t' : term.Terms} {f i : U32} {args : Slice U32}
    (h : term.Terms.apps t f args = Result.ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact apps_loop_scope _ _ _ _ h

/-- `Terms::level` interns one level node, keeping the store invariant and the instantiation memo. -/
theorem terms_level_ok {t t' : term.Terms} {n : level_ast.Univ} {r : U32}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.level t n = Result.ok (r, t')) :
    t' = { t with u := t'.u } ∧ StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.u.levels t'.u.levels ∧ arenaCell t'.u.levels r.val = some n := by
  unfold term.Terms.level at h
  obtain ⟨⟨i, u⟩, hu, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨hw', hx, hc⟩ := universes_level_spec hw hu
  exact ⟨rfl, hok.mono_levels hx hw'.mem, hw', hinst.level_grow hx, hx, hc⟩

/-- `t'` is `t` after interning a sequence of levels. -/
inductive LevelSteps (t : term.Terms) : term.Terms → Prop where
  | refl : LevelSteps t t
  | step {t1 t2 : term.Terms} {n : level_ast.Univ} {r : U32} :
      LevelSteps t t1 → term.Terms.level t1 n = Result.ok (r, t2) → LevelSteps t t2

theorem LevelSteps.trans {a b c : term.Terms} (h1 : LevelSteps a b) (h2 : LevelSteps b c) : LevelSteps a c := by
  induction h2 with
  | refl => exact h1
  | step _ hl ih => exact .step ih hl

/-- Interning levels keeps the term scope and the store invariants, and only extends the levels. -/
theorem LevelSteps.ok {t t' : term.Terms} (h : LevelSteps t t') (hok : StoreOK t.u.levels t.scope)
    (hw : LevelArenaWF t.u.levels) (hinst : InstOK t) :
    t'.scope = t.scope ∧ StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.u.levels t'.u.levels := by
  induction h with
  | refl => exact ⟨rfl, hok, hw, hinst, ArenaExtends.refl _⟩
  | step _ hl ih =>
    obtain ⟨hs, hok1, hw1, hi1, hx1⟩ := ih
    obtain ⟨ht2, hok2, hw2, hi2, hx2, -⟩ := terms_level_ok hok1 hw1 hi1 hl
    exact ⟨by rw [ht2]; exact hs, hok2, hw2, hi2, hx1.trans hx2⟩

#print axioms instantiate_levels_ok

end Layered.Check
