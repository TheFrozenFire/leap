import Layered.Check.WorldMeta
import Layered.Terms.AbstractRange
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
  substs := h.substs
  blocks := h.blocks
  values := h.values

/-! ### `subst_levels` -/

theorem universe_args_slice {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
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

/-! ### The recursion `go` -/

/-- The memo map of `instantiate_levels`. -/
abbrev InstMap := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- Each memo entry substitutes the levels of its key's term. -/
def CacheInst (t : term.Terms) (ps : List U32) (vals : List Lvl) (cache : InstMap) : Prop :=
  ∀ e r, cache.contents.lookup e = some r → ∃ raw raw',
    RawTermDenotes (arenaCell t.scope.nodes) e raw ∧ RawTermDenotes (arenaCell t.scope.nodes) r raw' ∧
    RawLvlMap (LevelSubst (arenaCell t.u.levels) ps vals) raw raw'

/-- `t'` extends the node and level arenas of `t` and keeps its instantiation memo. -/
def InstGrow (t t' : term.Terms) : Prop :=
  ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.u.levels t'.u.levels ∧
    t'.instantiated = t.instantiated ∧ t'.instance_params = t.instance_params ∧
    t'.instance_levels = t.instance_levels

theorem InstGrow.refl (t : term.Terms) : InstGrow t t :=
  ⟨ArenaExtends.refl _, ArenaExtends.refl _, rfl, rfl, rfl⟩

theorem InstGrow.trans {a b c : term.Terms} (h1 : InstGrow a b) (h2 : InstGrow b c) : InstGrow a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem CacheInst.mono {t t' : term.Terms} {ps : List U32} {vals : List Lvl} {c : InstMap}
    (h : CacheInst t ps vals c) (hn : ArenaExtends t.scope.nodes t'.scope.nodes)
    (hl : ArenaExtends t.u.levels t'.u.levels) : CacheInst t' ps vals c := fun e r hlk => by
  obtain ⟨raw, raw', h1, h2, h3⟩ := h e r hlk
  exact ⟨raw, raw', h1.mono hn, h2.mono hn, h3.mono (fun _ _ hs => hs.mono (fun i x hx => hl i x hx))⟩

private theorem inst_get {cache : InstMap} {e : U32} {o : Option U32}
    (h : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 cache e = ok o) :
    o = cache.contents.lookup e := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩] at h
  simp only [bind_ok] at h
  rw [← Result.ok_injective h]
  rfl

theorem CacheInst.insert {t : term.Terms} {ps : List U32} {vals : List Lvl} {c c' : InstMap}
    {e r : U32} {old : Option U32} {raw raw' : RawTerm} (h : CacheInst t ps vals c)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher c e r = ok (old, c'))
    (he : RawTermDenotes (arenaCell t.scope.nodes) e raw)
    (hr : RawTermDenotes (arenaCell t.scope.nodes) r raw')
    (hm : RawLvlMap (LevelSubst (arenaCell t.u.levels) ps vals) raw raw') : CacheInst t ps vals c' := by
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
    (h : term.Terms.node t n = ok (i, t')) : t' = { t with scope := t'.scope } := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- `instantiate_levels::go` (`term.rs:325-359`): substitutes the levels of `e`, keeping the term
store invariant and the memo. -/
theorem inst_go_ok (ps us : Slice U32) (vals : List Lvl) :
    ∀ (t : term.Terms) (e : U32) (cache : InstMap) (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = ok out →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels →
      List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals → CacheInst t ps.val vals cache →
      InstGrow t out.2.1 ∧ StoreOK out.2.1.u.levels out.2.1.scope ∧ LevelArenaWF out.2.1.u.levels ∧
        CacheInst out.2.1 ps.val vals out.2.2 ∧
        ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw → ∃ raw',
          RawTermDenotes (arenaCell out.2.1.scope.nodes) out.1 raw' ∧
          RawLvlMap (LevelSubst (arenaCell out.2.1.u.levels) ps.val vals) raw raw' := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h hok hw hvals hc
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hmc := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hmc
  split at h
  · obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have ho' := inst_get ho
    cases o with
    | some r =>
      cases Result.ok_injective h
      refine ⟨InstGrow.refl t, hok, hw, hc, fun raw hraw => ?_⟩
      obtain ⟨raw0, raw0', h1, h2, h3⟩ := hc e r ho'.symm
      rw [hraw.functional h1]
      exact ⟨raw0', h2, h3⟩
    | none =>
      obtain ⟨n, hn, h⟩ := bind_eq_ok h
      have hcell := arena_index_cell hok.terms.nodesWF hn
      rw [cast_usize_val] at hcell
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      rw [node_clone] at hn1
      cases Result.ok_injective hn1
      have hlt : e.val < arenaLen t.scope.nodes := arenaCell_some_lt hok.terms.nodesWF hcell
      obtain ⟨raw0, hraw0⟩ := hok.terms.decodes e hlt
      obtain ⟨⟨t1, cache1, n2⟩, hstep, h⟩ := bind_eq_ok h
      have key : InstGrow t t1 ∧ StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
          CacheInst t1 ps.val vals cache1 ∧ ∃ R', RawOfNode (arenaCell t1.scope.nodes) n2 R' ∧
            RawLvlMap (LevelSubst (arenaCell t1.u.levels) ps.val vals) raw0 R' := by
        have hin := hok.terms.levelsIn e.val n hcell
        cases n with
        | «Sort» l =>
          obtain ⟨⟨i2, t2⟩, hsl, hstep⟩ := bind_eq_ok hstep
          cases Result.ok_injective hstep
          unfold term.Terms.subst_level at hsl
          obtain ⟨⟨i', u1⟩, hsu, hsl⟩ := bind_eq_ok hsl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsl)
          obtain ⟨lv, hlv⟩ := lvlEval_exists hw _ l rfl hin
          obtain ⟨hw1, hx1, hres⟩ := universes_subst_level_lvlEval hw hvals hlv hsu
          have hr0 : raw0 = .sort l := raw_inv hcell hraw0
          subst hr0
          exact ⟨⟨ArenaExtends.refl _, hx1, rfl, rfl, rfl⟩, hok.mono_levels hx1 hw1.mem, hw1,
            hc.mono (ArenaExtends.refl _) hx1, .sort i', rfl,
            .sort ⟨lv, hlv.mono (fun i x hx => hx1 i x hx), hres⟩⟩
        | Const n3 ls =>
          obtain ⟨s1, hs1, hstep⟩ := bind_eq_ok hstep
          obtain ⟨⟨ua, t2⟩, hsls, hstep⟩ := bind_eq_ok hstep
          cases Result.ok_injective hstep
          have hsv : s1.val = UniverseArgs.toList ls := universe_args_slice hs1
          obtain ⟨heq, hw1, hx1, hfor⟩ := subst_levels_ok hsls hw hvals
            (fun l hl => hin l (by rw [← hsv]; exact hl))
          have hr0 : raw0 = .const n3 (UniverseArgs.toList ls) := raw_inv hcell hraw0
          subst hr0
          refine ⟨⟨by rw [heq]; exact ArenaExtends.refl _, hx1, by rw [heq], by rw [heq], by rw [heq]⟩, ?_, hw1,
            hc.mono (by rw [heq]; exact ArenaExtends.refl _) hx1, .const n3 (UniverseArgs.toList ua),
            rfl, .const (by rw [← hsv]; exact hfor)⟩
          rw [heq]
          exact hok.mono_levels hx1 hw1.mem
        | App a b =>
          obtain ⟨⟨i2, t2, cache2⟩, h1, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g1, ok1, w1, c1, r1⟩ := ih t a cache _ h1 hok hw hvals hc
          obtain ⟨⟨i3, t3, cache3⟩, h2, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g2, ok2, w2, c2, r2⟩ := ih t2 b cache2 _ h2 ok1 w1
            (hvals.imp (fun _ _ hr => hr.mono (fun i x hx => g1.2.1 i x hx))) c1
          cases Result.ok_injective hstep
          obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
          obtain ⟨ra', hra', hma⟩ := r1 ra ha
          obtain ⟨rb', hrb', hmb⟩ := r2 rb (hb.mono g1.1)
          exact ⟨g1.trans g2, ok2, w2, c2, .app ra' rb', ⟨ra', rb', rfl, hra'.mono g2.1, hrb'⟩,
            .app (hma.mono fun _ _ hs => hs.mono (fun i x hx => g2.2.1 i x hx)) hmb⟩
        | Lam a b =>
          obtain ⟨⟨i2, t2, cache2⟩, h1, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g1, ok1, w1, c1, r1⟩ := ih t a cache _ h1 hok hw hvals hc
          obtain ⟨⟨i3, t3, cache3⟩, h2, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g2, ok2, w2, c2, r2⟩ := ih t2 b cache2 _ h2 ok1 w1
            (hvals.imp (fun _ _ hr => hr.mono (fun i x hx => g1.2.1 i x hx))) c1
          cases Result.ok_injective hstep
          obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
          obtain ⟨ra', hra', hma⟩ := r1 ra ha
          obtain ⟨rb', hrb', hmb⟩ := r2 rb (hb.mono g1.1)
          exact ⟨g1.trans g2, ok2, w2, c2, .lam ra' rb', ⟨ra', rb', rfl, hra'.mono g2.1, hrb'⟩,
            .lam (hma.mono fun _ _ hs => hs.mono (fun i x hx => g2.2.1 i x hx)) hmb⟩
        | Pi a b =>
          obtain ⟨⟨i2, t2, cache2⟩, h1, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g1, ok1, w1, c1, r1⟩ := ih t a cache _ h1 hok hw hvals hc
          obtain ⟨⟨i3, t3, cache3⟩, h2, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g2, ok2, w2, c2, r2⟩ := ih t2 b cache2 _ h2 ok1 w1
            (hvals.imp (fun _ _ hr => hr.mono (fun i x hx => g1.2.1 i x hx))) c1
          cases Result.ok_injective hstep
          obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
          obtain ⟨ra', hra', hma⟩ := r1 ra ha
          obtain ⟨rb', hrb', hmb⟩ := r2 rb (hb.mono g1.1)
          exact ⟨g1.trans g2, ok2, w2, c2, .pi ra' rb', ⟨ra', rb', rfl, hra'.mono g2.1, hrb'⟩,
            .pi (hma.mono fun _ _ hs => hs.mono (fun i x hx => g2.2.1 i x hx)) hmb⟩
        | Let a v b =>
          obtain ⟨⟨i2, t2, cache2⟩, h1, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g1, ok1, w1, c1, r1⟩ := ih t a cache _ h1 hok hw hvals hc
          obtain ⟨⟨i3, t3, cache3⟩, h2, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g2, ok2, w2, c2, r2⟩ := ih t2 v cache2 _ h2 ok1 w1
            (hvals.imp (fun _ _ hr => hr.mono (fun i x hx => g1.2.1 i x hx))) c1
          obtain ⟨⟨i4, t4, cache4⟩, h3, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g3, ok3, w3, c3, r3⟩ := ih t3 b cache3 _ h3 ok2 w2
            (hvals.imp (fun _ _ hr => hr.mono (fun i x hx => (g1.trans g2).2.1 i x hx))) c2
          cases Result.ok_injective hstep
          obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := raw_inv hcell hraw0
          obtain ⟨ra', hra', hma⟩ := r1 ra ha
          obtain ⟨rv', hrv', hmv⟩ := r2 rv (hv.mono g1.1)
          obtain ⟨rb', hrb', hmb⟩ := r3 rb (hb.mono (g1.trans g2).1)
          exact ⟨(g1.trans g2).trans g3, ok3, w3, c3, .letE ra' rv' rb',
            ⟨ra', rv', rb', rfl, (hra'.mono g2.1).mono g3.1, hrv'.mono g3.1, hrb'⟩,
            .letE (hma.mono fun _ _ hs => hs.mono (fun i x hx => (g2.trans g3).2.1 i x hx))
              (hmv.mono fun _ _ hs => hs.mono (fun i x hx => g3.2.1 i x hx)) hmb⟩
        | Proj n3 i2 a =>
          obtain ⟨⟨i3, t2, cache2⟩, h1, hstep⟩ := bind_eq_ok hstep
          obtain ⟨g1, ok1, w1, c1, r1⟩ := ih t a cache _ h1 hok hw hvals hc
          cases Result.ok_injective hstep
          obtain ⟨ra, rfl, ha⟩ := raw_inv hcell hraw0
          obtain ⟨ra', hra', hma⟩ := r1 ra ha
          exact ⟨g1, ok1, w1, c1, .proj n3 i2 ra', ⟨ra', rfl, hra'⟩, .proj hma⟩
        | Bound j =>
          cases Result.ok_injective hstep
          have hr0 : raw0 = .bound j.val := raw_inv hcell hraw0
          subst hr0
          exact ⟨InstGrow.refl t, hok, hw, hc, _, rfl, .bound⟩
        | Free j =>
          cases Result.ok_injective hstep
          have hr0 : raw0 = .free j := raw_inv hcell hraw0
          subst hr0
          exact ⟨InstGrow.refl t, hok, hw, hc, _, rfl, .free⟩
        | Nat k =>
          cases Result.ok_injective hstep
          have hr0 := raw_inv hcell hraw0
          simp only [RawOfNode] at hr0
          subst hr0
          exact ⟨InstGrow.refl t, hok, hw, hc, _, rfl, .natLit⟩
        | Str k =>
          cases Result.ok_injective hstep
          have hr0 := raw_inv hcell hraw0
          simp only [RawOfNode] at hr0
          subst hr0
          exact ⟨InstGrow.refl t, hok, hw, hc, _, rfl, .strLit⟩
      obtain ⟨hg1, hok1, hw1, hc1, R', hR', hmR⟩ := key
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
      cases Result.ok_injective hs1
      obtain ⟨n3, hn3, h⟩ := bind_eq_ok h
      have hcell3 := arena_index_cell hok1.terms.nodesWF hn3
      rw [cast_usize_val] at hcell3
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      split at h
      · rename_i hbt
        have hsame := verified_node_eq_same_true (hbt ▸ hb)
        obtain ⟨⟨old, cache2⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hre : RawTermDenotes (arenaCell t1.scope.nodes) e R' := found_raw ⟨n3, hcell3, hsame⟩ hR'
        refine ⟨hg1, hok1, hw1, hc1.insert hins (hraw0.mono hg1.1) hre hmR, fun raw hraw => ?_⟩
        rw [hraw.functional hraw0]
        exact ⟨R', hre, hmR⟩
      · obtain ⟨⟨r, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨⟨old, cache2⟩, hins, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hok2, hx2, hu2, hr2⟩ := terms_node_store_ok hok1 hR' hnode
        have hshape := terms_node_shape hnode
        have hg2 : InstGrow t1 t2 := ⟨hx2, by rw [hu2]; exact ArenaExtends.refl _,
          by rw [hshape], by rw [hshape], by rw [hshape]⟩
        have hmR2 : RawLvlMap (LevelSubst (arenaCell t2.u.levels) ps.val vals) raw0 R' := by
          rw [hu2]; exact hmR
        refine ⟨hg1.trans hg2, hok2, by rw [hu2]; exact hw1,
          (hc1.mono hx2 (by rw [hu2]; exact ArenaExtends.refl _)).insert hins
            (hraw0.mono (hg1.trans hg2).1) hr2 hmR2, fun raw hraw => ?_⟩
        rw [hraw.functional hraw0]
        exact ⟨R', hr2, hmR2⟩
  · rename_i hp
    cases Result.ok_injective h
    refine ⟨InstGrow.refl t, hok, hw, hc, fun raw hraw => ⟨raw, hraw, ?_⟩⟩
    exact RawLvlMap.refl_closed raw (hok.terms.poly e m raw hmc hraw (by simpa using hp))

/-! ### Identity substitutions -/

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

/-- A substitution acting as the identity leaves every decodable term unchanged. -/
theorem RawLvlMap.refl_id {levels : Nat → Option level_ast.Univ} {ps : List U32} {vals : List Lvl}
    (hid : ∀ φ, substOf ps vals φ = φ) :
    ∀ (t : RawTerm), t.LevelsOK (fun l => ∃ lv, LvlEval levels l lv) →
      RawLvlMap (LevelSubst levels ps vals) t t
  | .bound _, _ => .bound
  | .free _, _ => .free
  | .natLit _, _ => .natLit
  | .strLit _, _ => .strLit
  | .sort l, h => .sort (by
      obtain ⟨lv, hlv⟩ := h
      refine ⟨lv, hlv, ?_⟩
      have : (fun φ => lv (substOf ps vals φ)) = lv := funext fun φ => by rw [hid]
      rw [this]; exact hlv)
  | .const _ ls, h => .const (by
      induction ls with
      | nil => exact .nil
      | cons l ls ih =>
        refine .cons ?_ (ih (fun x hx => h x (.tail _ hx)))
        obtain ⟨lv, hlv⟩ := h l (.head _)
        refine ⟨lv, hlv, ?_⟩
        have : (fun φ => lv (substOf ps vals φ)) = lv := funext fun φ => by rw [hid]
        rw [this]; exact hlv)
  | .app f a, h => .app (refl_id hid f h.1) (refl_id hid a h.2)
  | .lam f a, h => .lam (refl_id hid f h.1) (refl_id hid a h.2)
  | .pi f a, h => .pi (refl_id hid f h.1) (refl_id hid a h.2)
  | .letE t v b, h => .letE (refl_id hid t h.1) (refl_id hid v h.2.1) (refl_id hid b h.2.2)
  | .proj _ _ s, h => .proj (refl_id hid s h)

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

theorem substOf_nil (vals : List Lvl) (φ : Assign) : substOf [] vals φ = φ := by
  funext q; rfl

/-- In a store whose level arena is well formed, every term decodes with decodable levels. -/
theorem raw_levels_eval {t : term.Terms} (hok : StoreOK t.u.levels t.scope)
    (hw : LevelArenaWF t.u.levels) {e : U32} {raw : RawTerm}
    (hraw : RawTermDenotes (arenaCell t.scope.nodes) e raw) :
    raw.LevelsOK (fun l => ∃ lv, LvlEval (arenaCell t.u.levels) l lv) :=
  RawTerm.LevelsOK.mono (fun l hl => lvlEval_exists hw _ l rfl hl) raw
    (raw_levels_in (fun e n hn => hok.terms.levelsIn e n hn) hraw)

private theorem slice_eq_u32 {a b : Slice U32} {r : Bool}
    (h : StdModel.sliceEq core.cmp.PartialEqU32 a b = ok r) : r = true ↔ a.val = b.val := by
  unfold StdModel.sliceEq at h
  split at h
  · rename_i hlen
    have key : ∀ (xs ys : List U32), xs.length = ys.length →
        ∀ r, List.allM (fun (p : U32 × U32) => core.cmp.PartialEqU32.eq p.1 p.2) (xs.zip ys) = ok r →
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
      = ok b) : b = true ↔ v.val ≠ sl.val := by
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
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    rfl

theorem identity_loop_ok (params args : Slice U32) :
    ∀ (source : verified_arena.Arena level_ast.Univ) (i : Usize),
      verified_level_subst.identity_loop params args source i = ok (.inr ()) →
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
    simp only [lift, bind_ok] at h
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
            obtain ⟨i7, hi7, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            have hsm' := Result.ok_injective hsm
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hsm'
            obtain ⟨rfl, rfl⟩ := hsm'
            have hv7 : i7.val = i.val + 1 := by
              have := UScalar.add_equiv i 1#usize
              rw [hi7] at this
              exact this.2.1
            by_cases hki : k = i.val
            · subst hki
              have hplt : i.val < params.val.length := (List.getElem?_eq_some_iff.mp hget6).1
              refine ⟨hilt, hplt, ?_⟩
              rw [List.getElem?_eq_getElem hilt] at hget2
              rw [List.getElem?_eq_getElem hplt] at hget6
              rw [Option.some.inj hget2, hcell, Option.some.inj hget6, hnm]
            · exact ih source i7 h hw k (by omega) hk
        | _ => cases Result.ok_injective hs1; cases Result.ok_injective hsm
  · rename_i hge
    have : ¬ i.val < params.val.length := by simpa [Slice.len] using hge
    omega

theorem identity_ok {source : verified_arena.Arena level_ast.Univ} {params args : Slice U32}
    (hw : InMemoryArenaWF source) (h : verified_level_subst.identity source params args = ok true) :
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

/-- The terms' instantiation memo substitutes the levels of its keys for the recorded instance. -/
def InstOK (t : term.Terms) : Prop :=
  ∃ vals, List.Forall₂ (LvlEval (arenaCell t.u.levels)) t.instance_levels.val vals ∧
    CacheInst t t.instance_params.val vals t.instantiated

private theorem extend_val {v v' : alloc.vec.Vec U32} {sl : Slice U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v sl = ok v') : v'.val = v.val ++ sl.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    have := List.clone_spec (clone := core.clone.CloneU32.clone) (l := sl.val) (fun _ _ => rfl)
    rw [hs', WP.spec_ok] at this
    cases Result.ok_injective h
    simp only [this.1]
    exact alloc.vec.Vec.from_val _ _
  · simp at h

private theorem cache_empty (t : term.Terms) (ps : List U32) (vals : List Lvl) {c : InstMap}
    (h : c.contents = KernelModel.FiniteMap.empty) : CacheInst t ps vals c := fun e r hl => by
  rw [h] at hl
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

/-- `Terms::instantiate_levels` (`term.rs:324-390`): substitutes the parameters `ps` by the levels
`us` in every level of `e`, keeping the term store invariant and the instantiation memo. -/
theorem instantiate_levels_ok {t t' : term.Terms} {e r : U32} {ps us : Slice U32} {vals : List Lvl}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals) (hinst : InstOK t)
    (h : term.Terms.instantiate_levels t e ps us = ok (r, t')) :
    ArenaExtends t.scope.nodes t'.scope.nodes ∧ ArenaExtends t.u.levels t'.u.levels ∧
      StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw → ∃ raw',
        RawTermDenotes (arenaCell t'.scope.nodes) r raw' ∧
        RawLvlMap (LevelSubst (arenaCell t'.u.levels) ps.val vals) raw raw' := by
  have hid_refl : ∀ (hid : ∀ φ, substOf ps.val vals φ = φ),
      ArenaExtends t.scope.nodes t.scope.nodes ∧ ArenaExtends t.u.levels t.u.levels ∧
      StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
      ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw → ∃ raw',
        RawTermDenotes (arenaCell t.scope.nodes) e raw' ∧
        RawLvlMap (LevelSubst (arenaCell t.u.levels) ps.val vals) raw raw' := fun hid =>
    ⟨ArenaExtends.refl _, ArenaExtends.refl _, hok, hw, hinst, fun raw hraw =>
      ⟨raw, hraw, RawLvlMap.refl_id hid raw (raw_levels_eval hok hw hraw)⟩⟩
  unfold term.Terms.instantiate_levels at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.is_empty at hb
  cases Result.ok_injective hb
  split at h
  · rename_i hemp
    cases Result.ok_injective h
    have hnil : ps.val = [] := by simpa [Slice.length] using hemp
    exact hid_refl (fun φ => by rw [hnil]; exact substOf_nil vals φ)
  · obtain ⟨s, hs, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    cases Result.ok_injective hs
    simp only [lift, bind_ok] at h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    have hmc := arena_index_cell hok.terms.metasWF hm
    rw [cast_usize_val] at hmc
    split at h
    · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      split at h
      · rename_i hb1t
        cases Result.ok_injective h
        obtain ⟨hlen, hcell⟩ := identity_ok hw.mem (hb1t ▸ hb1)
        exact hid_refl (substOf_params (params_of_identity hlen hcell hvals))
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
              = ok out →
            ArenaExtends t.scope.nodes { out.2.1 with instantiated := out.2.2 }.scope.nodes ∧
            ArenaExtends t.u.levels { out.2.1 with instantiated := out.2.2 }.u.levels ∧
            StoreOK { out.2.1 with instantiated := out.2.2 }.u.levels
              { out.2.1 with instantiated := out.2.2 }.scope ∧
            LevelArenaWF { out.2.1 with instantiated := out.2.2 }.u.levels ∧
            InstOK { out.2.1 with instantiated := out.2.2 } ∧
            ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e raw → ∃ raw',
              RawTermDenotes (arenaCell { out.2.1 with instantiated := out.2.2 }.scope.nodes) out.1 raw' ∧
              RawLvlMap (LevelSubst (arenaCell { out.2.1 with instantiated := out.2.2 }.u.levels)
                ps.val vals) raw raw' := by
          intro c1 v1 v3 out hc1 hv1 hv3 hgo
          obtain ⟨hg, hok', hw', hc', hr'⟩ := inst_go_ok ps us vals _ e c1 out hgo hok hw hvals
            (cache_empty _ _ _ hc1)
          refine ⟨hg.1, hg.2.1, hok', hw', ⟨vals, ?_, ?_⟩, hr'⟩
          · have hlev : out.2.1.instance_levels.val = us.val := by rw [hg.2.2.2.2]; exact hv3
            change List.Forall₂ _ out.2.1.instance_levels.val vals
            rw [hlev]
            exact hvals.imp (fun _ _ h => h.mono (fun i x hx => hg.2.1 i x hx))
          · have hpar : out.2.1.instance_params.val = ps.val := by rw [hg.2.2.2.1]; exact hv1
            change CacheInst out.2.1 out.2.1.instance_params.val vals out.2.2
            rw [hpar]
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
            have hc0 : CacheInst { t with instantiated := hm1 } ps.val vals t.instantiated := by
              obtain ⟨vals0, hv0, this⟩ := hinst
              have heq : vals0 = vals := forall2_lvl_functional (by rw [hlev] at hv0; exact hv0) hvals
              subst heq
              rw [hpar] at this
              exact this
            obtain ⟨hg, hok', hw', hc', hr'⟩ :=
              inst_go_ok ps us vals _ e t.instantiated _ hgo hok hw hvals hc0
            refine ⟨hg.1, hg.2.1, hok', hw', ⟨vals, ?_, ?_⟩, hr'⟩
            · change List.Forall₂ _ self1.instance_levels.val vals
              rw [hg.2.2.2.2]
              change List.Forall₂ _ t.instance_levels.val vals
              rw [hlev]
              exact hvals.imp (fun _ _ h => h.mono (fun i x hx => hg.2.1 i x hx))
            · change CacheInst self1 self1.instance_params.val vals cache1
              rw [hg.2.2.2.1]
              change CacheInst self1 t.instance_params.val vals cache1
              rw [hpar]
              exact hc'
    · rename_i hp
      cases Result.ok_injective h
      exact ⟨ArenaExtends.refl _, ArenaExtends.refl _, hok, hw, hinst, fun raw hraw =>
        ⟨raw, hraw, RawLvlMap.refl_closed raw (hok.terms.poly e m raw hmc hraw (by simpa using hp))⟩⟩

/-! ### Scope-only term operations keep the instantiation memo -/

/-- `t'` only replaces the term storage of `t`. -/
def ScopeOnly (t t' : term.Terms) : Prop := t' = { t with scope := t'.scope }

theorem ScopeOnly.refl (t : term.Terms) : ScopeOnly t t := rfl

theorem ScopeOnly.trans {a b c : term.Terms} (h1 : ScopeOnly a b) (h2 : ScopeOnly b c) :
    ScopeOnly a c := by
  unfold ScopeOnly at *
  rw [h2]; conv_lhs => rw [h1]

theorem InstOK.scope_grow {t t' : term.Terms} (h : InstOK t) (hs : ScopeOnly t t')
    (hx : ArenaExtends t.scope.nodes t'.scope.nodes) : InstOK t' := by
  rw [hs]
  obtain ⟨vals, hv, hc⟩ := h
  exact ⟨vals, hv, hc.mono hx (ArenaExtends.refl _)⟩

/-- Adding levels keeps the instantiation memo. -/
theorem InstOK.level_grow {t : term.Terms} {u : term.Universes} (h : InstOK t)
    (hx : ArenaExtends t.u.levels u.levels) : InstOK { t with u := u } := by
  obtain ⟨vals, hv, hc⟩ := h
  exact ⟨vals, hv.imp (fun _ _ h => h.mono (fun i x hc => hx i x hc)), hc.mono (ArenaExtends.refl _) hx⟩

theorem terms_node_scope {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.node t n = ok (i, t')) : ScopeOnly t t' := terms_node_shape h

theorem abstract_range_go_scope (p : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e p depth cache = ok out → ScopeOnly t out.2.1 := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out h
  obtain ⟨lo, hi⟩ := p
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ScopeOnly.refl t
  · obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o with
    | some r => cases Result.ok_injective h; exact ScopeOnly.refl t
    | none =>
      obtain ⟨n, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      rw [node_clone] at hn1
      cases Result.ok_injective hn1
      cases n with
      | Free i2 =>
        dsimp only at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨r, t1⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact terms_node_scope hnode
        · cases Result.ok_injective h; exact ScopeOnly.refl t
      | App a b =>
        obtain ⟨⟨i2, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨i3, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ((ih _ _ _ _ _ h1).trans (ih _ _ _ _ _ h2)).trans (terms_node_scope hnode)
      | Lam a b =>
        obtain ⟨⟨i2, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨i4, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ((ih _ _ _ _ _ h1).trans (ih _ _ _ _ _ h2)).trans (terms_node_scope hnode)
      | Pi a b =>
        obtain ⟨⟨i2, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨i4, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ((ih _ _ _ _ _ h1).trans (ih _ _ _ _ _ h2)).trans (terms_node_scope hnode)
      | Let a v b =>
        obtain ⟨⟨i2, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨i3, t2, c2⟩, h2, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨i5, t3, c3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t4⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (((ih _ _ _ _ _ h1).trans (ih _ _ _ _ _ h2)).trans (ih _ _ _ _ _ h3)).trans
          (terms_node_scope hnode)
      | Proj n2 i2 a =>
        obtain ⟨⟨i3, t1, c1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨⟨r, t2⟩, hnode, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact (ih _ _ _ _ _ h1).trans (terms_node_scope hnode)
      | _ => cases Result.ok_injective h; exact ScopeOnly.refl t

theorem abstract_range_scope {t t' : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t e lo hi = ok (r, t')) : ScopeOnly t t' := by
  unfold term.Terms.abstract_range at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨i, t1, c⟩, hgo, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact abstract_range_go_scope _ _ _ _ _ _ hgo

theorem abstract_free_scope {t t' : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t e var depth = ok (r, t')) : ScopeOnly t t' := by
  unfold term.Terms.abstract_free at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, _, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; exact ScopeOnly.refl t
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, t1⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨⟨o, s⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (terms_node_scope hnode).trans rfl

/-- `Terms::level` interns one level node, keeping the store invariant and the instantiation memo. -/
theorem terms_level_ok {t t' : term.Terms} {n : level_ast.Univ} {r : U32}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : term.Terms.level t n = ok (r, t')) :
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
      LevelSteps t t1 → term.Terms.level t1 n = ok (r, t2) → LevelSteps t t2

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
