import Layered.Stateful.Rep
import Layered.Check.SameTerm
import Layered.Check.MapJournal
import Layered.Check.Uniform

/-!
# Structural DAG equality (`declaration/identical.rs`) soundness layer

Defines the bisimulation invariant `EqualInv` on `declaration.identical.Equal` and establishes
soundness of `Equal.{default, level, expr, signature}`, `hints_equal`, `Fingerprints.expr`
handle validity, and the per-declaration helpers `identical_constructor`, `identical_type`,
`identical_block`, and `identical_mutual_definitions`.

Crucially, `Equal.level` and `Equal.expr` short-circuit on `a == b` without checking arena bounds
(`identical.rs:20, 48`). `EqualInv` therefore proves conditional denotation transfer
(`DenotesLevel s b u → DenotesLevel s a u`, `DenotesTerm s b tm → DenotesTerm s a tm`) from the
already-installed right-hand side `old` (certified by `RepRows`), avoiding any false statement on
out-of-range handles.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Session Layered.Sim

namespace Layered.Stateful

/-! ### 1. Bisimulation invariant on `declaration.identical.Equal` -/

/-- One-step bisimulation obligation for a memoized level pair `(a, b)` in `Equal.levels`. -/
def LevelPairOK (t : term.Terms) (SL : U32 → U32 → Prop) (a b : U32) : Prop :=
  a = b ∨
  ∃ ua ub, arenaCell t.u.levels a.val = some ua ∧ arenaCell t.u.levels b.val = some ub ∧
    match ua, ub with
    | .Zero, .Zero => True
    | .Param pa, .Param pb => pa = pb
    | .Succ a₁, .Succ b₁ => a₁ = b₁ ∨ SL a₁ b₁
    | .Max a₁ a₂, .Max b₁ b₂ => (a₁ = b₁ ∨ SL a₁ b₁) ∧ (a₂ = b₂ ∨ SL a₂ b₂)
    | .IMax a₁ a₂, .IMax b₁ b₂ => (a₁ = b₁ ∨ SL a₁ b₁) ∧ (a₂ = b₂ ∨ SL a₂ b₂)
    | _, _ => False

/-- One-step bisimulation obligation for a memoized expression pair `(a, b)` in `Equal.exprs`. -/
def ExprPairOK (t : term.Terms) (SL SE : U32 → U32 → Prop) (a b : U32) : Prop :=
  a = b ∨
  ∃ na nb, termCell t.scope a.val = some na ∧ termCell t.scope b.val = some nb ∧
    match na, nb with
    | .Bound i, .Bound j => i = j
    | .Free i, .Free j => i = j
    | .«Sort» la, .«Sort» lb => la = lb ∨ SL la lb
    | .Const ca usa, .Const cb usb =>
        ca = cb ∧
        List.Forall₂ (fun x y => x = y ∨ SL x y) (UniverseArgs.toList usa) (UniverseArgs.toList usb)
    | .App a₁ a₂, .App b₁ b₂ => (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂)
    | .Lam a₁ a₂, .Lam b₁ b₂ => (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂)
    | .Pi a₁ a₂, .Pi b₁ b₂ => (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂)
    | .Let a₁ a₂ a₃, .Let b₁ b₂ b₃ =>
        (a₁ = b₁ ∨ SE a₁ b₁) ∧ (a₂ = b₂ ∨ SE a₂ b₂) ∧ (a₃ = b₃ ∨ SE a₃ b₃)
    | .Proj ca ia a₁, .Proj cb ib b₁ =>
        ca = cb ∧ ia = ib ∧ (a₁ = b₁ ∨ SE a₁ b₁)
    | .Nat va, .Nat vb => va.val = vb.val
    | .Str sa, .Str sb => sa = sb
    | _, _ => False

/-- `EqualInv t eq`: the memo tables `eq.levels` and `eq.exprs` form a closed structural
bisimulation over `t`'s level and term arenas. -/
def EqualInv (t : term.Terms) (eq : declaration.identical.Equal) : Prop :=
  let SL : U32 → U32 → Prop := fun a b => SetMem eq.levels (a, b)
  let SE : U32 → U32 → Prop := fun a b => SetMem eq.exprs (a, b)
  (∀ a b, SL a b → LevelPairOK t SL a b) ∧
  (∀ a b, SE a b → ExprPairOK t SL SE a b)

theorem LevelPairOK.mono {t : term.Terms} {SL SL' : U32 → U32 → Prop}
    (hsub : ∀ x y, SL x y → SL' x y) {a b : U32} (h : LevelPairOK t SL a b) :
    LevelPairOK t SL' a b := by
  rcases h with rfl | ⟨ua, ub, ha, hb, hm⟩
  · exact .inl rfl
  · refine .inr ⟨ua, ub, ha, hb, ?_⟩
    cases ua <;> cases ub <;> simp only at hm ⊢
    all_goals first
      | exact hm
      | exact hm.imp id (hsub _ _)
      | exact ⟨hm.1.imp id (hsub _ _), hm.2.imp id (hsub _ _)⟩

theorem ExprPairOK.mono {t : term.Terms} {SL SL' SE SE' : U32 → U32 → Prop}
    (hL : ∀ x y, SL x y → SL' x y) (hE : ∀ x y, SE x y → SE' x y) {a b : U32}
    (h : ExprPairOK t SL SE a b) : ExprPairOK t SL' SE' a b := by
  rcases h with rfl | ⟨na, nb, ha, hb, hm⟩
  · exact .inl rfl
  · refine .inr ⟨na, nb, ha, hb, ?_⟩
    cases na <;> cases nb <;> simp only at hm ⊢
    all_goals first
      | exact hm
      | exact hm.imp id (hL _ _)
      | exact ⟨hm.1, hm.2.imp fun _ _ hx => hx.imp id (hL _ _)⟩
      | exact ⟨hm.1.imp id (hE _ _), hm.2.imp id (hE _ _)⟩
      | exact ⟨hm.1.imp id (hE _ _), hm.2.1.imp id (hE _ _), hm.2.2.imp id (hE _ _)⟩
      | exact ⟨hm.1, hm.2.1, hm.2.2.imp id (hE _ _)⟩

/-- Every pair `(a, b)` certified by `EqualInv` transfers `DenotesLevel` from `b` to `a`. -/
theorem EqualInv.denotesLevel {s : parse.Input} {eq : declaration.identical.Equal}
    (hinv : EqualInv s.t eq) {b : U32} {u : Model.ULevel} (hb : DenotesLevel s b u) :
    ∀ a, (a = b ∨ SetMem eq.levels (a, b)) → DenotesLevel s a u := by
  induction hb with
  | zero hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .zero hcb
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .zero hcb
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .zero ha
  | param hcb hnm =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .param hcb hnm
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .param hcb hnm
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        subst hm
        exact .param ha hnm
  | succ hcb _ ih =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .succ hcb (ih _ (.inl rfl))
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .succ hcb (ih _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .succ ha (ih _ hm)
  | max hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .max hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .max hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .max ha (ih1 _ hm.1) (ih2 _ hm.2)
  | imax hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .imax hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.1 a _ hmem with rfl | ⟨ua, ub, ha, hb', hm⟩
      · exact .imax hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases ua <;> simp only at hm
        exact .imax ha (ih1 _ hm.1) (ih2 _ hm.2)

private theorem forall₂_denotesLevel_of_equalInv {s : parse.Input} {eq : declaration.identical.Equal}
    (hinv : EqualInv s.t eq) :
    ∀ {xs ys : List U32} {ls : List Model.ULevel},
      List.Forall₂ (fun x y => x = y ∨ SetMem eq.levels (x, y)) xs ys →
      List.Forall₂ (DenotesLevel s) ys ls →
      List.Forall₂ (DenotesLevel s) xs ls
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons hxy htl, .cons hy hls =>
      .cons (hinv.denotesLevel hy _ hxy) (forall₂_denotesLevel_of_equalInv hinv htl hls)

/-- Every pair `(a, b)` certified by `EqualInv` transfers `DenotesTerm` from `b` to `a`. -/
theorem EqualInv.denotesTerm {s : parse.Input} {eq : declaration.identical.Equal}
    (hinv : EqualInv s.t eq) {b : U32} {tm : Model.Term} (hb : DenotesTerm s b tm) :
    ∀ a, (a = b ∨ SetMem eq.exprs (a, b)) → DenotesTerm s a tm := by
  induction hb with
  | bound hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .bound hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .bound hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        subst hm; exact .bound ha
  | free hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .free hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .free hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        subst hm; exact .free ha
  | sort hcb hl =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .sort hcb hl
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .sort hcb hl
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .sort ha (hinv.denotesLevel hl _ hm)
  | const hcb hnm hls =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .const hcb hnm hls
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .const hcb hnm hls
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        obtain ⟨rfl, hus⟩ := hm
        exact .const ha hnm (forall₂_denotesLevel_of_equalInv hinv hus hls)
  | app hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .app hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .app hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .app ha (ih1 _ hm.1) (ih2 _ hm.2)
  | lam hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .lam hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .lam hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .lam ha (ih1 _ hm.1) (ih2 _ hm.2)
  | pi hcb _ _ ih1 ih2 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .pi hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .pi hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .pi ha (ih1 _ hm.1) (ih2 _ hm.2)
  | letE hcb _ _ _ ih1 ih2 ih3 =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .letE hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl)) (ih3 _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .letE hcb (ih1 _ (.inl rfl)) (ih2 _ (.inl rfl)) (ih3 _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        exact .letE ha (ih1 _ hm.1) (ih2 _ hm.2.1) (ih3 _ hm.2.2)
  | proj hcb hnm _ ih =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .proj hcb hnm (ih _ (.inl rfl))
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .proj hcb hnm (ih _ (.inl rfl))
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        obtain ⟨rfl, rfl, hsub⟩ := hm
        exact .proj ha hnm (ih _ hsub)
  | natLit hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .natLit hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .natLit hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        rw [← hm]; exact .natLit ha
  | strLit hcb =>
    intro a hab
    rcases hab with rfl | hmem
    · exact .strLit hcb
    · rcases hinv.2 a _ hmem with rfl | ⟨na, nb, ha, hb', hm⟩
      · exact .strLit hcb
      · rw [hcb] at hb'; cases hb'
        cases na <;> simp only at hm
        subst hm; exact .strLit ha

/-! ### 2. `Equal.{default, level, expr, signature}`, `hints_equal`, and `Fingerprints.expr` -/

/-- `Equal::default` starts with empty memo sets, satisfying `EqualInv`. -/
theorem equal_default_inv {t : term.Terms} {eq : declaration.identical.Equal}
    (hcall : declaration.identical.Equal.Insts.CoreDefaultDefault.default = .ok eq) :
    EqualInv t eq := by
  unfold declaration.identical.Equal.Insts.CoreDefaultDefault.default at hcall
  obtain ⟨hs1, h1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hs2, h2, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default at h1 h2
  obtain ⟨m1, hm1, h1⟩ := bind_eq_ok h1
  obtain ⟨m2, hm2, h2⟩ := bind_eq_ok h2
  cases Result.ok_injective h1
  cases Result.ok_injective h2
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hm1 hm2
  obtain ⟨_, -, hm1⟩ := bind_eq_ok hm1
  obtain ⟨_, -, hm2⟩ := bind_eq_ok hm2
  cases Result.ok_injective hm1
  cases Result.ok_injective hm2
  exact ⟨fun _ _ hm => by simp [SetMem, KernelModel.FiniteMap.empty] at hm,
    fun _ _ hm => by simp [SetMem, KernelModel.FiniteMap.empty] at hm⟩

private abbrev EqualPairs := std.collections.hash.set.HashSet (U32 × U32)
  rustc_hash.FxBuildHasher alloc.alloc.Global

private structure PairWalk (todo : List (U32 × U32)) (before after : EqualPairs)
    (certified : (U32 × U32) → Prop) : Prop where
  mono : ∀ p, SetMem before p → SetMem after p
  settled : ∀ p ∈ todo, p.1 = p.2 ∨ SetMem after p
  checked : ∀ p, SetMem after p → SetMem before p ∨ certified p

private theorem PairWalk.done (s : EqualPairs) (certified : (U32 × U32) → Prop) :
    PairWalk [] s s certified :=
  ⟨fun _ h => h, by simp, fun _ h => .inl h⟩

private theorem PairWalk.skip {todo : List (U32 × U32)} {p : U32 × U32}
    {before after : EqualPairs} {certified : (U32 × U32) → Prop}
    (walk : PairWalk todo before after certified) (eq : p.1 = p.2) :
    PairWalk (todo ++ [p]) before after certified := by
  refine ⟨walk.mono, fun q hq => ?_, walk.checked⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact walk.settled q hq
  · rw [List.mem_singleton] at hq
    subst q
    exact .inl eq

private theorem PairWalk.visit {rest work : List (U32 × U32)} {p : U32 × U32}
    {before pending after : EqualPairs} {certified : (U32 × U32) → Prop}
    (walk : PairWalk work pending after certified)
    (inserted : ∀ q, SetMem pending q ↔ q = p ∨ SetMem before q)
    (kept : ∀ q ∈ rest, q ∈ work)
    (current : SetMem before p ∨ certified p) :
    PairWalk (rest ++ [p]) before after certified := by
  refine ⟨fun q hq => walk.mono q ((inserted q).mpr (.inr hq)), fun q hq => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact walk.settled q (kept q hq)
    · rw [List.mem_singleton] at hq
      subst q
      exact .inr (walk.mono p ((inserted p).mpr (.inl rfl)))
  · rcases walk.checked q hq with hold | hnew
    · rcases (inserted q).mp hold with rfl | hold
      · exact current
      · exact .inl hold
    · exact .inr hnew

private theorem pop_none {α : Type} {v v' : alloc.vec.Vec α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (none, v')) : v.val = [] := by
  simpa only [List.getLast?_eq_none_iff] using (vec_pop_last h).2.symm

private theorem pop_some {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (some x, v')) : v.val = v'.val ++ [x] := by
  obtain ⟨rest, hl⟩ := vec_pop_last h
  rw [rest]
  exact (List.dropLast_append_getLast? x (by rw [← hl]; simp)).symm

private theorem pair_push {todo next : alloc.vec.Vec (U32 × U32)} {p : U32 × U32}
    (h : alloc.vec.Vec.push todo p = .ok next) : next.val = todo.val ++ [p] :=
  Leap.Refinement.Models.vec_push_val h

private theorem level_read {a : verified_arena.Arena level_ast.Univ} {u : U32} {nd : level_ast.Univ}
    (h : verified_arena.Arena.try_get level_ast.Univ.Insts.Leap_kernelStoragePageRecord
      a (UScalar.cast .Usize u) = .ok (some nd)) : arenaCell a u.val = some nd := by
  simpa only [U32.cast_Usize_val_eq] using arenaCell_of_try_get h

private theorem equal_level_loop_checked :
    ∀ todo eq (t : term.Terms) a b eq', declaration.identical.Equal.level_loop todo eq t a b = .ok (.inl eq') →
      eq'.exprs = eq.exprs ∧ PairWalk todo.val eq.levels eq'.levels
        (fun p => LevelPairOK t (fun x y => SetMem eq'.levels (x,y)) p.1 p.2) := by
  partial_induct declaration.identical.Equal.level_loop
  intro loop ih todo eq t src dst eq' h
  peel h as ⟨product, hpop⟩
  obtain ⟨next, rest⟩ := product
  cases next with
  | none =>
    cases Result.ok_injective h
    rw [pop_none hpop]
    exact ⟨rfl, .done _ _⟩
  | some p =>
    obtain ⟨a, b⟩ := p
    have hsplit := pop_some hpop
    rw [hsplit]
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    by_cases same : a = b
    · rw [ite_eq_left same] at h
      obtain ⟨he, walk⟩ := ih rest eq t src dst _ h
      exact ⟨he, walk.skip (p := (a,b)) same⟩
    · rw [ite_eq_right same] at h
      peel h as ⟨product, insert⟩
      obtain ⟨fresh, seen⟩ := product
      obtain ⟨_, repeated, inserted⟩ := hashset_insert_mem _ _ _ lawfulEq_pair_u32 insert
      cases fresh with
      | false =>
        try dsimp only at h
        try simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨he, walk⟩ := ih _ _ _ _ _ _ h
        exact ⟨he, walk.visit inserted (fun _ hq => hq) (.inl (repeated rfl))⟩
      | true =>
        try dsimp only at h
        try simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte, lift, bind_ok] at h
        peel h as ⟨na, readA⟩
        peel h as ⟨nb, readB⟩
        cases na <;> cases nb <;> unwind h using [pair_push]
        all_goals first
          | (cases Result.ok_injective h)
          | (obtain ⟨he, walk⟩ := ih _ _ _ _ _ _ h
             refine ⟨he, walk.visit inserted ?_ (.inr ?_)⟩
             · intro q hq
               simp only [*, List.mem_append, List.mem_singleton, true_or]
             · refine .inr ⟨_, _, level_read readA, level_read readB, ?_⟩
               dsimp only <;> first
               | exact True.intro
               | assumption
               | exact walk.settled (_, _) (by simp only [*, List.mem_append, List.mem_singleton, or_true, true_or])
               | (refine And.intro ?_ ?_ <;>
                  exact walk.settled (_, _) (by simp only [*, List.mem_append, List.mem_singleton, or_true, true_or])))

/-- `Equal.level` returning `true` extends `EqualInv` (monotonically on `eq.levels` while keeping
`eq.exprs` unchanged) and certifies `a = b ∨ SetMem eq'.levels (a, b)`. -/
theorem equal_level_sound {t : term.Terms} {eq eq' : declaration.identical.Equal} {a b : U32}
    (hwf : ArenaWF t.u.levels) (hinv : EqualInv t eq)
    (hcall : declaration.identical.Equal.level eq t a b = .ok (true, eq')) :
    EqualInv t eq' ∧ eq'.exprs = eq.exprs ∧
    (∀ x y, SetMem eq.levels (x, y) → SetMem eq'.levels (x, y)) ∧
    (a = b ∨ SetMem eq'.levels (a, b)) := by
  unfold declaration.identical.Equal.level at hcall
  by_cases same : a = b
  · rw [ite_eq_left same] at hcall
    cases Result.ok_injective hcall
    exact ⟨hinv, rfl, fun _ _ h => h, .inl same⟩
  · simp only [same, ↓reduceIte, lift, bind_ok] at hcall
    peel hcall as ⟨out, hloop⟩
    cases out with
    | inr _ => cases (Prod.mk.inj (Result.ok_injective hcall)).1
    | inl verified =>
      cases Result.ok_injective hcall
      obtain ⟨he, walked⟩ := equal_level_loop_checked _ _ t _ _ _ hloop
      have mono : ∀ x y, SetMem eq.levels (x, y) → SetMem eq'.levels (x, y) :=
        fun x y h => walked.mono (x,y) h
      refine ⟨⟨?_, ?_⟩, he, mono, walked.settled (a,b) (by change (a,b) ∈ [(a,b)]; simp)⟩
      · intro x y h
        rcases walked.checked (x,y) h with old | valid
        · exact (hinv.1 x y old).mono mono
        · exact valid
      · intro x y h
        rw [he] at h ⊢
        exact (hinv.2 x y h).mono mono (fun _ _ h => h)

/-- `Equal.expr` returning `true` extends `EqualInv` monotonically and certifies
`a = b ∨ SetMem eq'.exprs (a, b)`. -/
theorem equal_expr_sound {t : term.Terms} {eq eq' : declaration.identical.Equal} {a b : U32}
    (hwfL : ArenaWF t.u.levels) (hwfS : TermStoreWF t.scope) (hinv : EqualInv t eq)
    (hcall : declaration.identical.Equal.expr eq t a b = .ok (true, eq')) :
    EqualInv t eq' ∧
    (∀ x y, SetMem eq.levels (x, y) → SetMem eq'.levels (x, y)) ∧
    (∀ x y, SetMem eq.exprs (x, y) → SetMem eq'.exprs (x, y)) ∧
    (a = b ∨ SetMem eq'.exprs (a, b)) := by
  sorry

/-- `Equal.signature` returning `true` certifies exact name and parameter-list equality and
transfers `DenotesSig` from the installed `old` row to the submitted `rawSig`. -/
theorem equal_signature_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {eq eq' : declaration.identical.Equal} {rawSig : declaration.Signature} {old : env.Decl}
    (hp : RepPhysFailed s rows) (hinv : EqualInv s.t eq)
    (hcall : declaration.identical.Equal.signature eq s rawSig old = .ok (true, eq')) :
    EqualInv s.t eq' ∧
    rawSig.«name» = old.«name» ∧
    rawSig.params.val = old.params.val ∧
    ∀ sig, DenotesSig s old sig →
      DenotesName s rawSig.«name» sig.name ∧
      List.Forall₂ (DenotesName s) rawSig.params.val sig.params ∧
      DenotesTerm s rawSig.ty sig.type := by
  unfold declaration.identical.Equal.signature at hcall
  split at hcall
  · rename_i hnm
    obtain ⟨b, hb, hcall⟩ := bind_eq_ok hcall
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall
      cases (Prod.mk.inj (Result.ok_injective hcall)).1
    | true =>
      simp only [↓reduceIte] at hcall
      obtain ⟨hinv', -, -, hpair⟩ :=
        equal_expr_sound hp.terms.levels.mem hp.terms.store.terms.store hinv hcall
      have hpar : rawSig.params.val = old.params.val := vec_u32_eq_true hb
      refine ⟨hinv', hnm, hpar, fun sig hsig => ?_⟩
      exact ⟨hnm ▸ hsig.1, hpar ▸ hsig.2.1, hinv'.denotesTerm hsig.2.2 _ hpair⟩
  · cases (Prod.mk.inj (Result.ok_injective hcall)).1

/-- `declaration.identical.hints_equal` returning `true` implies equal model `Hints`. -/
theorem hints_equal_sound {a b : env.Hints}
    (hcall : declaration.identical.hints_equal a b = .ok true) :
    hintsOfRaw a = hintsOfRaw b := by
  unfold declaration.identical.hints_equal at hcall
  cases a <;> cases b <;> simp only [hintsOfRaw] at hcall ⊢
  all_goals first
    | (cases Result.ok_injective hcall)
    | (have heq := Result.ok_injective hcall
       simp only [decide_eq_true_eq] at heq
       rw [heq])

/-- A fresh `Fingerprints::default().expr(s, e)` call returning `.Ok f` inspects `try_view_node e`
on its first step, so `e` is in range of `s.t.scope` and denotes a `Model.Term`. -/
theorem fingerprints_expr_denotes {s : parse.Input} {rows : U32 → Option env.Decl}
    {fp₀ fp' : declaration.identical.Fingerprints} {e : U32} {f : U128}
    (hp : RepPhysFailed s rows)
    (hdef : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok fp₀)
    (hcall : declaration.identical.Fingerprints.expr fp₀ s e = .ok (.Ok f, fp')) :
    ∃ tm, DenotesTerm s e tm := by
  have miss : std.collections.hash.map.HashMap.contains_key core.cmp.EqU32
      U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 fp₀.exprs e = .ok false := by
    erw [Leap.Refinement.Models.hashMap_contains_key_spec _ _ _ Leap.Refinement.Models.eqSpec_u32]
    unfold declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default at hdef
    obtain ⟨tab, htab, hdef⟩ := bind_eq_ok hdef
    iterate 3 obtain ⟨_, -, hdef⟩ := bind_eq_ok hdef
    cases Result.ok_injective hdef
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at htab
    obtain ⟨_, -, htab⟩ := bind_eq_ok htab
    cases Result.ok_injective htab
    rfl
  unfold declaration.identical.Fingerprints.expr at hcall
  simp only [lift, bind_ok] at hcall
  rw [declaration.identical.Fingerprints.expr_loop.eq_def] at hcall
  peel hcall as ⟨product, hpop⟩
  obtain ⟨next, work⟩ := product
  have nextEq : next = some (e, false) := (vec_pop_last hpop).2
  rw [nextEq] at hcall
  simp only [Aeneas.Std.uncurry_apply_pair, miss, bind_ok, Bool.false_eq_true, ↓reduceIte,
    term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at hcall
  peel hcall as ⟨v, hview⟩
  cases v with
  | none =>
    peel hcall as ⟨err, _ignored⟩
    cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some view =>
    unfold scope_backend.Storage.try_view_node at hview
    simp only [lift, bind_ok] at hview
    obtain ⟨packed, read, hview⟩ := bind_eq_ok hview
    cases packed with
    | none => cases Result.ok_injective hview
    | some p =>
      have cell := arenaCell_of_try_get read
      rw [U32.cast_Usize_val_eq] at cell
      exact denotesTerm_total_of_wf hp (hp.terms.store.terms.store.packed.some_lt cell)

/-! ### 3. Per-declaration identical helpers (`identical_constructor`, `identical_type`,
`identical_block`, `identical_mutual_definitions`) -/

/-- `identical_constructor` succeeding preserves `EqualInv` and produces the matching installed
constructor row `rc` in `k.entries`. -/
theorem identical_constructor_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {eq eq' : declaration.identical.Equal} {c : declaration.Constructor}
    {parent blockParams : U32}
    (hrep : Rep s k g ctr) (hinv : EqualInv s.t eq)
    (hcall : declaration.identical.Input.identical_constructor s eq c parent blockParams =
      .ok (.Ok (), eq')) :
    EqualInv s.t eq' ∧
    ∃ (sig : Model.Signature) (rc : Model.Row) (pNm : Model.Name),
      DenotesName s c.signature.«name» sig.name ∧
      List.Forall₂ (DenotesName s) c.signature.params.val sig.params ∧
      DenotesTerm s c.signature.ty sig.type ∧
      DenotesName s parent pNm ∧
      Model.findRow k.entries sig.name = some rc ∧
      Model.SigEq sig rc ∧
      rc.partialFlag = false ∧
      rc.unsafeFlag = c.unsafe_ ∧
      rc.kind = .ctor pNm blockParams.val c.fields.val := by
  sorry

/-- `identical_type` succeeding preserves `EqualInv` and produces the matching installed former
row and constructor rows in `k.entries`. -/
theorem identical_type_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {eq eq' : declaration.identical.Equal} {i : declaration.Inductive}
    {blockParams : U32} {names : alloc.vec.Vec U32} {mNames : List Model.Name}
    (hrep : Rep s k g ctr) (hinv : EqualInv s.t eq)
    (hnames : List.Forall₂ (DenotesName s) names.val mNames)
    (hcall : declaration.identical.Input.identical_type s eq i blockParams names =
      .ok (.Ok (), eq')) :
    EqualInv s.t eq' ∧
    ∃ (sig : Model.Signature) (ctors : List Model.CtorDecl) (r : Model.Row),
      DenotesName s i.signature.«name» sig.name ∧
      List.Forall₂ (DenotesName s) i.signature.params.val sig.params ∧
      DenotesTerm s i.signature.ty sig.type ∧
      List.Forall₂ (fun (rc : declaration.Constructor) (mc : Model.CtorDecl) =>
        DenotesName s rc.signature.«name» mc.sig.name ∧
        List.Forall₂ (DenotesName s) rc.signature.params.val mc.sig.params ∧
        DenotesTerm s rc.signature.ty mc.sig.type ∧
        rc.fields.val = mc.fields ∧ rc.unsafe_ = mc.unsafeFlag)
        i.constructors.val ctors ∧
      Model.findRow k.entries sig.name = some r ∧
      Model.SigEq sig r ∧ r.partialFlag = false ∧ r.unsafeFlag = i.unsafe_ ∧
      (∃ rec refl nst res idx,
        r.kind = .former blockParams.val i.indices.val (ctors.map (·.sig.name))
          rec refl nst mNames res idx) ∧
      ∀ c ∈ ctors, ∃ rc, Model.findRow k.entries c.sig.name = some rc ∧
        Model.SigEq c.sig rc ∧ rc.partialFlag = false ∧ rc.unsafeFlag = c.unsafeFlag ∧
        rc.kind = .ctor sig.name blockParams.val c.fields := by
  sorry

/-- `identical_block` returning `.Ok true` certifies that `block` denotes a `Model.BlockDecl`
satisfying `Model.Identical k.entries (.inductive block.params.val types)`. -/
theorem identical_block_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr)
    (hcall : declaration.identical.Input.identical_block s block = .ok (.Ok true)) :
    ∃ types : List Model.IndDecl,
      List.Forall₂ (fun (ri : declaration.Inductive) (mi : Model.IndDecl) =>
        DenotesName s ri.signature.«name» mi.sig.name ∧
        List.Forall₂ (DenotesName s) ri.signature.params.val mi.sig.params ∧
        DenotesTerm s ri.signature.ty mi.sig.type ∧
        ri.indices.val = mi.indices ∧
        List.Forall₂ (fun (rc : declaration.Constructor) (mc : Model.CtorDecl) =>
          DenotesName s rc.signature.«name» mc.sig.name ∧
          List.Forall₂ (DenotesName s) rc.signature.params.val mc.sig.params ∧
          DenotesTerm s rc.signature.ty mc.sig.type ∧
          rc.fields.val = mc.fields ∧ rc.unsafe_ = mc.unsafeFlag)
          ri.constructors.val mi.ctors ∧
        ri.unsafe_ = mi.unsafeFlag)
        block.types.val types ∧
      Model.Identical k.entries (.inductive block.params.val types) := by
  sorry

/-- `identical_mutual_definitions` returning `.Ok true` certifies that `defs` denotes a
`List Model.MutualDef` satisfying `Model.Identical k.entries (.mutualDefs mDefs sf)`. -/
theorem identical_mutual_definitions_sound {s : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {defs : Slice declaration.MutualDefinition} {rawSf : declaration.Safety}
    (hrep : Rep s k g ctr)
    (hcall : declaration.identical.Input.identical_mutual_definitions s defs rawSf =
      .ok (.Ok true)) :
    let sf : Model.Safety := match rawSf with
      | .Safe => .safe | .Unsafe => .unsafe | .Partial => .partial
    ∃ mDefs : List Model.MutualDef,
      List.Forall₂ (fun (rd : declaration.MutualDefinition) (md : Model.MutualDef) =>
        DenotesName s rd.signature.«name» md.sig.name ∧
        List.Forall₂ (DenotesName s) rd.signature.params.val md.sig.params ∧
        DenotesTerm s rd.signature.ty md.sig.type ∧
        DenotesTerm s rd.value md.value ∧
        hintsOfRaw rd.hints = md.hints)
        defs.val mDefs ∧
      Model.Identical k.entries (.mutualDefs mDefs sf) := by
  sorry

end Layered.Stateful
