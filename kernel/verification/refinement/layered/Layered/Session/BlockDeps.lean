import Layered.Session.BlockPhys
import Layered.Check.NdjsonDeps

/-!
# Saved frames' dependency undo across dependency marking

While a transaction is open, marking a node in the dependency table logs it for undo exactly when it was unmarked
(`Input::mark_dependency`, `parse.rs:1916-1920`, and the child marks of the worklist loop, `parse.rs:1700-1712`). So
unmarking the logged nodes since a frame's checkpoint still gives the table that frame saved (`DepUndoOK`), on
every outcome of the plain dependency walk.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- A saved frame's undo invariant against a dependency table and an undo log. -/
def UndoAgainst (s : SavedFrame) (m : node_memo.NodeMemo Bool) (u : alloc.vec.Vec Usize) : Prop :=
  s.cp.dependency_undo.val ≤ u.val.length ∧
  ∀ j : Nat, memoFlag s.inpC.dependencies j = (memoFlag m j && !(u.val.drop s.cp.dependency_undo.val).any (fun e => e.val == j))

theorem depUndoOK_iff {inp : parse.Input} {s : SavedFrame} :
    DepUndoOK inp s ↔ UndoAgainst s inp.dependencies inp.dependency_undo := Iff.rfl

/-- Setting a node's flag, and logging it when it was unset, keeps the undo invariant. -/
theorem undo_mark {s : SavedFrame} {deps after : node_memo.NodeMemo Bool} {c : U32} {old : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = Result.ok (old, after)) {u u' : alloc.vec.Vec Usize}
    (hu : (old = true ∧ u' = u) ∨ (old = false ∧ u'.val = u.val ++ [UScalar.cast .Usize c]))
    (hs : UndoAgainst s deps u) : UndoAgainst s after u' := by
  obtain ⟨hOld, -, hMark⟩ := memo_replace_flag hm
  rw [U32.cast_Usize_val_eq] at hOld hMark
  obtain ⟨hlen, hflag⟩ := hs
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, hu'⟩
  · refine ⟨hlen, fun j => ?_⟩
    rw [hflag j, hMark j]
    by_cases hj : j = c.val
    · subst hj; simp [hOld]
    · simp [hj]
  · refine ⟨by rw [hu', List.length_append]; omega, fun j => ?_⟩
    rw [hu', List.drop_append_of_le_length hlen, List.any_append, hMark j]
    by_cases hj : j = c.val
    · subst hj
      rw [hflag c.val, ← hOld]
      simp
    · have hcj : (c.val == j) = false := beq_false_of_ne (Ne.symm hj)
      rw [hflag j]
      simp [hj, hcj]

/-- Marking the child `c` in a transaction (`parse.rs:1700-1712`) keeps every saved frame's undo invariant before
continuing with `K`. -/
theorem undo_mark_tail {α : Type} {deps after : node_memo.NodeMemo Bool} {c : U32} {b1 : Bool}
    (hm : node_memo.NodeMemo.replace core.marker.CopyBool Bool.Insts.CoreDefaultDefault
      deps (UScalar.cast .Usize c) true = Result.ok (b1, after))
    {tr : Bool} {undo : alloc.vec.Vec Usize} {todo : alloc.vec.Vec U32}
    {K : node_memo.NodeMemo Bool → alloc.vec.Vec Usize → alloc.vec.Vec U32 → Result α} {r : α}
    (h : (if b1 then K after undo todo else do
        let v3 ← if tr then do
            let i2 ← lift (UScalar.cast .Usize c)
            alloc.vec.Vec.push undo i2
          else Result.ok undo
        let todo4 ← alloc.vec.Vec.push todo c
        K after v3 todo4) = Result.ok r) :
    ∃ v1 todo', (tr = true → ∀ s, UndoAgainst s deps undo → UndoAgainst s after v1) ∧ K after v1 todo' = Result.ok r := by
  cases b1 with
  | true =>
    simp only [↓reduceIte] at h
    exact ⟨undo, todo, fun _ s hs => undo_mark hm (.inl ⟨rfl, rfl⟩) hs, h⟩
  | false =>
    cases tr with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
      obtain ⟨v3, hp, h⟩ := bind_eq_ok h
      obtain ⟨todo4, -, h⟩ := bind_eq_ok h
      exact ⟨v3, todo4, fun _ s hs => undo_mark hm (.inr ⟨rfl, Layered.Nbe.vec_push hp⟩) hs, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      obtain ⟨todo4, -, h⟩ := bind_eq_ok h
      exact ⟨undo, todo4, fun hf => absurd hf Bool.false_ne_true, h⟩

/-- `b` writes only `a`'s dependency marks, undo log, worklist and string-package flag, and in a transaction every saved
frame's undo invariant at `a` holds at `b`. -/
def DepOnly (b a : parse.Input) : Prop :=
  ∃ (m : node_memo.NodeMemo Bool) (u : alloc.vec.Vec Usize) (todo : alloc.vec.Vec U32) (sp : Bool),
    b = { a with dependencies := m, dependency_undo := u, dep_todo := todo, string_package := sp }

structure UndoStep (b a : parse.Input) : Prop where
  shape : DepOnly b a
  undo : core.option.Option.is_some a.transaction = true → ∀ s, DepUndoOK a s → DepUndoOK b s

theorem UndoStep.transaction {a b : parse.Input} (h : UndoStep b a) : b.transaction = a.transaction := by
  obtain ⟨_, _, _, _, e⟩ := h.shape; rw [e]

theorem UndoStep.refl (a : parse.Input) : UndoStep a a := ⟨⟨_, _, _, _, rfl⟩, fun _ _ h => h⟩

theorem UndoStep.trans {a b c : parse.Input} (h₁ : UndoStep b a) (h₂ : UndoStep c b) : UndoStep c a :=
  ⟨by obtain ⟨m, u, t, sp, e₂⟩ := h₂.shape; obtain ⟨m1, u1, t1, sp1, e₁⟩ := h₁.shape; exact ⟨m, u, t, sp, by rw [e₂, e₁]⟩,
    fun ht s h => h₂.undo (by rw [h₁.transaction]; exact ht) s (h₁.undo ht s h)⟩

theorem UndoStep.marks {self : parse.Input} {m : node_memo.NodeMemo Bool} {u : alloc.vec.Vec Usize}
    (h : core.option.Option.is_some self.transaction = true →
      ∀ s, UndoAgainst s self.dependencies self.dependency_undo → UndoAgainst s m u) :
    UndoStep { self with dependencies := m, dependency_undo := u } self :=
  ⟨⟨_, _, _, _, rfl⟩, fun ht s hs => h ht s hs⟩

theorem UndoStep.todo (self : parse.Input) (v : alloc.vec.Vec U32) : UndoStep { self with dep_todo := v } self :=
  ⟨⟨_, _, _, _, rfl⟩, fun _ _ hs => hs⟩

theorem string_literal_support_undo {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : UndoStep self' self := by
  unfold parse.Input.string_literal_support at h
  unwind h
  all_goals (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ⟨⟨_, _, _, _, rfl⟩, fun _ _ hs => hs⟩)

/-- The plain dependency walk's worklist loop (`parse.rs:1677-1721`) writes only the dependency fields, and in a
transaction keeps every saved frame's undo invariant, on every outcome. -/
theorem dep_loop_undo :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input) out,
      parse.Input.check_dependencies_loop_loop todo self = Result.ok out →
      UndoStep out.2.1 self := by
  sorry

theorem mark_dependency_undo {self self' : parse.Input} {e : U32} {b : Bool}
    (h : parse.Input.mark_dependency self e = Result.ok (b, self')) : UndoStep self' self := by
  unfold parse.Input.mark_dependency at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  cases Result.ok_injective hi
  obtain ⟨⟨old, nm⟩, hm, h⟩ := bind_eq_ok h
  cases old with
  | true =>
    simp only at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact UndoStep.marks fun _ s hs => undo_mark hm (.inl ⟨rfl, rfl⟩) hs
  | false =>
    simp only at h
    split at h
    · rename_i htr
      simp only [lift, bind_ok] at h
      obtain ⟨v, hp, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact UndoStep.marks fun _ s hs => undo_mark hm (.inr ⟨rfl, Layered.Nbe.vec_push hp⟩) hs
    · rename_i htr
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact UndoStep.marks fun ht => absurd ht htr

theorem check_dependencies_loop_undo {self : parse.Input} {todo : alloc.vec.Vec U32}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (h : parse.Input.check_dependencies_loop self todo = Result.ok out) : UndoStep out.2.1 self := by
  unfold parse.Input.check_dependencies_loop at h
  exact dep_loop_undo _ _ _ h

/-- `Input::check_dependencies` (`parse.rs:1719-1738`) outside recording writes only the dependency fields, and in a
transaction keeps every saved frame's undo invariant, on every outcome. -/
theorem check_dependencies_undo {self self' : parse.Input} {e : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : self.recording_deps = false)
    (h : parse.Input.check_dependencies self e = Result.ok (r, self')) : UndoStep self' self := by
  unfold parse.Input.check_dependencies at h
  rw [ite_eq_right (by simp [hrec])] at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨n, -, h⟩ := bind_eq_ok h
  obtain ⟨nm, hnm, h⟩ := bind_eq_ok h
  have hcov : UndoStep { self with dependencies := nm } self :=
    UndoStep.marks (u := self.dependency_undo) fun _ s hs => ⟨hs.1, fun j => by rw [hs.2 j, memo_cover_flag hnm j]⟩
  obtain ⟨⟨b, self1⟩, hmd, h⟩ := bind_eq_ok h
  have hmk := mark_dependency_undo hmd
  have h1 := hcov.trans hmk
  cases b with
  | true =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact h1
  | false =>
    obtain ⟨⟨tk, v1⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨todo1, -, h⟩ := bind_eq_ok h
    obtain ⟨todo2, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨result, self2, todo3⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have h2 : UndoStep { self1 with dep_todo := v1 } self1 := UndoStep.todo self1 v1
    have h3 : UndoStep self2 { self1 with dep_todo := v1 } := check_dependencies_loop_undo hl
    have h4 : UndoStep { self2 with dep_todo := todo3 } self2 := UndoStep.todo self2 todo3
    exact ((h1.trans h2).trans h3).trans h4

/-- A dependency step keeps the frame. -/
theorem UndoStep.step {C : parse.Input → Prop} {U : U32 → Prop} (hC : CacheCongr C) {a b : parse.Input}
    (h : UndoStep b a) : StepFrame C C U b a := by
  sorry

/-- Reading the input's context keeps the frame, starting a track at the input. -/
theorem context_step {C : parse.Input → Prop} {U : U32 → Prop} {inp : parse.Input} {ctx : synthetic.Context}
    (h : parse.views.Input.context inp = Result.ok ctx) (hC : C inp → CacheTracked inp) :
    StepFrame C CacheTracked U inp inp := by
  sorry

end Layered.Session
