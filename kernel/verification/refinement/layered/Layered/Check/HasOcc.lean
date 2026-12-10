import Layered.Check.Uniform
import Layered.Check.EnvInsert

/-!
# Occurrences of a Block's Types

`inductive::has_occ` (`inductive.rs:58-83`) walks a term for a constant or projection owner among
`names`, or a literal whose support names meet them (ideas/inductive-admission.md §5). An accepted
walk that finds none certifies that the decoded term has no such occurrence.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- An occurrence of `names` in a term: a constant or projection owner in `names`, or a literal
whose support meets them. -/
inductive Occ (names : List U32) (natOcc strOcc : Prop) : RawTerm → Prop where
  | const {n : U32} {us : List U32} : n ∈ names → Occ names natOcc strOcc (.const n us)
  | projOwner {n i : U32} {s : RawTerm} : n ∈ names → Occ names natOcc strOcc (.proj n i s)
  | natLit {k : Nat} : natOcc → Occ names natOcc strOcc (.natLit k)
  | strLit {s : String} : strOcc → Occ names natOcc strOcc (.strLit s)
  | appF {f a : RawTerm} : Occ names natOcc strOcc f → Occ names natOcc strOcc (.app f a)
  | appA {f a : RawTerm} : Occ names natOcc strOcc a → Occ names natOcc strOcc (.app f a)
  | lamT {t b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.lam t b)
  | lamB {t b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.lam t b)
  | piT {t b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.pi t b)
  | piB {t b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.pi t b)
  | letT {t v b : RawTerm} : Occ names natOcc strOcc t → Occ names natOcc strOcc (.letE t v b)
  | letV {t v b : RawTerm} : Occ names natOcc strOcc v → Occ names natOcc strOcc (.letE t v b)
  | letB {t v b : RawTerm} : Occ names natOcc strOcc b → Occ names natOcc strOcc (.letE t v b)
  | projS {n i : U32} {s : RawTerm} : Occ names natOcc strOcc s → Occ names natOcc strOcc (.proj n i s)

/-- A node that is not itself an occurrence. -/
def NodeClean (names : List U32) (natClean strClean : Prop) : expr_ast.Node → Prop
  | .Const n _ => n ∉ names
  | .Proj n _ _ => n ∉ names
  | .Nat _ => natClean
  | .Str _ => strClean
  | _ => True

/-- A set of clean nodes closed under children. -/
def ClosedClean (N : Nat → Option expr_ast.Node) (clean : expr_ast.Node → Prop) (F : U32 → Prop) : Prop :=
  ∀ x, F x → ∃ n, N x.val = some n ∧ clean n ∧ ∀ c ∈ nodeChildren n, F c

theorem closedClean_no_occ {N : Nat → Option expr_ast.Node} {names : List U32} {natOcc strOcc : Prop}
    {F : U32 → Prop} (hF : ClosedClean N (NodeClean names (¬ natOcc) (¬ strOcc)) F) :
    ∀ {x : U32} {raw : RawTerm}, RawTermDenotes N x raw → F x → ¬ Occ names natOcc strOcc raw := by
  intro x raw hr
  induction hr with
  | bound hc => intro _ ho; cases ho
  | free hc => intro _ ho; cases ho
  | sort hc => intro _ ho; cases ho
  | const hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | const h => exact hcl h
  | app hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | appF h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | appA h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | lam hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | lamT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | lamB h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | pi hc _ _ ih1 ih2 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | piT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | piB h => exact ih2 (hch _ (by simp [nodeChildren])) h
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro hx ho
    obtain ⟨n, hn, -, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | letT h => exact ih1 (hch _ (by simp [nodeChildren])) h
    | letV h => exact ih2 (hch _ (by simp [nodeChildren])) h
    | letB h => exact ih3 (hch _ (by simp [nodeChildren])) h
  | proj hc _ ih =>
    intro hx ho
    obtain ⟨n, hn, hcl, hch⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with
    | projOwner h => exact hcl h
    | projS h => exact ih (hch _ (by simp [nodeChildren])) h
  | natLit hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | natLit h => exact hcl h
  | strLit hc =>
    intro hx ho
    obtain ⟨n, hn, hcl, -⟩ := hF _ hx
    rw [hc] at hn; cases hn
    cases ho with | strLit h => exact hcl h

theorem contains_val {names : Slice U32} {x : U32} {b : Bool}
    (h : core.slice.Slice.contains core.cmp.PartialEqU32 names x = Result.ok b) : b = decide (x ∈ names.val) := by
  rw [Leap.Refinement.Levels.slice_contains_u32_spec] at h
  exact (Result.ok_injective h).symm

private theorem literal_seen {ev : env.Environment} {lits : Slice Str}
    {names : Slice U32} {b : Bool} (h : inductive.literal_has_occ ev lits names = Result.ok b) :
    (inductive.literal_has_occ ev lits names = Result.ok true ↔ b = true) := by
  rw [h]
  exact ⟨fun e => (Result.ok_injective e), fun e => by rw [e]⟩

/-- The walk's invariant: every seen node is clean and its children are seen or still to visit. -/
def WalkOK (N : Nat → Option expr_ast.Node) (clean : expr_ast.Node → Prop)
    (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (todo : List U32) : Prop :=
  ∀ x, SetMem seen x → ∃ n, N x.val = some n ∧ clean n ∧ ∀ c ∈ nodeChildren n, SetMem seen c ∨ c ∈ todo

theorem vec_pop_spec {v v' : alloc.vec.Vec U32} {o : Option U32}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = Result.ok (o, v')) :
    (o = none ∧ v.val = []) ∨ ∃ e, o = some e ∧ v.val = v'.val ++ [e] := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rcases List.eq_nil_or_concat v.val with hv | ⟨l, e, hv⟩
  · exact .inl ⟨by rw [hv]; rfl, hv⟩
  · refine .inr ⟨e, by rw [hv]; simp, ?_⟩
    simp only [alloc.vec.Vec.from_val]
    rw [hv]
    simp

/-- The walk of `inductive::has_occ`. Every handle still to visit denotes a term: `view_node` reads a
`Const`/`Nat`/`Str` tag without decoding its payload, so a `TermStoreWF` store alone does not make each
visited leaf a `termCell`. The root's denotation supplies it, and each child's comes from its parent's. -/
private theorem has_occ_loop_ok {names : Slice U32} {t : term.Terms} {natLit strLit : Bool}
    (hw : TermStoreWF t.scope) :
    ∀ (todo : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (out : Bool × alloc.vec.Vec U32 ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global),
      inductive.has_occ_walk_loop names todo t seen natLit strLit = Result.ok out → out.1 = false →
      (∀ x ∈ todo.val, ∃ raw, RawTermDenotes (termCell t.scope) x raw) →
      WalkOK (termCell t.scope) (NodeClean names.val (¬ natLit = true) (¬ strLit = true))
        seen todo.val →
      ∃ F : U32 → Prop, (∀ x, SetMem seen x → F x) ∧ (∀ x ∈ todo.val, F x) ∧
        ClosedClean (termCell t.scope) (NodeClean names.val (¬ natLit = true) (¬ strLit = true)) F := by
  sorry

/-- `inductive::has_occ` (`inductive.rs:58-83`): a walk that finds no occurrence of `names`
certifies that the decoded term has none. -/
theorem has_occ_false {t : term.Terms} {ev : env.Environment} {e : U32}
    {names : Slice U32} {raw : RawTerm} (hw : TermStoreWF t.scope)
    (hr : RawTermDenotes (termCell t.scope) e raw)
    (h : inductive.has_occ t ev e names = Result.ok false) :
    ¬ Occ names.val (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true)
      (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true) raw := by
  sorry

#print axioms has_occ_false

end Layered.Check
