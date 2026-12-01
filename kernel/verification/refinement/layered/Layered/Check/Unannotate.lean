import Layered.Check.ExposeHead

/-!
# Stripping Gadget Annotations (`inductive::unannotated`)

`unannotated` peels leading applications of the block's gadget constants off a field domain: a unary
gadget `u a` becomes `a` and a binary gadget `b x y` becomes `x`. It reads the term store and
changes only the checker's gadget cache.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms

namespace Layered.Check

/-- `raw'` is `raw` with leading gadget annotations stripped. -/
inductive Unannotates (unary binary : List (Option U32)) : RawTerm → RawTerm → Prop
  | refl {r : RawTerm} : Unannotates unary binary r r
  | unary {n : U32} {us : List U32} {a r' : RawTerm} : some n ∈ unary →
      Unannotates unary binary a r' → Unannotates unary binary (.app (.const n us) a) r'
  | binary {n : U32} {us : List U32} {x y r' : RawTerm} : some n ∈ binary →
      Unannotates unary binary x r' → Unannotates unary binary (.app (.app (.const n us) x) y) r'

theorem contains_option_u32 {s : Slice (Option U32)} {x : Option U32}
    (h : core.slice.Slice.contains
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) s x = ok true) :
    x ∈ s.val := by
  unfold core.slice.Slice.contains at h
  generalize s.val = l at h
  induction l with
  | nil =>
    have h' : (ok false : Result Bool) = ok true := h
    cases Result.ok_injective h'
  | cons y l ih =>
    simp only [List.anyM] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      have hxy : x = y := by
        cases x <;> cases y <;>
          simp_all [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU32]
      exact hxy ▸ List.mem_cons_self
    | false => exact List.mem_cons_of_mem _ (ih h)

/-- `inductive::unannotated` loop (`inductive.rs:403-425`). -/
theorem unannotated_loop_ok :
    ∀ (t : term.Terms) (e : env.Environment) (c : synthetic.Context) (s : nbe.Store)
      (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec (Std.U32 × (Option Std.U32)))
      (v2 : alloc.vec.Vec (Std.U32 × Std.U32)) (t1 : table.Table nbe.V) (t2 : table.Table nbe.V)
      (v3 : alloc.vec.Vec (Option nbe.V)) (i : Std.U32) (b : Bool) (k : nbe.Known) (o : Option Bool)
      (b1 : Bool) (i1 : Std.U32) (i2 : Std.U32) (i3 : Std.U32) (b2 : limits.Budget)
      (a : nbe.reduction.Admission) (b3 : Bool) (i4 : Std.U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
      (o1 : Option Std.U32) (b4 : Bool) (g : inductive.Gadgets) (ty : Std.U32) (gadgets : inductive.Gadgets)
      (e1 : Std.U32) (r : U32),
      inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 g ty
        gadgets e1 = ok r →
      InMemoryArenaWF t.scope.nodes → ∀ raw, RawTermDenotes (arenaCell t.scope.nodes) e1 raw →
        ∃ raw', RawTermDenotes (arenaCell t.scope.nodes) r raw' ∧
          Unannotates gadgets.unary.val gadgets.binary.val raw raw' := by
  partial_induct inductive.unannotated_loop
  intro loop ih t e c s v v1 v2 t1 t2 v3 i b k o b1 i1 i2 i3 b2 a b3 i4 v4 o1 b4 g ty gadgets e1 r h
    hw raw hr
  have hstop : r = e1 → ∃ raw', RawTermDenotes (arenaCell t.scope.nodes) r raw' ∧
      Unannotates gadgets.unary.val gadgets.binary.val raw raw' := fun hre => ⟨raw, hre ▸ hr, .refl⟩
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at h
  simp only [lift, bind_ok] at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hcell := arena_index_cell hw hn
  rw [cast_usize_val] at hcell
  have hraw := raw_inv hcell hr
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  split at hs2
  · -- `App f a1`
    rename_i f a1
    simp only [RawOfNode] at hraw
    obtain ⟨rf, ra, rfl, hf, ha⟩ := hraw
    obtain ⟨n1, hn1, hs2⟩ := bind_eq_ok hs2
    have hcf := arena_index_cell hw hn1
    rw [cast_usize_val] at hcf
    have hrf := raw_inv hcf hf
    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
    split at hs3
    · -- `Const n2 _`
      rename_i n2 us
      simp only [RawOfNode] at hrf
      subst hrf
      obtain ⟨bb, hbb, hs3⟩ := bind_eq_ok hs3
      cases bb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs3
        cases Result.ok_injective hs3
        simp only [bind_ok] at hs2
        cases Result.ok_injective hs2
        simp only at h
        cases Result.ok_injective h
        exact hstop rfl
      | true =>
        simp only [↓reduceIte] at hs3
        cases Result.ok_injective hs3
        have hmem := contains_option_u32 hbb
        rw [Array.val_to_slice] at hmem
        simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hs2
        cases Result.ok_injective hs2
        simp only at h
        obtain ⟨raw', hr', hu⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hw _ ha
        exact ⟨raw', hr', .unary hmem hu⟩
    · -- `App g1 b5`
      rename_i g1 b5
      simp only [RawOfNode] at hrf
      obtain ⟨rg, rb, rfl, hg, hb⟩ := hrf
      obtain ⟨n2, hn2, hs3⟩ := bind_eq_ok hs3
      have hcg := arena_index_cell hw hn2
      rw [cast_usize_val] at hcg
      have hrg := raw_inv hcg hg
      obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
      split at hs4
      · rename_i n3 us
        simp only [RawOfNode] at hrg
        subst hrg
        obtain ⟨bb, hbb, hs4⟩ := bind_eq_ok hs4
        cases bb with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs4
          cases Result.ok_injective hs4
          simp only at hs3
          cases Result.ok_injective hs3
          simp only [bind_ok] at hs2
          cases Result.ok_injective hs2
          simp only at h
          cases Result.ok_injective h
          exact hstop rfl
        | true =>
          simp only [↓reduceIte] at hs4
          cases Result.ok_injective hs4
          have hmem := contains_option_u32 hbb
          rw [Array.val_to_slice] at hmem
          simp only at hs3
          cases Result.ok_injective hs3
          simp only [bind_ok, Aeneas.Std.uncurry_apply_pair] at hs2
          cases Result.ok_injective hs2
          simp only at h
          obtain ⟨raw', hr', hu⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hw _ hb
          exact ⟨raw', hr', .binary hmem hu⟩
      · cases Result.ok_injective hs4
        simp only at hs3
        cases Result.ok_injective hs3
        simp only [bind_ok] at hs2
        cases Result.ok_injective hs2
        simp only at h
        cases Result.ok_injective h
        exact hstop rfl
    · cases Result.ok_injective hs3
      simp only [bind_ok] at hs2
      cases Result.ok_injective hs2
      simp only at h
      cases Result.ok_injective h
      exact hstop rfl
  · cases Result.ok_injective hs2
    simp only at h
    cases Result.ok_injective h
    exact hstop rfl

/-- `inductive::unannotated` (`inductive.rs:403-425`): the result strips gadget annotations off the
domain, and only the checker's gadget cache changes. -/
theorem unannotated_ok {ck ck' : check.Checker} {ty e : U32} (hw : InMemoryArenaWF ck.en.t.scope.nodes)
    (h : inductive.unannotated ck ty = ok (e, ck')) :
    ∃ g : inductive.Gadgets, ck' = { ck with gadgets := some g } ∧
      ∀ raw, RawTermDenotes (arenaCell ck.en.t.scope.nodes) ty raw →
        ∃ raw', RawTermDenotes (arenaCell ck.en.t.scope.nodes) e raw' ∧
          Unannotates g.unary.val g.binary.val raw raw' := by
  unfold inductive.unannotated at h
  obtain ⟨⟨g, gadgets⟩, hg, h⟩ := bind_eq_ok h
  have hgg : gadgets = g := by
    split at hg
    · obtain ⟨g1, _, hg⟩ := bind_eq_ok hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hg)
      rfl
  subst hgg
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨gadgets, rfl, fun raw hraw => unannotated_loop_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ hr hw raw hraw⟩

#print axioms unannotated_ok

end Layered.Check
