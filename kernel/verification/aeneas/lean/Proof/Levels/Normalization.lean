import Proof.Levels.Choices

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Levels

/-- Every unshifted variable in a normalized polynomial remains undecided. -/
def PolyChoices (cs : List (U32 × Bool)) (xs : List Mono) : Prop :=
  ∀ p, (some p, 0#u32) ∈ xs → decision cs p = none

/-- Successful normalization preserves all natural readings; a requested split concerns an undecided variable. -/
def NormalizePost (source : verified_arena.Arena level_ast.Univ) (id : U32)
    (cs : List (U32 × Bool)) :
    Option (core.result.Result (alloc.vec.Vec Mono) U32) → Prop
  | none => True
  | some (.Err p) => decision cs p = none
  | some (.Ok poly) => poly.val ≠ [] ∧ PolyChoices cs poly.val ∧
      ∀ ρ n, ValueReads source (assignment cs ρ) id n → polyEval ρ poly.val = n

private def NodeValue (source : verified_arena.Arena level_ast.Univ) (ρ : U32 → Nat)
    (node : level_ast.Univ) (n : Nat) : Prop :=
  match node with
  | .Zero => n = 0
  | .Param p => n = ρ p
  | .Succ j => ∃ m, ValueReads source ρ j m ∧ n = m + 1
  | .Max j k => ∃ a b, ValueReads source ρ j a ∧ ValueReads source ρ k b ∧ n = max a b
  | .IMax j k => ∃ a b, ValueReads source ρ j a ∧ ValueReads source ρ k b ∧
      n = if b = 0 then 0 else max a b

private theorem value_node {source ρ id n node} (hr : ValueReads source ρ id n)
    (hi : (arenaData source)[id.val]? = some node) : NodeValue source ρ node n := by
  cases hr <;> simp_all [NodeValue] <;> grind

private theorem merge_choices {cs lhs rhs out}
    (hl : PolyChoices cs lhs.val) (hr : PolyChoices cs rhs.val)
    (h : verified_universe.merge lhs rhs = ok (some (), out)) : PolyChoices cs out.val := by
  have hm := (merge_loop_spec rhs lhs 0#usize out h).1
  intro p hp
  rcases hm _ hp with hp | hp
  · exact hl p hp
  · exact hr p (by simpa using hp)

/-- The generated normalizer is sound under every zero/positive branch assignment. -/
theorem normalize_spec (source : verified_arena.Arena level_ast.Univ) (cs : Slice (U32 × Bool))
    (hw : ArenaWF source) :
    ∀ id out, verified_universe.normalize source id cs = ok out →
      NormalizePost source id cs.val out := by
  partial_induct verified_universe.normalize
  intro f ih id out h
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hn' := arena_try_get hn hw
  simp only [U32.cast_Usize_val_eq] at hn'
  cases node with
  | none => cases Result.ok_injective h; trivial
  | some node =>
    simp only at h
    cases node with
    | Zero =>
      simp only at h
      cases Result.ok_injective h
      refine ⟨by simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val], ?_, ?_⟩
      · simp [PolyChoices, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val]
      · intro ρ n hr
        have hv := value_node hr hn'
        simpa [NodeValue, polyEval, monoEval, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val] using hv.symm
    | Param p =>
      simp only at h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      have hd' : d = decision cs.val p := by simpa using choice_lookup_spec cs p 0#usize d hd
      cases d with
      | none =>
        obtain ⟨poly, hp, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hp' := vec_push_val hp
        simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hp'
        refine ⟨by simp [hp'], ?_, ?_⟩
        · intro q hq
          simp only [hp', List.mem_singleton, Prod.mk.injEq, Option.some.injEq, and_true] at hq
          subst q
          exact hd'.symm
        · intro ρ n hr
          have hv := value_node hr hn'
          simpa [NodeValue, hp', polyEval, monoEval, assignment, ← hd'] using hv.symm
      | some bit =>
        cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        all_goals
          obtain ⟨poly, hp, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hp' := vec_push_val hp
          simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at hp'
          refine ⟨by simp [hp'], ?_, ?_⟩
        all_goals first
          | (solve | simp [PolyChoices, hp'])
          | intro ρ n hr
            have hv := value_node hr hn'
            simpa [NodeValue, hp', polyEval, monoEval, assignment, ← hd'] using hv.symm
    | Succ child =>
      simp only at h
      split at h
      · cases Result.ok_injective h; trivial
      · obtain ⟨r, hr, h⟩ := bind_eq_ok h
        have hi := ih child r hr
        cases r with
        | none => cases Result.ok_injective h; trivial
        | some r =>
          cases r with
          | Err p => cases Result.ok_injective h; exact hi
          | Ok poly =>
            simp only at h
            obtain ⟨⟨o, s⟩, hs, h⟩ := bind_eq_ok h
            cases o with
            | none => cases Result.ok_injective h; trivial
            | some u =>
              cases Result.ok_injective h
              have hi' := increment_spec hi.1 hs
              refine ⟨hi'.1, ?_, ?_⟩
              · intro p hp
                have := hi'.2.1 _ hp
                simp at this
              · intro ρ n hr
                obtain ⟨m, hm, rfl⟩ := value_node hr hn'
                simpa only [alloc.vec.Vec.val] using
                  (hi'.2.2 ρ).trans (congrArg (· + 1) (hi.2.2 ρ m hm))
    | Max a b =>
      simp only at h
      split at h
      · cases Result.ok_injective h; trivial
      · split at h
        · cases Result.ok_injective h; trivial
        · obtain ⟨r, hr, h⟩ := bind_eq_ok h
          have hi := ih a r hr
          cases r with
          | none => cases Result.ok_injective h; trivial
          | some r =>
            cases r with
            | Err p => cases Result.ok_injective h; exact hi
            | Ok left =>
              obtain ⟨r, hr, h⟩ := bind_eq_ok h
              have hi' := ih b r hr
              cases r with
              | none => cases Result.ok_injective h; trivial
              | some r =>
                cases r with
                | Err p => cases Result.ok_injective h; exact hi'
                | Ok right =>
                  obtain ⟨⟨o, result⟩, hm, h⟩ := bind_eq_ok h
                  cases o with
                  | none => cases Result.ok_injective h; trivial
                  | some u =>
                    cases Result.ok_injective h
                    have hm' := merge_loop_spec _ _ 0#usize _ hm
                    refine ⟨hm'.2.1 hi.1, merge_choices hi.2.1 (by simpa [alloc.vec.Vec.deref] using hi'.2.1) hm, ?_⟩
                    intro ρ n hr
                    obtain ⟨x, y, hx, hy, rfl⟩ := value_node hr hn'
                    simpa [alloc.vec.Vec.deref, hi.2.2 ρ x hx, hi'.2.2 ρ y hy] using hm'.2.2 ρ
    | IMax a b =>
      simp only at h
      split at h
      · cases Result.ok_injective h; trivial
      · split at h
        · cases Result.ok_injective h; trivial
        · obtain ⟨r, hr, h⟩ := bind_eq_ok h
          have hi := ih b r hr
          cases r with
          | none => cases Result.ok_injective h; trivial
          | some r =>
            cases r with
            | Err p => cases Result.ok_injective h; exact hi
            | Ok right =>
              obtain ⟨c, hc, h⟩ := bind_eq_ok h
              have hc' := classify_spec hc
              cases c with
              | Variable p =>
                cases Result.ok_injective h
                exact hi.2.1 p (by simpa [alloc.vec.Vec.deref] using hc')
              | Zero =>
                simp only at h
                cases Result.ok_injective h
                refine ⟨by simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val], by simp [PolyChoices, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val], ?_⟩
                intro ρ n hr
                obtain ⟨x, y, hx, hy, rfl⟩ := value_node hr hn'
                have hy' := hi.2.2 ρ y hy
                have hz := hc' ρ
                simp [alloc.vec.Vec.deref] at hz
                have : y = 0 := hy'.symm.trans hz
                simp [this, polyEval, monoEval, alloc.slice.Slice.into_vec, Std.Array.to_slice, Std.Array.make, alloc.vec.Vec.val]
              | Positive =>
                obtain ⟨r, hr, h⟩ := bind_eq_ok h
                have hi' := ih a r hr
                cases r with
                | none => cases Result.ok_injective h; trivial
                | some r =>
                  cases r with
                  | Err p => cases Result.ok_injective h; exact hi'
                  | Ok left =>
                    obtain ⟨⟨o, result⟩, hm, h⟩ := bind_eq_ok h
                    cases o with
                    | none => cases Result.ok_injective h; trivial
                    | some u =>
                      cases Result.ok_injective h
                      have hm' := merge_loop_spec _ _ 0#usize _ hm
                      refine ⟨hm'.2.1 hi'.1, merge_choices hi'.2.1 (by simpa [alloc.vec.Vec.deref] using hi.2.1) hm, ?_⟩
                      intro ρ n hr
                      obtain ⟨x, y, hx, hy, rfl⟩ := value_node hr hn'
                      have hy' := hi.2.2 ρ y hy
                      have hz := hc' ρ
                      simp [alloc.vec.Vec.deref, hy'] at hz
                      simp only [show y ≠ 0 by omega, ↓reduceIte]
                      simpa [alloc.vec.Vec.deref, hi'.2.2 ρ x hx, hy'] using hm'.2.2 ρ

end Kernel.Proof.Levels
