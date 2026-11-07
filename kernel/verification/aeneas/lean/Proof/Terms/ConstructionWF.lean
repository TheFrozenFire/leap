import Proof.Terms.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (arena_push arena_len)

namespace Kernel.Proof.Terms

/-- Free-local construction preserves the term store and its metadata invariant. -/
theorem free_variable_wf {t : term.Terms} {env locals var ty out}
    (hw : TermsWF t env locals) (hl : locals var = some ty)
    (h : scope_backend.Storage.free_variable t.scope var = ok out) :
    TermsWF {t with scope := out.2} env locals := by
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨cached, _, h⟩ := bind_eq_ok h
  obtain ⟨choice, hc, h⟩ := bind_eq_ok h
  cases choice with
  | inr pair =>
    cases Result.ok_injective h
    cases cached with
    | none => simp at hc
    | some index =>
      simp only [lift, bind_ok] at hc
      obtain ⟨old, ho, hc⟩ := bind_eq_ok hc
      obtain ⟨next, hn, hc⟩ := bind_eq_ok hc
      cases old with
      | none =>
        cases Result.ok_injective hn
        simp at hc
      | some old =>
        cases old <;> simp only [bind_ok] at hn
        all_goals try { cases Result.ok_injective hn; simp at hc }
        next found =>
          obtain ⟨choice, ht, hn⟩ := bind_eq_ok hn
          split at ht
          · next heq =>
            subst found
            cases Result.ok_injective ht
            simp only at hn
            cases Result.ok_injective hn
            simp only at hc
            cases Result.ok_injective hc
            exact hw
          · cases Result.ok_injective ht
            simp only [bind_ok] at hn
            cases Result.ok_injective hn
            simp at hc
  | inl _ =>
    simp only [lift, bind_ok] at h
    cases hfree : U32.checked_add var 1#u32 with
    | none => simp only [hfree, bind_ok] at h; cases Result.ok_injective h; exact hw
    | some bound =>
      rw [hfree] at h
      simp only [bind_ok] at h
      obtain ⟨length, hlen, h⟩ := bind_eq_ok h
      obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
      obtain ⟨index, hi, h⟩ := bind_eq_ok h
      cases converted with
      | Err err =>
        simp only [core.result.Result.ok, bind_ok] at hi
        cases Result.ok_injective hi
        cases Result.ok_injective h
        exact hw
      | Ok index' =>
        simp only [core.result.Result.ok] at hi
        cases Result.ok_injective hi
        obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
        obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
        obtain ⟨cache, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
        rw [hconv] at hs
        simp only [WP.spec_ok] at hs
        have he : index'.val = length.val := by
          by_cases hle : length.val ≤ U32.max
          · obtain ⟨j, hj, hv⟩ := hs.1 hle
            cases core.result.Result.Ok.inj hj
            exact hv
          · have := hs.2 (Nat.lt_of_not_ge hle)
            contradiction
        have hb := U32.checked_add_bv_spec var 1#u32
        rw [hfree] at hb
        exact hw.append_data (.free hl) trivial ⟨rfl, rfl, hb.2.1, rfl⟩
          (he.trans (arena_len hlen)) (arena_push hn) (arena_push hm)

instance (node : expr_ast.Node) (i : Nat) : Decidable (Earlier node i) := by
  cases node <;> simp only [Earlier] <;> infer_instance

/-- The generated child check is precisely topological well-formedness of the constructor. -/
@[simp] theorem children_before_spec (node : expr_ast.Node) (length : Usize) :
    verified_node_eq.children_before node length = ok (decide (Earlier node length.val)) := by
  cases node <;> simp [verified_node_eq.children_before, Earlier, lift, UScalar.lt_equiv]
  all_goals repeat' (split <;> simp_all)

/-- Hash-consing and allocation preserve topological storage and all metadata fields. -/
theorem storage_node_wf {t env locals node x leaf hints out}
    (hw : TermsWF t env locals)
    (hr : NodeReads t env locals node x)
    (hleaf : match node with
      | .Sort _ | .Const _ _ => leaf = storedHasLevelParam x
      | _ => True)
    (h : scope_backend.Storage.node t.scope node leaf hints = ok out) :
    TermsWF {t with scope := out.2} env locals := by
  unfold scope_backend.Storage.node at h
  split at h
  · next var heq =>
    cases hr with
    | free hl => exact free_variable_wf hw hl h
  · obtain ⟨length, hlen, h⟩ := bind_eq_ok h
    obtain ⟨fits, hfits, h⟩ := bind_eq_ok h
    cases fits with
    | false => cases Result.ok_injective h; exact hw
    | true =>
      have he : Earlier node (arenaData t.scope.nodes).length := by
        rw [children_before_spec] at hfits
        simpa [arena_len hlen] using hfits
      obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨choice, hc, h⟩ := bind_eq_ok h
      cases choice with
      | inr pair =>
        cases Result.ok_injective h
        cases hints with
        | false => simp at hc
        | true =>
          obtain ⟨includeBase, _, hc⟩ := bind_eq_ok hc
          obtain ⟨cachedLocal, hl, hc⟩ := bind_eq_ok hc
          cases cachedLocal with
          | some id =>
            cases Result.ok_injective hc
            exact hw
          | none =>
            cases includeBase with
            | false => simp at hc
            | true =>
              obtain ⟨base, hb, hc⟩ := bind_eq_ok hc
              cases base with
              | none => simp at hc
              | some id =>
                cases Result.ok_injective hc
                exact hw
      | inl _ =>
        obtain ⟨converted, hconv, h⟩ := bind_eq_ok h
        obtain ⟨index, hi, h⟩ := bind_eq_ok h
        cases converted with
        | Err err =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          cases Result.ok_injective h
          exact hw
        | Ok id =>
          simp only [core.result.Result.ok] at hi
          cases Result.ok_injective hi
          obtain ⟨metadata, hm, h⟩ := bind_eq_ok h
          cases metadata with
          | none => cases Result.ok_injective h; exact hw
          | some metadata =>
            obtain ⟨hint, _, h⟩ := bind_eq_ok h
            obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
            obtain ⟨metas, hmetas, h⟩ := bind_eq_ok h
            have hmeta := meta_of_spec hw.metadata hr hleaf hm
            have hid : id.val = (arenaData t.scope.nodes).length := by
              have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec length
              rw [hconv] at hs
              simp only [WP.spec_ok] at hs
              by_cases hle : length.val ≤ U32.max
              · obtain ⟨j, hj, hv⟩ := hs.1 hle
                cases core.result.Result.Ok.inj hj
                exact hv.trans (arena_len hlen)
              · have := hs.2 (Nat.lt_of_not_ge hle)
                contradiction
            cases hint with
            | none =>
              cases Result.ok_injective h
              exact hw.append_data hr he hmeta hid (arena_push hn) (arena_push hmetas)
            | some hint =>
              obtain ⟨interner, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact hw.append_data hr he hmeta hid (arena_push hn) (arena_push hmetas)

end Kernel.Proof.Terms
