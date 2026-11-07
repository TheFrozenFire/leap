import Proof.Terms.Reading
import Proof.Levels.Arena

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (arena_len arena_push)

namespace Kernel.Proof.Terms

private theorem checked_index {n : Usize} {i : U32}
    (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok i)) :
    i.val = n.val := by
  have hs := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n
  rw [h] at hs
  simp only [WP.spec_ok] at hs
  by_cases hn : n.val ≤ U32.max
  · obtain ⟨j, hj, hv⟩ := hs.1 hn
    cases core.result.Result.Ok.inj hj
    exact hv
  · have he := hs.2 (Nat.lt_of_not_ge hn)
    contradiction

/-- Appending stores the requested node and metadata at the same fresh handle. -/
theorem append_spec {s s' node metadata i}
    (h : scope_backend.Storage.append s node metadata = ok (i, s')) :
    i.val = (arenaData s.nodes).length ∧
      arenaData s'.nodes = arenaData s.nodes ++ [node] ∧
      arenaData s'.meta = arenaData s.meta ++ [metadata] := by
  unfold scope_backend.Storage.append at h
  obtain ⟨length, hl, h⟩ := bind_eq_ok h
  obtain ⟨converted, hc, h⟩ := bind_eq_ok h
  obtain ⟨index, hi, h⟩ := bind_eq_ok h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨metas, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases converted with
  | Err err => simp [core.result.Result.expect] at hi
  | Ok index' =>
    simp only [core.result.Result.expect] at hi
    cases Result.ok_injective hi
    exact ⟨(checked_index hc).trans (arena_len hl), arena_push hn, arena_push hm⟩

/-- Constructor append preserves every existing reading and realizes the immediate node expression. -/
theorem append_reads {t env locals node x metadata i s'}
    (hr : NodeReads t env locals node x)
    (h : scope_backend.Storage.append t.scope node metadata = ok (i, s')) :
    ReadingExtends t {t with scope := s'} env env ∧
      ExprReads {t with scope := s'} env locals i x := by
  obtain ⟨hi, hn, _⟩ := append_spec h
  have hg : ReadingExtends t {t with scope := s'} env env :=
    ⟨arenaExtends_of_prefix (by rw [hn]; exact List.prefix_append _ _), .refl _, .refl _⟩
  refine ⟨hg, (hr.mono hg).at ?_⟩
  change (arenaData s'.nodes)[i.val]? = some node
  rw [hn, hi]
  simp

end Kernel.Proof.Terms
