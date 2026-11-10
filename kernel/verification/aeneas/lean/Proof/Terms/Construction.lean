import Proof.Terms.Reading
import Proof.Levels.Arena

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (arena_len arena_push)

namespace Kernel.Proof.Terms

/-- The next node handle exists exactly below the reserved sentinel. -/
theorem next_index_some {len : Usize} {i : U32} :
    scope_backend.next_index len = ok (some i) ↔ len.val < U32.max ∧ i.val = len.val := by
  unfold scope_backend.next_index
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  split
  · next hle =>
    have hv := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U32) len (by scalar_tac)
    simp only [lift, WP.spec_ok] at hv
    simp only [bind_ok, core.result.Result.ok, core.option.Option.filter,
      scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once]
    simp only [bne_iff_ne]
    split
    · next hne =>
      simp only [ok.injEq, Option.some.injEq]
      constructor
      · intro he
        subst i
        have hb : (UScalar.cast .U32 len).val ≤ U32.max := by scalar_tac
        have hn : (UScalar.cast .U32 len).val ≠ U32.max := by
          simpa [UScalar.eq_equiv, U32.max_eq, U32.rMax] using hne
        exact ⟨by omega, hv⟩
      · intro ⟨_, hi⟩
        exact UScalar.eq_of_val_eq (hv.trans hi.symm)
    · next he =>
      simp only [ok.injEq]
      simp
      intro hlt _
      have hm : (UScalar.cast .U32 len).val = U32.max := by
        simpa [UScalar.eq_equiv, U32.max_eq, U32.rMax] using he
      omega
  · next hle =>
    simp only [bind_ok, core.result.Result.ok, core.option.Option.filter, ok.injEq]
    simp
    intro hlt _
    exact hle (by simpa using Nat.le_of_lt hlt)

/-- A full or oversized store has no next node handle. -/
theorem next_index_none {len : Usize} :
    scope_backend.next_index len = ok none ↔ U32.max ≤ len.val := by
  unfold scope_backend.next_index
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  split
  · next hle =>
    have hv := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U32) len (by scalar_tac)
    simp only [lift, WP.spec_ok] at hv
    simp only [bind_ok, core.result.Result.ok, core.option.Option.filter,
      scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once,
      bne_iff_ne]
    split
    · next hne =>
      have hn : len.val ≠ U32.max := by
        simpa [UScalar.eq_equiv, hv, U32.max_eq, U32.rMax] using hne
      simp
      have hb : len.val ≤ U32.max := by simpa using hle
      omega
    · next he =>
      have hm : len.val = U32.max := by
        simpa [UScalar.eq_equiv, hv, U32.max_eq, U32.rMax] using he
      simp [hm]
  · next hle =>
    have hb : ¬len.val ≤ U32.max := by simpa using hle
    simp only [bind_ok, core.result.Result.ok, core.option.Option.filter]
    simp
    omega

/-- Node allocation returns precisely the handle determined by the strict size bound. -/
@[step] theorem next_index_spec (len : Usize) :
    scope_backend.next_index len ⦃ result =>
      (∀ i, result = some i ↔ len.val < U32.max ∧ i.val = len.val) ∧
      (result = none ↔ U32.max ≤ len.val) ⦄ := by
  have total : ∃ result, scope_backend.next_index len = ok result := by
    unfold scope_backend.next_index
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
    split
    · simp only [bind_ok, core.result.Result.ok, core.option.Option.filter,
        scope_backend.next_index.closure.Insts.CoreOpsFunctionFnOnceTupleShared0U32Bool.call_once]
      split <;> exact ⟨_, rfl⟩
    · exact ⟨none, by simp [core.result.Result.ok, core.option.Option.filter]⟩
  obtain ⟨result, hr⟩ := total
  rw [hr, WP.spec_ok]
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [hr, ok.injEq] using (next_index_some (len := len) (i := i))
  · simpa only [hr, ok.injEq] using (next_index_none (len := len))

/-- Appending stores the requested node and metadata at the same fresh handle. -/
theorem append_spec {s s' node metadata i}
    (hw : BaseWF (alloc.sync.Arc.deref s.nodes.base))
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
  | none => simp [core.option.Option.expect] at hi
  | some index' =>
    simp only [core.option.Option.expect, Result.ofOption] at hi
    cases Result.ok_injective hi
    exact ⟨(next_index_some.mp hc).2.trans (arena_len hl hw), arena_push hn, arena_push hm⟩

/-- Appending syntax retains the immutable base representation. -/
theorem append_base_wf {s s' node metadata i}
    (hw : BaseWF (alloc.sync.Arc.deref s.nodes.base))
    (h : scope_backend.Storage.append s node metadata = ok (i, s')) :
    BaseWF (alloc.sync.Arc.deref s'.nodes.base) := by
  unfold scope_backend.Storage.append at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨nodes, hn, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact Levels.arena_push_base_wf hn hw

/-- Successful append allocates below the reserved node-index sentinel. -/
theorem append_index_below_max {s s' node metadata i}
    (h : scope_backend.Storage.append s node metadata = ok (i, s')) : i.val < U32.max := by
  unfold scope_backend.Storage.append at h
  obtain ⟨length, _, h⟩ := bind_eq_ok h
  obtain ⟨converted, hc, h⟩ := bind_eq_ok h
  obtain ⟨index, hi, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases converted with
  | none => simp [core.option.Option.expect] at hi
  | some index' =>
    simp only [core.option.Option.expect, Result.ofOption] at hi
    cases Result.ok_injective hi
    obtain ⟨hb, he⟩ := next_index_some.mp hc
    omega

/-- Constructor append preserves every existing reading and realizes the immediate node expression. -/
theorem append_reads {t env locals node x metadata i s'}
    (hw : BaseWF (alloc.sync.Arc.deref t.scope.nodes.base))
    (hr : NodeReads t env locals node x)
    (h : scope_backend.Storage.append t.scope node metadata = ok (i, s')) :
    ReadingExtends t {t with scope := s'} env env ∧
      ExprReads {t with scope := s'} env locals i x := by
  obtain ⟨hi, hn, _⟩ := append_spec hw h
  have hg : ReadingExtends t {t with scope := s'} env env :=
    ⟨arenaExtends_of_prefix (by rw [hn]; exact List.prefix_append _ _), .refl _, .refl _⟩
  refine ⟨hg, (hr.mono hg).at ?_⟩
  change (arenaData s'.nodes)[i.val]? = some node
  rw [hn, hi]
  simp

/-- Appending paired syntax and metadata preserves both arena representations.
The fresh-handle check bounds their common length below the address-space limit. -/
theorem append_arena_wf {s s' node metadata i}
    (hnw : ArenaWF s.nodes) (hmw : ArenaWF s.meta)
    (he : (arenaData s.nodes).length = (arenaData s.meta).length)
    (h : scope_backend.Storage.append s node metadata = ok (i, s')) :
    ArenaWF s'.nodes ∧ ArenaWF s'.meta := by
  have hb := append_index_below_max h
  have hi := (append_spec hnw.base h).1
  have hbound : (arenaData s.nodes).length < Usize.max := by
    have hmax : U32.max ≤ Usize.max := by scalar_tac
    omega
  unfold scope_backend.Storage.append at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, hn, h⟩ := bind_eq_ok h
  obtain ⟨_, hm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨Levels.ArenaWF.push hnw hn hbound,
    Levels.ArenaWF.push hmw hm (by simpa [← he] using hbound)⟩

end Kernel.Proof.Terms
