import Proof.Terms.Reachable
import Proof.Terms.HintPreservation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

set_option maxHeartbeats 800000

namespace Kernel.Proof.Terms

/-- The fast export importer appends applications and binders with the same metadata as construction. Its caller supplies syntax without free locals, as required by the fixed zero free-local range. -/
theorem import_compound_append_spec {t t' env locals node x result}
    (hw : TermsWF t env locals) (hr : NodeReads t env locals node x) (hf : x.hasFvar = false)
    (h : term.Terms.import_compound t node = ok (result, t')) :
    ∃ metadata, scope_backend.Storage.append t.scope node metadata = ok (result, t'.scope) ∧
      MetaReads metadata x ∧ Earlier node (arenaData t.scope.nodes).length ∧
      (∀ var, node ≠ expr_ast.Node.Free var) ∧ t' = {t with scope := t'.scope} := by
  have hfree : x.fvarRange = 0 := by
    simpa [ConLeche.Expr.hasFvar_eq_false_iff] using hf
  cases hr with
  | app ha hb | lam ha hb | pi ha hb =>
    simp only [term.Terms.import_compound, lift, bind_ok] at h
    obtain ⟨a, ham, h⟩ := bind_eq_ok h
    obtain ⟨b, hbm, h⟩ := bind_eq_ok h
    have hA := hw.metadata.index hw.metas ha ham
    have hB := hw.metadata.index hw.metas hb hbm
    obtain ⟨mb, hmb, h⟩ := bind_eq_ok h
    obtain ⟨loose, hl, h⟩ := bind_eq_ok h
    obtain ⟨mask, hm, h⟩ := bind_eq_ok h
    have hmask : mask.bv = joinMask a.mask.bv mb.bv := by
      apply union_spec
      exact hm
    have hboundA := (List.getElem?_eq_some_iff.mp (exprReads_node ha).choose_spec.1).1
    have hboundB := (List.getElem?_eq_some_iff.mp (exprReads_node hb).choose_spec.1).1
    cases hp : a.polymorphic <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    all_goals
      obtain ⟨⟨_, next⟩, hs, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine ⟨_, hs, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩
      · first
        | simpa [ConLeche.Expr.bvarBound, hA.loose, hB.loose] using scope_join_spec hl
        | simpa [ConLeche.Expr.bvarBound, hA.loose, hB.loose] using binder_bound_spec hl
      · first
        | have he : b.mask = mb := by simpa using hmb
          simpa [storedMask, ← he, hA.mask, hB.mask] using hmask
        | have hu : scope_backend.under b.mask = ok mb := by
            unfold scope_backend.under
            split <;> simp_all
          simpa [storedMask, hA.mask, hB.mask, under_spec hu] using hmask
      · exact hfree.symm
      · simp [storedHasLevelParam, ← hA.polymorphic, ← hB.polymorphic, hp]
      · exact ⟨hboundA, hboundB⟩
      · intro var; simp
  | bound | free _ | sort _ | const _ _ | letE _ _ _ | proj _ _ | nat _ | str =>
    simp only [term.Terms.import_compound, bind_fail] at h
    simp at h

/-- Public compound import is a reachable-store transition and preserves every persistent cache. -/
theorem StoreReachable.import_compound {t t' env locals node x result}
    (hi : Kernel.Proof.Levels.NamesInjective env.name_keys) (hr : StoreReachable env locals t)
    (hn : NodeReads t env locals node x) (hf : x.hasFvar = false)
    (h : term.Terms.import_compound t node = ok (result, t')) : StoreReachable env locals t' := by
  obtain ⟨metadata, hs, hm, he, hfree, ht⟩ := import_compound_append_spec (hr.invariant hi).terms hn hf h
  rw [ht]
  exact hr.append hn hfree he hm hs

/-- The export importer preserves canonical construction representatives while permitting duplicate imported handles. -/
theorem CanonicalRepresentative.import_compound {t t' env locals node x result canonical index}
    (hw : TermsWF t env locals) (hr : NodeReads t env locals node x) (hf : x.hasFvar = false)
    (hc : CanonicalRepresentative t.scope canonical index)
    (h : term.Terms.import_compound t node = ok (result, t')) : CanonicalRepresentative t'.scope canonical index := by
  obtain ⟨_, hs, _, _, _, _⟩ := import_compound_append_spec hw hr hf h
  exact hc.hint_frame (append_hint_frame hs) (append_node_arena_wf hw.nodes hs)

end Kernel.Proof.Terms
