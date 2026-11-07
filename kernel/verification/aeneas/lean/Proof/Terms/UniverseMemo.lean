import Proof.Terms.Memo
import Proof.Terms.UniverseArgs

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Memo table used by whole-term universe instantiation. -/
abbrev UniverseMemo := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- Each universe-instantiation memo entry records a local-free source reading and its substitution under one parameter context. -/
def UniverseMemoWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (ps : List ConLeche.Name) (us : List ConLeche.Level)
    (memo : UniverseMemo) : Prop :=
  MemoWF (fun i r => ∃ x, ExprReads t env locals i x ∧ x.hasFvar = false ∧
    EvalExprReads t env locals r (x.instantiateLevelParams ps us)) memo

theorem UniverseMemoWF.mono {t t' env locals ps us memo}
    (hw : UniverseMemoWF t env locals ps us memo) (he : ReadingExtends t t' env env) :
    UniverseMemoWF t' env locals ps us memo := by
  intro i r hr
  obtain ⟨x, hx, hf, hy⟩ := hw i r hr
  exact ⟨x, hx.mono he, hf, hy.mono he⟩

/-- Memo lookup uses the same source reading and substitution as the traversal. -/
theorem UniverseMemoWF.sound {t env locals ps us memo i x r}
    (hw : UniverseMemoWF t env locals ps us memo) (hr : ExprReads t env locals i x)
    (h : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 memo i = ok (some r)) :
    EvalExprReads t env locals r (x.instantiateLevelParams ps us) := by
  obtain ⟨y, hy, _, hout⟩ := hw i r (map_get_entry u32_eq_spec h)
  rw [hr.functional hy]
  exact hout

/-- Recording a successful local-free substitution preserves the context's memo invariant. -/
theorem UniverseMemoWF.insert {t env locals ps us memo i x r old memo'}
    (hw : UniverseMemoWF t env locals ps us memo) (hr : ExprReads t env locals i x)
    (hf : x.hasFvar = false) (hout : EvalExprReads t env locals r (x.instantiateLevelParams ps us))
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo i r = ok (old, memo')) :
    UniverseMemoWF t env locals ps us memo' :=
  MemoWF.insert u32_eq_spec hw ⟨x, hr, hf, hout⟩ h

/-- Discarding cached instances establishes every substitution context. -/
theorem universe_memo_clear {t env locals ps us memo memo'}
    (h : std.collections.hash.map.HashMap.clear memo = ok memo') :
    UniverseMemoWF t env locals ps us memo' := memo_clear_wf h

end Kernel.Proof.Terms
