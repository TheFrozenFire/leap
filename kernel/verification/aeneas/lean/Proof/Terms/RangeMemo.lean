import Proof.Terms.Memo
import Proof.Terms.PublicConstruction
import Proof.Terms.EvalConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- Inclusive local-id range abstraction with the highest local becoming the innermost bound variable. -/
def abstractRange (lo hi depth : U32) (x : ConLeche.Expr) : ConLeche.Expr :=
  x.abstractRange lo.val (hi.val + 1 - lo.val) depth.val

/-- The free-local range justifies skipping abstraction below its lower endpoint. -/
theorem abstractRange_closed {x : ConLeche.Expr} {lo hi depth : U32}
    (h : x.fvarRange ≤ lo.val) : abstractRange lo hi depth x = x := by
  unfold abstractRange
  generalize hk : hi.val + 1 - lo.val = count
  generalize hd : depth.val = cursor
  clear hk hd
  induction x generalizing cursor <;> simp_all [ConLeche.Expr.fvarRange, ConLeche.Expr.abstractRange]
  all_goals omega

/-- Pair-key equality compares both primitive expression handles exactly. -/
theorem u32_pair_eq_spec : Model.EqSpec (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) := by
  intro a b
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqU32.eq]
  split <;> simp_all

/-- The local memo table for an abstraction-range traversal. -/
abbrev RangeMemo := std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- An abstraction memo records a source reading and the result at that source's traversal depth. -/
def RangeMemoWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (lo hi : U32) (memo : RangeMemo) : Prop :=
  MemoWF (fun key r => ∃ x, ExprReads t env locals key.1 x ∧
    ExprReads t env locals r (abstractRange lo hi key.2 x)) memo

theorem RangeMemoWF.mono {t t' env locals lo hi memo}
    (hw : RangeMemoWF t env locals lo hi memo) (he : ReadingExtends t t' env env) :
    RangeMemoWF t' env locals lo hi memo := by
  intro key r hr
  obtain ⟨x, hx, hy⟩ := hw key r hr
  exact ⟨x, hx.mono he, hy.mono he⟩

theorem RangeMemoWF.sound {t env locals lo hi memo e depth x r}
    (hw : RangeMemoWF t env locals lo hi memo) (hr : ExprReads t env locals e x)
    (h : std.collections.hash.map.HashMap.get (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket (U32 × U32))
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) memo (e, depth) = ok (some r)) :
    ExprReads t env locals r (abstractRange lo hi depth x) := by
  obtain ⟨y, hy, hout⟩ := hw (e, depth) r (map_get_entry u32_pair_eq_spec h)
  rw [hr.functional hy]
  exact hout

theorem RangeMemoWF.insert {t env locals lo hi memo e depth x r old memo'}
    (hw : RangeMemoWF t env locals lo hi memo) (hr : ExprReads t env locals e x)
    (hout : ExprReads t env locals r (abstractRange lo hi depth x))
    (h : std.collections.hash.map.HashMap.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
      (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher memo (e, depth) r = ok (old, memo')) :
    RangeMemoWF t env locals lo hi memo' :=
  MemoWF.insert u32_pair_eq_spec hw ⟨x, hr, hout⟩ h

end Kernel.Proof.Terms
