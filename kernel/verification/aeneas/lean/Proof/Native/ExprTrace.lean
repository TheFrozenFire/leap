import Proof.Native.UniverseSequence
import Proof.Terms.NodeEq

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A successful insertion into the expression comparison memo. -/
def ExprInsert (m : native.Match) (a b : U32) (fresh : Bool) (hs : std.collections.hash.set.HashSet (U32 × U32)
    rustc_hash.FxBuildHasher alloc.alloc.Global) : Prop :=
  std.collections.hash.set.HashSet.insert
    (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32)
    (Pair.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash)
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m.expressions (a, b) = ok (fresh, hs)

/-- The stored expression nodes compared at a trace node. -/
def ExprNodes (m : native.Match) (a b : U32) (u v : expr_ast.Node) : Prop :=
  verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.actual.scope.nodes
    (UScalar.cast .Usize a) = ok u ∧
  verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.reference.input.t.scope.nodes
    (UScalar.cast .Usize b) = ok v

/-- An append to the matcher's reference dependency worklist. -/
def DependencyPush (m : native.Match) (n : U32) (deps : alloc.vec.Vec U32) : Prop :=
  alloc.vec.Vec.push m.dependencies n = ok deps

/-- A successful finite expression comparison, with memo hits explicit.
Universe comparisons are finite traces, and every recursive expression pair
is checked before its enclosing node is closed. -/
inductive ExprTrace : native.Match → U32 → U32 → native.Match → Prop
  | hit {m a b hs} : ExprInsert m a b false hs →
      ExprTrace m a b {m with expressions := hs}
  | bound {m a b hs i} : ExprInsert m a b true hs → ExprNodes m a b (.Bound i) (.Bound i) →
      ExprTrace m a b {m with expressions := hs}
  | sort {m a b hs u v out} : ExprInsert m a b true hs → ExprNodes m a b (.Sort u) (.Sort v) →
      LevelTrace {m with expressions := hs} u v out → ExprTrace m a b out
  | const {m a b hs n k us vs deps out} : ExprInsert m a b true hs →
      ExprNodes m a b (.Const n us) (.Const k vs) → DependencyPush m k deps →
      native.Match.name m n k = ok true →
      (Spec.universeIds us).length = (Spec.universeIds vs).length →
      UniverseSequence {m with expressions := hs, dependencies := deps}
        ((Spec.universeIds us).zip (Spec.universeIds vs)) out → ExprTrace m a b out
  | app {m a b hs f x g y mid out} : ExprInsert m a b true hs →
      ExprNodes m a b (.App f x) (.App g y) →
      ExprTrace {m with expressions := hs} f g mid → ExprTrace mid x y out → ExprTrace m a b out
  | lam {m a b hs f x g y mid out} : ExprInsert m a b true hs →
      ExprNodes m a b (.Lam f x) (.Lam g y) →
      ExprTrace {m with expressions := hs} f g mid → ExprTrace mid x y out → ExprTrace m a b out
  | pi {m a b hs f x g y mid out} : ExprInsert m a b true hs →
      ExprNodes m a b (.Pi f x) (.Pi g y) →
      ExprTrace {m with expressions := hs} f g mid → ExprTrace mid x y out → ExprTrace m a b out
  | letE {m a b hs t x f u y g mid mid' out} : ExprInsert m a b true hs →
      ExprNodes m a b (.Let t x f) (.Let u y g) →
      ExprTrace {m with expressions := hs} t u mid → ExprTrace mid x y mid' →
      ExprTrace mid' f g out → ExprTrace m a b out
  | proj {m a b hs n k i x y deps out} : ExprInsert m a b true hs →
      ExprNodes m a b (.Proj n i x) (.Proj k i y) → DependencyPush m k deps →
      native.Match.name m n k = ok true →
      ExprTrace {m with expressions := hs, dependencies := deps} x y out → ExprTrace m a b out
  | nat {m a b hs n deps} : ExprInsert m a b true hs → ExprNodes m a b (.Nat n) (.Nat n) →
      (deps = m.dependencies ∨ ∃ k, DependencyPush m k deps) →
      ExprTrace m a b {m with expressions := hs, dependencies := deps}
  | str {m a b hs s} : ExprInsert m a b true hs → ExprNodes m a b (.Str s) (.Str s) →
      ExprTrace m a b {m with expressions := hs}

private theorem exprNodes_of_indices {m : native.Match} {a b u v}
    (ha : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.actual.scope.nodes
      (UScalar.cast .Usize a) = ok u)
    (hb : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.reference.input.t.scope.nodes
      (UScalar.cast .Usize b) = ok v) : ExprNodes m a b u v := ⟨ha, hb⟩

/-- Operational node reads agree with logical slots under the input invariant. -/
theorem ExprNodes.reads {m a b u v} (h : ExprNodes m a b u v) (storage : MatchStorage m) :
    (Spec.arenaData m.actual.scope.nodes)[a.val]? = some u ∧
    (Spec.arenaData m.reference.input.t.scope.nodes)[b.val]? = some v := by
  have hca : (UScalar.cast .Usize a).val = a.val := by scalar_tac
  have hcb : (UScalar.cast .Usize b).val = b.val := by scalar_tac
  exact ⟨by simpa only [hca] using Levels.arena_get h.1 storage.actualNodes,
    by simpa only [hcb] using Levels.arena_get h.2 storage.referenceNodes⟩

private theorem changed_name_true {m : native.Match} {deps hs n k yes}
    (h : native.Match.name {m with expressions := hs, dependencies := deps} n k = ok yes)
    (hy : yes = true) : native.Match.name m n k = ok true := by
  simpa only [native.Match.name, hy] using h

private theorem argument_lengths {us vs sa sb}
    (ha : expr_ast.universe_args.UniverseArgs.as_slice us = ok sa)
    (hb : expr_ast.universe_args.UniverseArgs.as_slice vs = ok sb)
    (h : ¬(sa.len != sb.len) = true) :
    (Spec.universeIds us).length = (Spec.universeIds vs).length := by
  have hl : sa.val.length = sb.val.length := by scalar_tac
  simpa only [Terms.universe_args_slice ha, Terms.universe_args_slice hb] using hl

private theorem argument_sequence {us vs sa sb m out}
    (ha : expr_ast.universe_args.UniverseArgs.as_slice us = ok sa)
    (hb : expr_ast.universe_args.UniverseArgs.as_slice vs = ok sb)
    (ht : UniverseSequence m (universePairs ⟨⟨sa, 0⟩, ⟨sb, 0⟩⟩) out) :
    UniverseSequence m ((Spec.universeIds us).zip (Spec.universeIds vs)) out := by
  simpa only [universePairs, List.drop_zero,
    Terms.universe_args_slice ha, Terms.universe_args_slice hb] using ht

private theorem bigUint_val_injective {x y : num_bigint.biguint.BigUint}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Every successful generated expression comparison has a finite trace.
The trace records the comparison's actual memo operations, not an assumed
semantic invariant for the pair inserted before recursion. -/
theorem match_expr_trace : ∀ m a b out,
    native.Match.expr m a b = ok (true, out) → ExprTrace m a b out := by
  partial_induct native.Match.expr
  intro rec ih m a b out h
  dsimp only at h
  obtain ⟨⟨fresh, hs⟩, hinsert, h⟩ := bind_eq_ok h
  cases fresh with
  | false =>
    try simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact .hit hinsert
  | true =>
    simp only [↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hn := exprNodes_of_indices hu hv
    repeat' first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc, core.slice.Slice.iter,
        core.iter.traits.iterator.Iterator.zip.trait_default,
        core.iter.traits.iterator.Iterator.zip.default,
        core.iter.traits.collect.IntoIterator.Blanket,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter, alloc.sync.Arc.eq,
        num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq,
        alloc.string.String.Insts.CoreCmpPartialEqString.eq] at h
    | split at h
    | (guard_cursor_bind h
       have hsplit := bind_eq_ok h
       clear h
       obtain ⟨value, hr, h⟩ := hsplit
       first
       | (have ht := fun (hb : value.1 = true) => ih _ _ _ value.2
           (by simpa only [← hb, Prod.eta] using hr))
       | (have hl := fun (hb : value.1 = true) => match_level_trace _ _ _ value.2
           (by simpa only [← hb, Prod.eta] using hr))
       | skip)
    all_goals first
    | (have ht' := ih _ _ _ _ h
       first
       | exact .app hinsert hn (by solve_by_elim (maxDepth := 3)) ht'
       | exact .lam hinsert hn (by solve_by_elim (maxDepth := 3)) ht'
       | exact .pi hinsert hn (by solve_by_elim (maxDepth := 3)) ht')
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨htrue, rfl⟩ := h
       first
       | (have he : _ = _ := of_decide_eq_true (by simpa only [core.cmp.impls.PartialEqU32.eq] using htrue)
          subst_vars
          exact .bound hinsert hn)
       | exact .sort hinsert hn (by apply hl; exact htrue)
       | exact .letE hinsert hn (by solve_by_elim (maxDepth := 3)) (by solve_by_elim (maxDepth := 3))
           (by solve_by_elim (maxDepth := 3))
       | (have hnp : ExprNodes m a b (.Proj _ _ _) (.Proj _ _ _) := hn
          have hidx := of_decide_eq_true (show core.cmp.impls.PartialEqU32.eq _ _ = true from by assumption)
          subst_vars
          exact .proj hinsert hn (by assumption)
            (by apply changed_name_true <;> first | assumption | rfl) (by solve_by_elim (maxDepth := 3)))
       | (have he := bigUint_val_injective (of_decide_eq_true htrue)
          subst_vars
          apply ExprTrace.nat hinsert hn
          first | exact Or.inl rfl | exact Or.inr ⟨_, by assumption⟩)
       | (have he := beq_iff_eq.mp htrue
          subst_vars
          exact .str hinsert hn)
       | (apply ExprTrace.const hinsert hn (by assumption)
            (by apply changed_name_true <;> first | assumption | rfl)
          · apply argument_lengths <;> assumption
          · apply argument_sequence (by assumption) (by assumption)
            apply match_expr_loop_sequence
            assumption)
       | contradiction)

end Kernel.Proof.Native
