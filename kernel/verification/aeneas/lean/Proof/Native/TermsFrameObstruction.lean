import Proof.Native.PackageMatching
import Proof.Native.Authorization
import Proof.Inductive.Needs

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Backward authorization preservation without requiring the source store to contain the declaration syntax. -/
def UnrestrictedNativeTermsFrame : Prop :=
  ∀ (t t' : term.Terms) (e : env.Environment) n,
    Spec.arenaData t.scope.nodes <+: Spec.arenaData t'.scope.nodes →
    Spec.arenaData t.u.levels <+: Spec.arenaData t'.u.levels →
    native.authorized t' e n = ok true → native.authorized t e n = ok true

/-- A successful expression comparison starting from an empty memo reads its actual root node. -/
theorem ExprTrace.root_node {m out : native.Match} {a b}
    (h : ExprTrace m a b out) (empty : cacheKeys m.expressions = []) :
    ∃ node, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index m.actual.scope.nodes
      (UScalar.cast .Usize a) = ok node := by
  cases h with
  | hit hi =>
    have fresh := (cache_insert_keys Terms.u32_pair_eq_spec hi).1.mpr
      (by simp [empty])
    cases fresh
  | bound _ hn | sort _ hn _ | const _ hn _ _ _ _ | app _ hn _ _
  | lam _ hn _ _ | pi _ hn _ _ | letE _ hn _ _ _ | proj _ hn _ _ _
  | nat _ hn _ | str _ hn => exact ⟨_, hn.1⟩

/-- Authorization checks the type of a declaration, so its actual expression arena is nonempty. -/
theorem authorized_nodes_nonempty {t : term.Terms} {e : env.Environment} {n : U32}
    (storage : Spec.ArenaWF t.scope.nodes)
    (h : native.authorized t e n = ok true) : Spec.arenaData t.scope.nodes ≠ [] := by
  obtain ⟨_, _, reference, _, _, matched⟩ := authorized_embedded h
  obtain ⟨_, root, members, _, _, member, checked⟩ := matches_checked_package matched
  obtain ⟨out, declaration, _, _⟩ := checked root member
  obtain ⟨_, actual, expected, memo, typed, _, _, _, _, _, empty, _, _, _, _, compared, _⟩ :=
    declaration
  obtain ⟨node, read⟩ := (match_expr_trace _ _ _ _ compared).root_node empty
  have slot := Levels.arena_get read storage
  intro hn
  simp [declarationMatcher, hn] at slot

/-- Backward authorization preservation over arbitrary arena prefixes would forbid every successful authorization: the same declaration environment can be paired with an empty source expression arena. -/
theorem nativeTermsFrame_iff_no_authorization :
    UnrestrictedNativeTermsFrame ↔
      ∀ (t : term.Terms) (e : env.Environment) (n : U32), native.authorized t e n ≠ ok true := by
  constructor
  · intro frame t e n authorized
    let empty : term.Terms :=
      {t with scope := {t.scope with nodes :=
        {base := {values := alloc.vec.Vec.new _, len := 0#usize, flat := none},
          tail := alloc.vec.Vec.new _, «private» := false}}}
    have nodes : Spec.arenaData empty.scope.nodes = [] := rfl
    have before := frame empty t e n (by rw [nodes]; exact List.nil_prefix)
      List.prefix_rfl authorized
    have valid : Spec.ArenaWF empty.scope.nodes := by
      refine ⟨⟨rfl, True.intro⟩, ?_⟩
      simp [nodes]
    exact authorized_nodes_nonempty valid before nodes
  · intro never t t' e n _ _ authorized
    exact False.elim (never t' e n authorized)

end Kernel.Proof.Native
