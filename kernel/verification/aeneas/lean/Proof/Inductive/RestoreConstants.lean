import Proof.Inductive.RestorationReading
import Proof.Terms.UniverseArgs

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Copying universe arguments retains their slice order after an existing accumulator. -/
theorem universe_from_slice_loop (values : Slice U32) :
    ∀ copied i out,
      expr_ast.universe_args.UniverseArgs.from_slice_loop values copied i = ok out →
      out.val = copied.val ++ values.val.drop i.val := by
  partial_induct expr_ast.universe_args.UniverseArgs.from_slice_loop
  intro rec ih copied i out h
  dsimp only at h
  split at h
  · next available =>
    obtain ⟨value, indexed, h⟩ := bind_eq_ok h
    obtain ⟨next, push, h⟩ := bind_eq_ok h
    obtain ⟨j, increment, h⟩ := bind_eq_ok h
    have boundIndex : i.val < values.val.length := by scalar_tac
    have element := Slice.index_usize_spec values i (by scalar_tac)
    rw [indexed, WP.spec_ok] at element
    have step := UScalar.add_equiv i 1#usize
    rw [increment] at step
    simp only [Result.match.ok, show (1#usize : Usize).val = 1 from rfl] at step
    rw [ih _ _ _ h, Levels.vec_push_val push, step.2.1,
      List.drop_eq_getElem_cons boundIndex]
    simpa only [List.append_assoc, List.singleton_append, List.get_eq_getElem] using
      congrArg (fun x => copied.val ++ x :: values.val.drop (i.val + 1)) element
  · cases Result.ok_injective h
    have exhausted : values.val.length ≤ i.val := by scalar_tac
    simp only [List.drop_eq_nil_iff.mpr exhausted, List.append_nil]

/-- The term-universe argument wrapper copies its input slice without changing any handle. -/
theorem universe_from_slice {values args}
    (h : term.universe_args values = ok args) : universeIds args = values.val := by
  unfold term.universe_args expr_ast.universe_args.UniverseArgs.from_slice at h
  obtain ⟨copied, copy, h⟩ := bind_eq_ok h
  rw [Terms.universe_args_new h, universe_from_slice_loop values _ _ _ copy]
  simp [alloc.vec.Vec.new]

/-- Constructing a named constant preserves every term-store invariant and reads at the supplied universe instance. -/
theorem constant_reading {terms terms' environment locals key nm levels us result}
    (names : Levels.NamesInjective environment.name_keys)
    (invariant : Terms.StoreInvariant terms environment locals)
    (nameRead : CNameReads environment key nm)
    (levelReads : List.Forall₂ (LevelReads environment.name_keys terms.u.levels) levels.val us)
    (h : term.Terms.constant terms key levels = ok (result, terms')) :
    Terms.StoreInvariant terms' environment locals ∧
    ReadingExtends terms terms' environment environment ∧
    ExprReads terms' environment locals result (.const nm us) := by
  unfold term.Terms.constant at h
  obtain ⟨arguments, argumentCall, h⟩ := bind_eq_ok h
  obtain ⟨ln, hn, rfl⟩ := nameRead
  have reading : Terms.NodeReads terms environment locals (.Const key arguments)
      (.const (ConLeche.Name.ofLeanName ln) us) :=
    .const hn (by simpa only [universe_from_slice argumentCall] using levelReads)
  exact ⟨invariant.node names reading h, Terms.node_spec invariant.terms.nodes reading h⟩

end Kernel.Proof.Inductive
