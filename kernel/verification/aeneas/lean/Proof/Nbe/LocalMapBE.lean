import Proof.Nbe.AllocateLocalBE
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- The primitive context/index/type/value comparison used by local identities. -/
abbrev localKeyEq := TupleWVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32
  (core.option.Option.Insts.CoreCmpEq core.cmp.EqU32)

/-- Local-id keys compare all four primitive components exactly. -/
theorem local_key_eq_spec : Model.EqSpec localKeyEq := by
  intro x y
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp only [localKeyEq, TupleWVUT.Insts.CoreCmpEq, TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT,
    TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq, core.cmp.impls.PartialEqU32.eq, bind_ok]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  cases d <;> cases d' <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU32.eq]

/-- A lawful identity-key lookup equals the finite-map reading, including misses. -/
theorem map_get_lookup {K V S A H : Type} {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heq : Model.EqSpec eqK)
    {memo : std.collections.hash.map.HashMap K V S A} {key value}
    (h : std.collections.hash.map.HashMap.get eqK hashK build
      (core.borrow.Borrow.Blanket K) hashK eqK memo key = ok value) :
    Model.FiniteMap.lookup memo.contents key = value := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [show core.borrow.Borrow.Blanket K = ⟨fun k => ok k⟩ from rfl,
    Model.search_identity eqK heq] at h
  simpa only [Model.FiniteMap.lookup, bind_ok, Result.ok.injEq] using h

end Kernel.Proof.Nbe
