import Proof.Native.FixedEval
import Proof.Terms.Memo

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

noncomputable section

set_option maxHeartbeats 1000000

/-- A checked finite-map update with the collection model's exact capacity. -/
def putMap (m : std.collections.hash.map.HashMap K V S A) (key : K) (value : V)
    (h : m.contents.entries.length + 1 ≤ Usize.max) :
    std.collections.hash.map.HashMap K V S A :=
  updated m (m.contents.put key value)
    (le_trans (Model.FiniteMap.put_length_le _ _ _) h)

/-- Lawful insertion has a successful, contents-explicit result whenever the
portable element bound holds; its allocation choice is preserved exactly. -/
theorem map_insert_eq {K V S A H : Type} {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {build : core.hash.BuildHasher S H} (heq : Model.EqSpec eqK)
    (m : std.collections.hash.map.HashMap K V S A) (key : K) (value : V)
    (h : m.contents.entries.length + 1 ≤ Usize.max) :
    std.collections.hash.map.HashMap.insert eqK hashK build m key value =
      ok (m.contents.lookup key, putMap m key value h) := by
  classical
  unfold std.collections.hash.map.HashMap.insert
  rw [Model.search_identity eqK heq]
  simp only [bind_ok]
  cases hf : m.contents.entries.find? (fun p => decide (p.1 = key)) with
  | none =>
    simp only [hf, Option.map_none, Model.FiniteMap.lookup]
    rw [withContents_eq _ _ (le_trans (Model.FiniteMap.put_length_le _ _ _) h)]
    simp only [bind_ok, putMap]
  | some entry =>
    have hk := Model.find_key _ _ _ hf
    simp only [hf, Option.map_some, Model.FiniteMap.lookup]
    rw [hk, withContents_eq _ _ (le_trans (Model.FiniteMap.put_length_le _ _ _) h)]
    simp only [bind_ok, putMap]

/-- A decidable equality dictionary computes the same erase operation as the
finite map's classical presentation. -/
theorem erase_entries_eq {K V : Type} (eq : K → K → Bool)
    (heq : ∀ a b, eq a b = true ↔ a = b) (m : Model.FiniteMap K V) (key : K) :
    (m.erase key).entries = m.entries.filter (fun p => !eq p.1 key) := by
  classical
  change m.entries.filter (fun p => decide (p.1 ≠ key)) = _
  apply congrArg (fun f => m.entries.filter f)
  funext p
  have h := heq p.1 key
  cases hx : eq p.1 key <;> simp_all

/-- Fixed map histories can be computed with a lawful Boolean comparison
without evaluating a classical choice of equality decisions. -/
theorem put_entries_eq {K V : Type} (eq : K → K → Bool)
    (heq : ∀ a b, eq a b = true ↔ a = b) (m : Model.FiniteMap K V) (key : K) (value : V) :
    (m.put key value).entries = (key, value) :: m.entries.filter (fun p => !eq p.1 key) := by
  simp only [Model.FiniteMap.put, erase_entries_eq eq heq]

theorem lookup_eq {K V : Type} (eq : K → K → Bool)
    (heq : ∀ a b, eq a b = true ↔ a = b) (m : Model.FiniteMap K V) (key : K) :
    m.lookup key = (m.entries.find? (fun p => eq p.1 key)).map Prod.snd := by
  classical
  unfold Model.FiniteMap.lookup
  apply congrArg (fun f => (m.entries.find? f).map Prod.snd)
  funext p
  have h := heq p.1 key
  cases hx : eq p.1 key <;> simp_all

end

end Kernel.Proof.Native.FixedEval
