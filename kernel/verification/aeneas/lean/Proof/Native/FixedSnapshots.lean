import Proof.Native.FixedInterner

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedEval

set_option maxHeartbeats 1000000

/-- A computable lookup in an insertion history, newest binding first. -/
def historyLookup (eq : K → K → Bool) (entries : List (K × V)) (key : K) : Option V :=
  (entries.find? (fun p => eq p.1 key)).map Prod.snd

/-- A proof-carrying view of the interner's contents and finite size. The raw
state retains the exact ownership and allocation choices of the model. -/
structure InternerSnapshot (K V : Type) (eq : K → K → Bool) where
  state : verified_interner.Interner K V
  entries : List (K × V)
  size : InternerBound state entries.length
  reads : ∀ key, internerLookup state key = historyLookup eq entries key

/-- Erasing the checked view returns the exact generated state. Keeping this
erasure opaque lets checked computation use the view without unfolding the
model's ownership choices. -/
@[cbv_opaque] def exposeInterner (s : InternerSnapshot K V eq) :
    verified_interner.Interner K V := s.state

noncomputable section

@[cbv_opaque] def insertSnapshot (s : InternerSnapshot K V eq) (key : K) (value : V)
    (heq : ∀ a b, eq a b = true ↔ a = b)
    (h : s.entries.length + 1 ≤ Usize.max) : InternerSnapshot K V eq where
  state := insertInterner s.state key value s.entries.length s.size h
  entries := (key, value) :: s.entries
  size := insertInterner_bound _ _ _ _ _ _
  reads query := by
    classical
    rw [insertInterner_lookup, s.reads]
    by_cases hq : query = key
    · subst query
      simp [historyLookup, (heq key key).mpr rfl]
    · have hn : eq key query = false := by
        cases hx : eq key query
        · rfl
        · exact False.elim (hq ((heq key query).mp hx).symm)
      simp [historyLookup, hq, hn]

theorem snapshot_get_eq {K V : Type} {eq : K → K → Bool}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {stableK : storage.StableHash K} {cloneK : core.clone.Clone K}
    (heq : Model.EqSpec eqK) (s : InternerSnapshot K V eq) (key : K) :
    verified_interner.Interner.get hashK eqK stableK cloneK (exposeInterner s) key =
      ok (historyLookup eq s.entries key) := by
  unfold exposeInterner
  rw [interner_get_eq (hashK := hashK) (stableK := stableK) (cloneK := cloneK) heq _ _ s.size.1]
  exact congrArg Result.ok (s.reads key)

theorem snapshot_insert_eq {K V : Type} {eq : K → K → Bool}
    {eqK : core.cmp.Eq K} {hashK : core.hash.Hash K}
    {stableK : storage.StableHash K} {cloneK : core.clone.Clone K}
    (heq : Model.EqSpec eqK) (hbool : ∀ a b, eq a b = true ↔ a = b)
    (s : InternerSnapshot K V eq) (key : K) (value : V)
    (h : s.entries.length + 1 ≤ Usize.max) :
    verified_interner.Interner.insert hashK eqK stableK cloneK (exposeInterner s) key value =
      ok (exposeInterner (insertSnapshot s key value hbool h)) := by
  exact interner_insert_eq heq s.state key value s.entries.length s.size h

def emptyMap (K V : Type) : InternerMap K V :=
  ⟨Model.FiniteMap.empty, 0#usize, by simp [Model.FiniteMap.empty]⟩

@[cbv_opaque] def emptySnapshot (K V : Type) (eq : K → K → Bool) : InternerSnapshot K V eq where
  state := ⟨⟨none, emptyMap K V, ⟨emptyMap K Unit⟩, 0#usize, none⟩, emptyMap K V, false⟩
  entries := []
  size := by simp [InternerBound, emptyMap, Model.FiniteMap.empty]
  reads key := by simp [internerLookup, emptyMap, Model.FiniteMap.lookup,
    Model.FiniteMap.empty, historyLookup]

@[cbv_eval] theorem emptySnapshot_entries (K V : Type) (eq : K → K → Bool) :
    (emptySnapshot K V eq).entries = [] := rfl

@[cbv_eval] theorem insertSnapshot_entries (s : InternerSnapshot K V eq)
    (key : K) (value : V) (heq : ∀ a b, eq a b = true ↔ a = b)
    (h : s.entries.length + 1 ≤ Usize.max) :
    (insertSnapshot s key value heq h).entries = (key, value) :: s.entries := rfl

theorem interner_default_eq (K V : Type) (eq : K → K → Bool) :
    verified_interner.Interner.Insts.CoreDefaultDefault.default K V =
      ok (exposeInterner (emptySnapshot K V eq)) := by
  simp only [verified_interner.Interner.Insts.CoreDefaultDefault.default,
    storage.Map.Insts.CoreDefaultDefault.default,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default, bind_ok, lift]
  rfl

end

end Kernel.Proof.Native.FixedEval
