import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Issued checking scopes exclude the unchecked and scope-independent stamps. -/
def IssuedScopeBoundsBT (G : Ghost) : Prop :=
  ∀ s ps, G.scopes s = some ps → 0 < s ∧ s < anyScope

/-- Successful id allocation leaves room below both reserved upper ids. -/
theorem id_lt_stuckBT {n : Std.Usize} {i : Std.U32} (h : nbe.id n = ok i) :
    i.val < U32.max - 1 := by
  unfold nbe.id at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err => simp at h
  | Ok j =>
    obtain ⟨stuck, hstuck, h⟩ := bind_eq_ok h
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hsub := UScalar.sub_equiv core.num.U32.MAX 1#u32
    unfold nbe.STUCK at hstuck
    rw [hstuck] at hsub
    have hst : stuck.val = U32.max - 1 := by
      simpa [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits] using hsub.2.1
    simp only [massert] at hu
    split at hu
    · rename_i hlt
      change i.val < stuck.val at hlt
      rwa [hst] at hlt
    · simp at hu

/-- The fresh scope allocated by `Engine::new` is positive and below `ANY_SCOPE`. -/
theorem fresh_scope_boundsBT {n : Std.Usize} {i scope : Std.U32}
    (hi : nbe.id n = ok i) (hs : i + 1#u32 = ok scope) :
    0 < scope.val ∧ scope.val < anyScope := by
  have hb := id_lt_stuckBT hi
  have hadd := U32.add_spec (x := i) (y := 1#u32) (by scalar_tac)
  rw [hs, WP.spec_ok] at hadd
  have hany : anyScope = U32.max := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  rw [hany]
  change scope.val = i.val + 1 at hadd
  omega

/-- A full check supplies the inference cache evidence at the invariant's
issued checking scope. -/
theorem Inv.inferEvidence_checkedBT {W : World} {G : Ghost} {o : LocalOrigin} {Δ : Ctx}
    {names : verified_arena.Arena env.NameKey} {en : nbe.Engine}
    {σ : CEnv} {e : Std.U32} {τ : CVal} (hinv : Inv W G Δ names en)
    (h : AtOrigin G o Δ fun Δ' => InferD W Δ' .full σ e τ) :
    InferEvidence W G o Δ.scope σ e τ := by
  obtain ⟨hs, hpos, hlt⟩ := hinv.scope
  refine ⟨fun hz => by omega, fun ha => by omega, fun _ _ => ?_⟩
  exact ⟨Δ.params, hs, fun Δ' hc hp hsc ho => h Δ' hc ho hp hsc⟩

/-- The scope clause of the invariant holds for a freshly issued checking scope. -/
theorem fresh_scope_clauseBT {G : Ghost} {Δ : Ctx} {n : Std.Usize} {i scope : Std.U32}
    (hi : nbe.id n = ok i) (hs : i + 1#u32 = ok scope) (hΔ : Δ.scope = scope.val)
    (hissued : G.scopes Δ.scope = some Δ.params) :
    G.scopes Δ.scope = some Δ.params ∧ 0 < Δ.scope ∧ Δ.scope < anyScope := by
  exact ⟨hissued, hΔ ▸ (fresh_scope_boundsBT hi hs)⟩

/-- The unchecked cache stamp supplies exactly infer-only evidence. -/
theorem inferEvidence_zero_iffBT {W : World} {G : Ghost} {o : LocalOrigin}
    {σ : CEnv} {e : Std.U32} {τ : CVal} :
    InferEvidence W G o 0 σ e τ ↔ Evidence W G.locals o (.infer .io σ e τ) := by
  have hany : anyScope ≠ 0 := by
    simp [anyScope, nbe.ANY_SCOPE, core.num.U32.MAX, U32.rMax]
  constructor
  · exact fun h => h.1 rfl
  · intro h
    exact ⟨fun _ => h, fun hz => False.elim (hany hz.symm),
      fun hz => False.elim (hz rfl)⟩

/-- A successful finite-map search returns one of its stored entries. -/
theorem search_memBT {K V Q : Type} (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q)
    (q : Q) {xs : List (K × V)} {p : K × V}
    (h : Kernel.Model.FiniteMap.search borrow eq q xs = ok (some p)) : p ∈ xs := by
  induction xs with
  | nil => simp [Kernel.Model.FiniteMap.search] at h
  | cons x xs ih =>
    unfold Kernel.Model.FiniteMap.search at h
    obtain ⟨k, _, h⟩ := bind_eq_ok h
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · cases Option.some.inj (Result.ok_injective h)
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Scope entries supplied to engine creation contain ordinary checking scopes. -/
def StoreScopeBoundsBT (s : nbe.Store) : Prop :=
  ∀ p ∈ s.scopes.contents.entries, 0 < p.2.val ∧ p.2.val < anyScope

/-- Engine creation selects an ordinary issued scope, either from the scope
map or by successful fresh allocation. -/
theorem engine_new_scope_boundsBT {t nodes metas env s params unsafe_ partial_ en}
    (hb : StoreScopeBoundsBT s)
    (h : nbe.Engine.new t nodes metas env s params unsafe_ partial_ = ok en) :
    0 < en.scope.val ∧ en.scope.val < anyScope := by
  unfold nbe.Engine.new at h
  obtain ⟨len, _, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨next, hn, h⟩ := bind_eq_ok h
  have hnext := fresh_scope_boundsBT hi hn
  obtain ⟨ps, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨entry, back⟩, he, h⟩ := bind_eq_ok h
  have hentry : ∀ o, entry = .Occupied o → 0 < o.value.val ∧ o.value.val < anyScope := by
    unfold std.collections.hash.map.HashMap.entry at he
    obtain ⟨found, hf, he⟩ := bind_eq_ok he
    cases found with
    | none =>
      simp only at he
      split at he
      · cases Result.ok_injective he
        intro o ho
        cases ho
      · simp at he
    | some p =>
      cases Result.ok_injective he
      intro o ho
      cases ho
      exact hb p (search_memBT _ _ _ hf)
  obtain ⟨⟨scope, orBack⟩, ho, h⟩ := bind_eq_ok h
  obtain ⟨known, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases entry with
  | Occupied o =>
    simp only [std.collections.hash.map.Entry.or_insert] at ho
    cases Result.ok_injective ho
    exact hentry o rfl
  | Vacant o =>
    simp only [std.collections.hash.map.Entry.or_insert] at ho
    cases Result.ok_injective ho
    exact hnext

end Kernel.Proof.Nbe
