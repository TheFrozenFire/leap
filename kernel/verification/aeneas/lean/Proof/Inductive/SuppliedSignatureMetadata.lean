import Proof.Inductive.SuppliedUniverseGuard
import Proof.Inductive.SuppliedMetadata
import Proof.Inductive.MetadataComparison
import Proof.Inductive.IteratorFind

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Supplied and generated recursors agree on ordered group membership, safety, universe arity, all argument counts, the K-like flag, and the constructor and field count of every rule. Parent names are supplied by the generated package during installation. -/
def SuppliedMetadataAgrees (actual : inductive.Rec) (expected : env.Decl)
    (names : List U32) : Prop :=
  actual.all.val = names ∧ actual.d.unsafe_ = false ∧ expected.name = actual.d.name ∧
  actual.d.params.val.length = expected.params.val.length ∧
  ∃ np ni nm minors ar er k parent expectedParent,
    actual.d.kind = .Recursor np ni nm minors ar k parent ∧
    expected.kind = .Recursor np ni nm minors er k expectedParent ∧
    List.Forall₂ (fun a e => a.ctor = e.ctor ∧ a.nfields = e.nfields) ar.val er.val

/-- Success of the public supplied-recursor checker proves all source metadata guards and identifies a matching generated declaration. -/
theorem verify_rec_metadata {input after actual generated names}
    (h : inductive.verify_rec input actual generated names = ok (.Ok (), after)) :
    ∃ expected ∈ generated.val,
      generated.val.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected names.val := by
  unfold inductive.verify_rec at h
  obtain ⟨different, hgroup, h⟩ := bind_eq_ok h
  cases different with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    have group := recursor_group_eq hgroup
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases safe : actual.d.unsafe_ with
    | true =>
      simp only [safe, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | false =>
      simp only [safe, Bool.false_eq_true, ↓reduceIte, core.slice.Slice.iter, bind_ok] at h
      obtain ⟨⟨found, rest⟩, hf, h⟩ := bind_eq_ok h
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      have foundEq := slice_find_spec
        inductive.verify_rec.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0DeclBool
        actual (fun d : env.Decl => decide (d.name = actual.d.name)) (fun _ => rfl) _ _ _ hf
      simp only [List.drop_zero] at foundEq
      cases found with
      | none =>
        simp only [core.option.Option.ok_or, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
      | some expected =>
        have member := List.mem_of_find?_eq_some foundEq.symm
        have nameEq : expected.name = actual.d.name := by
          simpa using List.find?_some foundEq.symm
        simp only [core.option.Option.ok_or, bind_ok] at h
        by_cases arity : actual.d.params.val.length = expected.params.val.length
        · simp [arity] at h
          cases actualKind : actual.d.kind <;> simp only [actualKind] at h <;> try {simp at h}
          case Recursor ap ai am an ar ak parent =>
            obtain ⟨different, _, h⟩ := bind_eq_ok h
            obtain ⟨guarded, guardCall, h⟩ := bind_eq_ok h
            have guardCall : suppliedUniverseGuard input actual ar different = ok guarded := by
              simpa only [suppliedUniverseGuard, core.slice.Slice.iter, bind_ok, core.convert.IntoFrom.into] using guardCall
            have preserved := suppliedUniverseGuard_frame (input := input) (actual := actual) (rules := ar)
              (different := different) guardCall
            rcases preserved with same | ⟨error, rejected⟩
            · subst guarded
              dsimp! only at h
              cases expectedKind : expected.kind <;> simp only [expectedKind] at h <;> try {simp at h}
              case Recursor ep ei em en er ek expectedParent =>
                obtain ⟨different, hc, h⟩ := bind_eq_ok h
                cases different with
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  simp at h
                | false =>
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := recursor_counts_eq hc
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  by_cases count : ar.val.length = er.val.length
                  · simp [count, core.slice.Slice.iter,
                      core.iter.traits.iterator.Iterator.zip.trait_default,
                      core.iter.traits.iterator.Iterator.zip.default,
                      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
                      bind_ok] at h
                    obtain ⟨out, loop, h⟩ := bind_eq_ok h
                    have success : out.elim Prod.fst Prod.fst = .Ok () := by
                      cases out <;> cases Result.ok_injective h <;> rfl
                    have rules := verify_rec_loop0_rules_metadata _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop success
                    refine ⟨expected, member, foundEq.symm, group, safe, nameEq, ?_, _, _, _, _, ar, er, _, parent, expectedParent, actualKind, expectedKind, ?_⟩
                    · exact arity
                    · apply List.forall₂_iff_zip.mpr
                      constructor
                      · exact count
                      · intro a b hp
                        exact rules (a, b) (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hp)
                  · simp [count] at h
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    simp at h
            · subst guarded
              simp at h
        · simp [arity] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          simp at h

end Kernel.Proof.Inductive
