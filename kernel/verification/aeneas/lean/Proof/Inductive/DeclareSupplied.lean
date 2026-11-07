import Proof.Inductive.Declare
import Proof.Inductive.IteratorFind
import Proof.Reader.NameCoherence

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- The supplied signature and rules retain their exact source representation; a recursor's parent is taken from its generated declaration. -/
def suppliedDeclaration (actual expected : env.Decl) : env.Decl :=
  { actual with kind := match actual.kind, expected.kind with
    | .Recursor p i m n rules k _, .Recursor _ _ _ _ _ _ parent =>
      .Recursor p i m n rules k parent
    | kind, _ => kind }

/-- Supplied declarations in source order, using the first generated declaration of each name. An absent name prevents successful installation. -/
def suppliedDeclarations (generated : List env.Decl) : List inductive.Rec → Option (List env.Decl)
  | [] => some []
  | actual :: rest => do
    let expected ← generated.find? (fun d => decide (d.name = actual.d.name))
    let tail ← suppliedDeclarations generated rest
    pure (suppliedDeclaration actual.d expected :: tail)

/-- A declaration-map contents replacement trace, including overwrites of occupied names. Map capacities are unconstrained; name arenas and every other environment field remain fixed. -/
inductive Overrides : env.Environment → env.Environment → List env.Decl → Prop
  | nil {e} : Overrides e e []
  | cons {before after updated d ds} :
      updated.contents = before.decls.contents.put d.name d →
      Overrides { before with decls := updated } after ds → Overrides before after (d :: ds)

/-- Lookup after a replacement sequence is its last matching declaration, or the original binding if none matches. -/
theorem Overrides.lookup {before after ds} (h : Overrides before after ds) :
    ∀ n, after.decls.contents.lookup n =
      match ds.reverse.find? (fun d => decide (d.name = n)) with
      | some d => some d
      | none => before.decls.contents.lookup n := by
  induction h with
  | nil => intro n; rfl
  | @cons before after updated d ds hi _ ih =>
    intro n
    rw [ih, List.reverse_cons, List.find?_append]
    cases hs : ds.reverse.find? (fun d => decide (d.name = n)) with
    | some found => rfl
    | none =>
      rw [hi]
      by_cases hn : n = d.name <;> simp [hn, eq_comm]

/-- A declaration-map replacement sequence preserves both name arenas. -/
theorem Overrides.names {before after ds} (h : Overrides before after ds) :
    after.name_keys = before.name_keys ∧ after.names = before.names := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih

private theorem supplied_kind {actual expected : env.Decl} {kind : env.Kind}
    (h : (match actual.kind with
      | .Axiom => ok .Axiom
      | .Opaque => ok .Opaque
      | .Recursor p i m n rules k _ => match expected.kind with
        | .Recursor _ _ _ _ _ _ parent => ok (.Recursor p i m n rules k parent)
        | _ => ok actual.kind
      | _ => ok actual.kind) = ok kind) :
    { actual with kind } = suppliedDeclaration actual expected := by
  cases ha : actual.kind <;> simp only [ha] at h <;>
    try (cases Result.ok_injective h; simp [suppliedDeclaration, ha])
  split at h <;> cases Result.ok_injective h <;> simp_all [suppliedDeclaration]

/-- The generated supplied-recursors loop installs the source declarations in order, changes only their recursor parents, and changes only the input's declaration map. -/
theorem declare_supplied_loop_spec (generated : Slice env.Decl) :
    ∀ iter input after,
      inductive.declare_supplied_loop generated iter input = ok after →
      ∃ ds e, suppliedDeclarations generated.val (iter.slice.val.drop iter.i) = some ds ∧
        after = { input with env := e } ∧ Overrides input.env e ds := by
  partial_induct inductive.declare_supplied_loop
  intro rec ih iter input after h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    change iter.i < iter.slice.val.length at hbound
    simp only [bind_ok] at h
    obtain ⟨cloned, hc, h⟩ := bind_eq_ok h
    have he := Reader.declaration_clone_result hc
    subst cloned
    simp only [core.slice.Slice.iter, bind_ok] at h
    obtain ⟨⟨found, rest⟩, hf, h⟩ := bind_eq_ok h
    have hs := slice_find_spec
      inductive.declare_supplied.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0DeclBool
      iter.slice[iter.i].d.name (fun d => decide (d.name = iter.slice[iter.i].d.name))
      (fun _ => rfl) _ _ _ hf
    simp only [List.drop_zero] at hs
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases found with
    | none => simp [core.option.Option.unwrap] at h
    | some expected =>
      simp only [core.option.Option.unwrap, ofOption, bind_ok] at h
      obtain ⟨kind, hk, h⟩ := bind_eq_ok h
      have hd := supplied_kind hk
      obtain ⟨⟨borrowed, back⟩, hc, h⟩ := bind_eq_ok h
      obtain ⟨contents, commit⟩ := Terms.copy_on_write_map (by intro k; rfl) (by intro v; rfl) hc
      simp only [lift, alloc.sync.Arc.new, bind_ok] at h
      obtain ⟨⟨old, updated⟩, hu, h⟩ := bind_eq_ok h
      simp only [commit] at h
      obtain ⟨ds, e, hds, he, trace⟩ := ih _ _ _ h
      refine ⟨suppliedDeclaration iter.slice[iter.i].d expected :: ds, e, ?_, ?_, ?_⟩
      · rw [List.drop_eq_getElem_cons hbound, suppliedDeclarations]
        change some expected = generated.val.find? (fun d => decide (d.name = iter.slice.val[iter.i].d.name)) at hs
        rw [← hs, hds]
        rfl
      · simpa using he
      · rw [hd] at hu
        have inserted := Reader.map_insert_contents Terms.u32_eq_spec hu
        rw [contents] at inserted
        exact .cons inserted trace
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.slice.val.length ≤ iter.i := by scalar_tac
    refine ⟨[], input.env, ?_, rfl, .nil⟩
    rw [List.drop_eq_nil_iff.mpr hi]
    rfl

/-- Successful supplied-recursors installation has an exact overwrite trace and preserves every other input field. -/
theorem declare_supplied_spec {input after recs generated}
    (h : inductive.declare_supplied input recs generated = ok after) :
    ∃ ds e, suppliedDeclarations generated.val recs.val = some ds ∧
      after = { input with env := e } ∧ Overrides input.env e ds := by
  unfold inductive.declare_supplied at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa using declare_supplied_loop_spec generated _ _ _ h

end Kernel.Proof.Inductive
