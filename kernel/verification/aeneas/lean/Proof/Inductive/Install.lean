import Proof.Spec.History
import Proof.Terms.Memo
import Proof.Terms.CopyOnWrite

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem search_u32 (xs : List (U32 × α)) (q : U32) :
    Model.FiniteMap.search ⟨fun x => ok x⟩ core.cmp.EqU32 q xs =
      ok (xs.find? (fun p => decide (p.1 = q))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Model.FiniteMap.search, core.cmp.EqU32, core.cmp.PartialEqU32,
      core.cmp.impls.PartialEqU32.eq, bind_ok, liftFun2]
    by_cases heq : x.1 = q <;> simp [heq, ih]

/-- Declaration-map lookup is the model's finite-map lookup. -/
theorem lookupDecl_eq (e : env.Environment) (n : U32) :
    lookupDecl e n = ok (e.decls.contents.lookup n) :=
  Terms.map_get_lookup Terms.u32_eq_spec e.decls n

private theorem with_contents {m : std.collections.hash.map.HashMap K V S A}
    {c : Model.FiniteMap K V} {m'} (h : Model.withContents m c = ok m') : m'.contents = c := by
  unfold Model.withContents at h
  split at h
  · cases Result.ok_injective h; rfl
  · split at h
    · cases Result.ok_injective h; rfl
    · simp at h

/-- Successful declaration-map insertion replaces precisely one binding, including when the table grows. The statement is partial correctness and needs no spare-capacity premise. -/
theorem declaration_map_insert {V : Type}
    {m m' : std.collections.hash.map.HashMap U32 V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {key : U32} {value : V} {old : Option V}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m key value = ok (old, m')) :
    ∀ n, m'.contents.lookup n = if n = key then some value else m.contents.lookup n := by
  classical
  unfold std.collections.hash.map.HashMap.insert at h
  rw [search_u32] at h
  simp only [bind_ok] at h
  generalize hf : m.contents.entries.find? (fun p => decide (p.1 = key)) = found at h
  cases found with
  | none =>
    simp only at h
    obtain ⟨updated, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    intro n
    rw [with_contents hu]
    by_cases hn : n = key <;> simp [hn]
  | some pair =>
    have hk : pair.1 = key := by simpa only [decide_eq_true_eq] using List.find?_some hf
    rcases pair with ⟨k, v⟩
    change k = key at hk
    subst k
    simp only at h
    obtain ⟨updated, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    intro n
    rw [with_contents hu]
    by_cases hn : n = key <;> simp [hn]

/-- Successful generated environment insertion installs the supplied declaration, rejects an occupied name and preserves every other declaration and every name arena. -/
theorem environment_insert_spec {before after : env.Environment} {d : env.Decl}
    (h : env.Environment.insert before d = ok (.Ok (), after)) :
    lookupDecl before d.name = ok none ∧
    (∀ n, lookupDecl after n = if n = d.name then ok (some d) else lookupDecl before n) ∧
    after.name_keys = before.name_keys ∧ after.names = before.names := by
  unfold env.Environment.insert at h
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨present, hp, h⟩ := bind_eq_ok h
  have hp' : present = (before.decls.contents.lookup d.name).isSome := by
    unfold std.collections.hash.map.HashMap.contains_key at hp
    rw [show core.borrow.Borrow.Blanket U32 = ⟨fun k => ok k⟩ from rfl,
      Model.search_identity _ Terms.u32_eq_spec] at hp
    simpa only [bind_ok, Result.ok.injEq, Model.FiniteMap.lookup, Option.isSome_map] using hp.symm
  cases present with
  | true =>
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    simp only [alloc.sync.Arc.new, lift, bind_ok] at h
    obtain ⟨⟨borrowed, back⟩, hc, h⟩ := bind_eq_ok h
    obtain ⟨contents, commit⟩ := Terms.copy_on_write_map (by intro k; rfl) (by intro v; rfl) hc
    obtain ⟨⟨old, updated⟩, hi, h⟩ := bind_eq_ok h
    simp only [commit] at h
    cases Result.ok_injective h
    have hnone : before.decls.contents.lookup d.name = none := by
      simpa only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hp'.symm
    refine ⟨by rw [lookupDecl_eq, hnone], ?_, rfl, rfl⟩
    intro n
    rw [lookupDecl_eq, declaration_map_insert hi n, contents, lookupDecl_eq]
    split <;> rfl

end Kernel.Proof.Inductive
