import Proof.Inductive.DeclareSupplied
import Proof.Inductive.DeclarationEffects
import Proof.Inductive.IteratorRemaining

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem clone_declarations : ∀ declarations out,
    List.clone env.Decl.Insts.CoreCloneClone.clone declarations = ok out → out.val = declarations := by
  intro declarations
  induction declarations with
  | nil => intro out call; cases Result.ok_injective call; rfl
  | cons declaration rest ih =>
    intro out call
    simp only [List.clone, List.mapM_with_length] at call
    obtain ⟨tail, copiedTail, call⟩ := bind_eq_ok call
    obtain ⟨head, copiedHead, call⟩ := bind_eq_ok call
    have tailEq := ih _ copiedTail
    have headEq := Reader.declaration_clone_result copiedHead
    cases Result.ok_injective call
    simp only [tailEq, headEq]

private theorem set_names {original updated : Slice env.Decl} {index : Nat} {declaration : env.Decl}
    (same : updated.val.map env.Decl.name = original.val.map env.Decl.name)
    (bound : index < original.val.length) (key : declaration.name = original[index].name) :
    (updated.setAtNat index declaration).val.map env.Decl.name = original.val.map env.Decl.name := by
  simp only [Slice.setAtNat, Slice.from_val, List.map_set, same, key]
  have mapped : (original.val.map env.Decl.name)[index]'(by simpa using bound) = original[index].name := by
    simp only [List.getElem_map, Slice.getElem_Nat_eq]
    rfl
  rw [← mapped]
  exact List.set_getElem_self (by simpa using bound)

private theorem without_rules_loop_names : ∀ iter back out,
    inductive.without_rules_loop iter back = ok out → ∀ expected,
    (∀ final, final.slice.val.map env.Decl.name = iter.slice.val.map env.Decl.name →
      (back final).slice.val.map env.Decl.name = expected) →
    out.slice.val.map env.Decl.name = expected := by
  partial_induct inductive.without_rules_loop
  intro rec ih iter back out call expected continuation
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  unfold core.slice.iter.IteratorIterMut.next at call
  split at call
  · next bound =>
    simp only [bind_ok] at call
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    cases kind : iter.slice[iter.i].kind <;> try simp only [kind] at call
    all_goals
      try simp only [alloc.vec.Vec.clear, bind_ok] at call
      apply ih _ _ _ call expected
      intro final same
      apply continuation
      exact set_names same (by simpa using bound) rfl
  · simp only [bind_ok] at call
    cases Result.ok_injective call
    exact continuation iter rfl

/-- Removing active rules preserves the ordered declaration names used for fresh reservation. -/
theorem without_rules_names {declarations stripped}
    (call : inductive.without_rules declarations = ok stripped) :
    stripped.val.map env.Decl.name = declarations.val.map env.Decl.name := by
  unfold inductive.without_rules at call
  obtain ⟨copied, clone, call⟩ := bind_eq_ok call
  unfold alloc.slice.Slice.to_vec Slice.clone at clone
  obtain ⟨slice, sliceClone, clone⟩ := bind_eq_ok clone
  obtain ⟨list, listClone, sliceClone⟩ := bind_eq_ok sliceClone
  have same := clone_declarations _ _ listClone
  cases Result.ok_injective sliceClone
  cases Result.ok_injective clone
  simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, bind_ok] at call
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  simp only [bind_ok] at call
  obtain ⟨out, loop, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  simpa only [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val, same] using
    without_rules_loop_names _ _ _ loop _ (fun _ h => h)

/-- The activation loop overwrites each proposed full declaration in order. -/
theorem install_rules_loop_spec : ∀ iter before after,
    inductive.install_rules_loop iter before = ok after →
    ∃ environment, after = {before with env := environment} ∧
      Overrides before.env environment (iter.slice.val.drop iter.i) := by
  partial_induct inductive.install_rules_loop
  intro rec ih iter before after call
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
  obtain ⟨⟨item, next⟩, step, call⟩ := bind_eq_ok call
  have remaining := slice_next_remaining env.Decl _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective call
    refine ⟨before.env, rfl, ?_⟩
    simpa only [remaining] using (Overrides.nil (e := before.env))
  | some declaration =>
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at call
    obtain ⟨copied, clone, call⟩ := bind_eq_ok call
    have same := Reader.declaration_clone_result clone
    subst copied
    obtain ⟨middle, replacement, call⟩ := bind_eq_ok call
    obtain ⟨updated, effect, frame⟩ := replace_spec replacement
    obtain ⟨environment, final, trace⟩ := ih _ _ _ call
    refine ⟨environment, ?_, ?_⟩
    · simpa only [frame] using final
    · dsimp only at remaining
      rw [remaining]
      exact .cons effect (by simpa only [frame] using trace)

/-- Rule activation installs the complete proposed declarations and resets the checking store. -/
theorem install_rules_spec {before after declarations}
    (call : inductive.install_rules before declarations = ok after) :
    ∃ environment store, after = {before with env := environment, checks := store} ∧
      Overrides before.env environment declarations.val ∧
      nbe.Store.Insts.CoreDefaultDefault.default = ok store := by
  unfold inductive.install_rules at call
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at call
  obtain ⟨installed, installation, call⟩ := bind_eq_ok call
  obtain ⟨store, reset, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨environment, frame, trace⟩ := install_rules_loop_spec _ _ _ installation
  exact ⟨environment, store, by simp only [frame], by simpa using trace, reset⟩

/-- Replacing a freshly reserved declaration list by full declarations at exactly those distinct names has the same final fresh-installation effect. -/
theorem DeclarationAdditions.activate {before middle after stripped declarations}
    (reserved : DeclarationAdditions before middle stripped)
    (activated : Overrides middle after declarations)
    (names : declarations.map env.Decl.name = stripped.map env.Decl.name) :
    DeclarationAdditions before after declarations := by
  have unique : (declarations.map env.Decl.name).Nodup := names ▸ reserved.unique
  have matching : ∀ declaration ∈ declarations, ∃ header ∈ stripped, header.name = declaration.name := by
    intro declaration member
    have key : declaration.name ∈ stripped.map env.Decl.name := by rw [← names]; exact List.mem_map.mpr ⟨_, member, rfl⟩
    exact List.mem_map.mp key
  have fresh : ∀ declaration ∈ declarations, lookupDecl before declaration.name = ok none := by
    intro declaration member
    obtain ⟨header, headerMember, key⟩ := matching declaration member
    rw [← key]
    exact reserved.fresh header headerMember
  have present : ∀ declaration ∈ declarations, lookupDecl after declaration.name = ok (some declaration) := by
    intro declaration member
    rw [activated.lookup]
    cases found : declarations.reverse.find? (fun d => decide (d.name = declaration.name)) with
    | none =>
      have absent := List.find?_eq_none.mp found declaration (by simpa using member)
      simp at absent
    | some selected =>
      have selectedMember : selected ∈ declarations := by simpa using List.mem_of_find?_eq_some found
      have key : selected.name = declaration.name := by simpa using List.find?_some found
      have same := List.inj_on_of_nodup_map unique selectedMember member key
      rw [same]
  refine ⟨?_, present, ?_, fresh, unique, ?_⟩
  · intro handle declaration original
    have retained := reserved.retains handle declaration original
    have missing : declarations.reverse.find? (fun d => decide (d.name = handle)) = none := by
      apply List.find?_eq_none.mpr
      intro replacement member
      have absent := fresh replacement (by simpa using member)
      have different : replacement.name ≠ handle := by
        intro equal
        rw [equal, original] at absent
        cases Result.ok_injective absent
      simp only [different, decide_false, Bool.false_eq_true, not_false_eq_true]
    rw [activated.lookup, missing]
    exact retained
  · intro handle declaration final
    rw [activated.lookup] at final
    cases selected : declarations.reverse.find? (fun d => decide (d.name = handle)) with
    | some replacement =>
      rw [selected] at final
      cases Option.some.inj (Result.ok_injective final)
      exact .inr ⟨by simpa using List.mem_of_find?_eq_some selected,
        by simpa using List.find?_some selected⟩
    | none =>
      rw [selected] at final
      rcases reserved.coverage handle declaration (final) with old | ⟨member, key⟩
      · exact .inl old
      · have included : handle ∈ declarations.map env.Decl.name := by
          rw [names, ← key]
          exact List.mem_map.mpr ⟨declaration, member, rfl⟩
        obtain ⟨replacement, replacementMember, nameEq⟩ := List.mem_map.mp included
        have absent := List.find?_eq_none.mp selected replacement (by simpa using replacementMember)
        simp [nameEq] at absent

  · intro handle
    cases selected : declarations.find? (fun d => decide (d.name = handle)) with
    | some declaration =>
      have member := List.mem_of_find?_eq_some selected
      have key : declaration.name = handle := by simpa using List.find?_some selected
      rw [← key]
      simpa only [selected] using present declaration member
    | none =>
      have missing : ∀ d ∈ declarations, d.name ≠ handle := by
        intro d member
        simpa using List.find?_eq_none.mp selected d member
      have reverseMissing : declarations.reverse.find? (fun d => decide (d.name = handle)) = none := by
        apply List.find?_eq_none.mpr
        intro d member
        simpa using missing d (by simpa using member)
      have strippedMissing : stripped.find? (fun d => decide (d.name = handle)) = none := by
        apply List.find?_eq_none.mpr
        intro d member
        have keyMember : d.name ∈ declarations.map env.Decl.name := by
          rw [names]; exact List.mem_map.mpr ⟨d, member, rfl⟩
        obtain ⟨other, otherMember, equal⟩ := List.mem_map.mp keyMember
        simpa [← equal] using missing other otherMember
      rw [activated.lookup, reserved.lookup, reverseMissing, strippedMissing]

end Kernel.Proof.Inductive
