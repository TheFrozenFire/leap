import Proof.Inductive.RecursorRuleMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- A generated recursor has the original parent's index count, the common parameter count, one motive per type former, the builder's exact K-like flag, and precisely the ordered rules built from the opened constructor arguments. -/
def RecursorDeclarationMetadata (inds : Slice inductive.Ind) (parents : List inductive.Ind)
    (ctors : Slice inductive.Ctor) (arguments : Slice ConstructorArguments)
    (minors : Usize) (k : Bool) (declaration : env.Decl) : Prop :=
  ∃ first parent rules,
    Slice.index_usize inds 0#usize = ok first ∧ parent ∈ parents ∧
    declaration.kind = .Recursor first.params parent.indices (Slice.len inds) minors rules k parent.d.name ∧
    declaration.unsafe_ = false ∧ declaration.partial = false ∧
    rules.val.map (fun rule => (rule.ctor, rule.nfields.val)) =
      ((ctors.val.zip arguments.val).filter (fun entry => entry.1.induct == parent.d.name)).map
        (fun entry => (entry.1.d.name, entry.2.1.val.length))

private theorem RecursorDeclarationMetadata.mono {inds parents parents' ctors arguments minors k declaration}
    (h : RecursorDeclarationMetadata inds parents ctors arguments minors k declaration)
    (subset : ∀ parent ∈ parents, parent ∈ parents') :
    RecursorDeclarationMetadata inds parents' ctors arguments minors k declaration := by
  obtain ⟨first, parent, rules, head, member, rest⟩ := h
  exact ⟨first, parent, rules, head, subset parent member, rest⟩

/-- Every new declaration in the recursor loop carries its exact source parent and rule metadata; accumulated declarations are retained verbatim. -/
theorem recursor_declarations_loop_metadata (self : inductive.Recursors)
    (inds : Slice inductive.Ind) (infos : Slice inductive.Info)
    (ctors : Slice inductive.Ctor) (arguments : Slice ConstructorArguments) (k : Bool) :
    ∀ iter before accumulated minorIndex declarations after,
      inductive.Recursors.declarations_loop self inds infos ctors arguments iter k before accumulated minorIndex =
        ok (declarations, after) →
      ∀ declaration ∈ declarations.val, declaration ∈ accumulated.val ∨
        RecursorDeclarationMetadata inds (iter.iter.slice.val.drop iter.iter.i) ctors arguments
          (Slice.len self.minors) k declaration := by
  partial_induct inductive.Recursors.declarations_loop
  intro rec ih iter before accumulated minorIndex declarations after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at step
  obtain ⟨⟨raw, rest⟩, advance, step⟩ := bind_eq_ok step
  have remaining := slice_next_remaining inductive.Ind _ _ _ advance
  cases raw with
  | none =>
    cases Result.ok_injective step
    cases Result.ok_injective h
    exact fun declaration member => .inl member
  | some parent =>
    dsimp only at remaining
    obtain ⟨_, _, step⟩ := bind_eq_ok step
    cases Result.ok_injective step
    iterate 9
      obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨rules, checked⟩, rulesCall, h⟩ := bind_eq_ok h
    iterate 3
      obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨first, head, h⟩ := bind_eq_ok h
    obtain ⟨pushed, push, h⟩ := bind_eq_ok h
    have tail := ih _ _ _ _ _ _ h
    intro declaration member
    rcases tail declaration member with previous | fresh
    · rw [Levels.vec_push_val push] at previous
      rcases List.mem_append.mp previous with old | current
      · exact .inl old
      · have equal := List.mem_singleton.mp current
        subst declaration
        exact .inr ⟨first, parent, rules, head, by rw [remaining]; simp,
          rfl, rfl, rfl, recursor_rules_metadata rulesCall⟩
    · right
      apply fresh.mono
      intro i member
      rw [remaining]
      exact List.mem_cons_of_mem _ member

/-- The public recursor declaration builder supplies source metadata for every generated declaration directly from its body and computation-rule builder. -/
theorem recursor_declarations_metadata {self before inds infos ctors arguments declarations after}
    (h : inductive.Recursors.declarations self before inds infos ctors arguments = ok (declarations, after)) :
    ∀ declaration ∈ declarations.val,
      RecursorDeclarationMetadata inds inds.val ctors arguments (Slice.len self.minors) self.k declaration := by
  unfold inductive.Recursors.declarations at h
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok] at h
  intro declaration member
  have result := recursor_declarations_loop_metadata self inds infos ctors arguments self.k _ _ _ _ _ _ h
    declaration member
  simpa [alloc.vec.Vec.new] using result

end Kernel.Proof.Inductive
