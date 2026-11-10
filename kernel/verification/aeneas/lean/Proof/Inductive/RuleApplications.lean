import Proof.Nbe.FullCheckTemplate
import Proof.Nbe.TermMetadataBE
import Proof.Terms.Apps
import Proof.Inductive.IteratorRemaining
import Proof.Terms.Representation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (arena_get arena_try_get arena_push arena_len)

namespace Kernel.Proof.Inductive

private theorem same_app {node function argument}
    (same : verified_node_eq.same node (.App function argument) = ok true) :
    node = .App function argument := by
  cases node <;> simp [verified_node_eq.same, lift, core.cmp.impls.PartialEqU32.eq] at same
  all_goals repeat' (split at same <;> simp_all)

private theorem hinted_app_loop {terms : term.Terms} {function argument leaf}
    (storage : ArenaWF terms.scope.nodes) :
    ∀ bucket index, scope_backend.Storage.find_bucket_loop terms.scope bucket (.App function argument) leaf =
      ok (some index) → (arenaData terms.scope.nodes)[index.val]? = some (.App function argument) := by
  partial_induct scope_backend.Storage.find_bucket_loop
  intro rec ih bucket index run
  dsimp only at run
  simp only [lift, bind_ok] at run
  obtain ⟨old, stored, run⟩ := bind_eq_ok run
  obtain ⟨choice, branch, run⟩ := bind_eq_ok run
  cases choice with
  | inl next =>
    have nextEq : next = .App function argument := by
      cases old with
      | none => cases Result.ok_injective branch; rfl
      | some old =>
        obtain ⟨same, _, branch⟩ := bind_eq_ok branch
        obtain ⟨choice, tested, branch⟩ := bind_eq_ok branch
        cases same <;> simp_all
    subst next
    cases rest : bucket.rest with
    | none => simp [rest] at run
    | some next =>
      simp only [rest, lift, bind_ok] at run
      exact ih (alloc.sync.Arc.deref next) index run
  | inr answer =>
    cases Result.ok_injective run
    cases old with
    | none => simp at branch
    | some old =>
      obtain ⟨same, compared, branch⟩ := bind_eq_ok branch
      obtain ⟨choice, tested, branch⟩ := bind_eq_ok branch
      cases same <;> simp_all
      cases tested
      cases Result.ok_injective branch
      rw [same_app compared] at stored
      simpa using arena_try_get stored storage

private theorem hinted_app {terms : term.Terms} {function argument hash base leaf index}
    (storage : ArenaWF terms.scope.nodes)
    (run : scope_backend.Storage.find_hinted terms.scope hash base (.App function argument) leaf = ok (some index)) :
    (arenaData terms.scope.nodes)[index.val]? = some (.App function argument) := by
  unfold scope_backend.Storage.find_hinted at run
  split at run
  all_goals
    obtain ⟨bucket, _, run⟩ := bind_eq_ok run
    cases bucket with
    | none => simp at run
    | some found => exact hinted_app_loop storage found index run

/-- An application interner retains the exact function and argument handles on both validated cache hits and fresh allocations. -/
theorem storage_app_shape {terms : term.Terms} {function argument leaf hints out}
    (storage : ArenaWF terms.scope.nodes)
    (run : scope_backend.Storage.node terms.scope (.App function argument) leaf hints = ok out) :
    ArenaExtends terms.scope.nodes out.2.nodes ∧
      ∀ index, out.1 = some index →
        (arenaData out.2.nodes)[index.val]? = some (.App function argument) := by
  unfold scope_backend.Storage.node at run
  obtain ⟨length, lengthCall, run⟩ := bind_eq_ok run
  obtain ⟨fits, _, run⟩ := bind_eq_ok run
  cases fits with
  | false => cases Result.ok_injective run; exact ⟨.refl _, by simp⟩
  | true =>
    obtain ⟨hash, _, run⟩ := bind_eq_ok run
    obtain ⟨choice, branch, run⟩ := bind_eq_ok run
    cases choice with
    | inr pair =>
      cases Result.ok_injective run
      cases hints with
      | false => simp at branch
      | true =>
        obtain ⟨includeBase, _, branch⟩ := bind_eq_ok branch
        obtain ⟨cached, hit, branch⟩ := bind_eq_ok branch
        cases cached with
        | some index =>
          cases Result.ok_injective branch
          exact ⟨.refl _, fun index equal => by cases Option.some.inj equal; exact hinted_app storage hit⟩
        | none =>
          cases includeBase with
          | false => simp at branch
          | true =>
            obtain ⟨base, hit, branch⟩ := bind_eq_ok branch
            cases base with
            | none => simp at branch
            | some index =>
              cases Result.ok_injective branch
              exact ⟨.refl _, fun index equal => by cases Option.some.inj equal; exact hinted_app storage hit⟩
    | inl _ =>
      obtain ⟨converted, convertedCall, run⟩ := bind_eq_ok run
      cases converted with
      | none => cases Result.ok_injective run; exact ⟨.refl _, by simp⟩
      | some index =>
        obtain ⟨metadata, _, run⟩ := bind_eq_ok run
        cases metadata with
        | none => cases Result.ok_injective run; exact ⟨.refl _, by simp⟩
        | some metadata =>
          obtain ⟨hint, _, run⟩ := bind_eq_ok run
          obtain ⟨nodes, pushed, run⟩ := bind_eq_ok run
          obtain ⟨metas, _, run⟩ := bind_eq_ok run
          have growth := Kernel.Proof.Levels.arena_push_extends pushed
          have indexEq : index.val = (arenaData terms.scope.nodes).length :=
            (Terms.next_index_some.mp convertedCall).2.trans (arena_len lengthCall storage.base)
          cases hint with
          | none =>
            cases Result.ok_injective run
            exact ⟨growth, fun id equal => by cases Option.some.inj equal; simp [arena_push pushed, indexEq]⟩
          | some hint =>
            obtain ⟨_, _, run⟩ := bind_eq_ok run
            cases Result.ok_injective run
            exact ⟨growth, fun id equal => by cases Option.some.inj equal; simp [arena_push pushed, indexEq]⟩

/-- Public application construction stores the exact application node, preserving earlier nodes. -/
theorem app_shape {terms function argument result after}
    (storage : ArenaWF terms.scope.nodes)
    (run : term.Terms.app terms function argument = ok (result, after)) :
    ArenaExtends terms.scope.nodes after.scope.nodes ∧
      (arenaData after.scope.nodes)[result.val]? = some (.App function argument) := by
  change term.Terms.node terms (.App function argument) = ok (result, after) at run
  unfold term.Terms.node at run
  obtain ⟨⟨answer, scope⟩, constructed, run⟩ := bind_eq_ok run
  cases answer with
  | none => simp [core.option.Option.expect] at run
  | some index =>
    change (do let i ← Result.ofOption (some index) Error.panic
               ok (i, {terms with scope := scope})) = ok (result, after) at run
    simp only [Result.ofOption, bind_ok] at run
    cases Result.ok_injective run
    unfold scope_backend.Storage.construct at constructed
    obtain ⟨leaf, _, constructed⟩ := bind_eq_ok constructed
    obtain ⟨growth, stored⟩ := storage_app_shape storage constructed
    exact ⟨growth, stored _ rfl⟩

private theorem arena_push_base {α : Type} {before after : verified_arena.Arena α} {node}
    (call : verified_arena.Arena.push before node = ok after) : after.base = before.base := by
  unfold verified_arena.Arena.push at call
  obtain ⟨tail, pushed, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rfl

private theorem storage_app_base {terms : term.Terms} {function argument leaf hints out}
    (run : scope_backend.Storage.node terms.scope (.App function argument) leaf hints = ok out) :
    out.2.nodes.base = terms.scope.nodes.base := by
  unfold scope_backend.Storage.node at run
  obtain ⟨length, _, run⟩ := bind_eq_ok run
  obtain ⟨fits, _, run⟩ := bind_eq_ok run
  cases fits with
  | false => cases Result.ok_injective run; rfl
  | true =>
    obtain ⟨hash, _, run⟩ := bind_eq_ok run
    obtain ⟨choice, branch, run⟩ := bind_eq_ok run
    cases choice with
    | inr pair =>
      cases Result.ok_injective run
      cases hints with
      | false => simp at branch
      | true =>
        obtain ⟨includeBase, _, branch⟩ := bind_eq_ok branch
        obtain ⟨cached, _, branch⟩ := bind_eq_ok branch
        cases cached with
        | some index => cases Result.ok_injective branch; rfl
        | none =>
          cases includeBase with
          | false => simp at branch
          | true =>
            obtain ⟨base, _, branch⟩ := bind_eq_ok branch
            cases base with
            | none => simp at branch
            | some index => cases Result.ok_injective branch; rfl
    | inl _ =>
      obtain ⟨converted, _, run⟩ := bind_eq_ok run
      cases converted with
      | none => cases Result.ok_injective run; rfl
      | some index =>
        obtain ⟨metadata, _, run⟩ := bind_eq_ok run
        cases metadata with
        | none => cases Result.ok_injective run; rfl
        | some metadata =>
          obtain ⟨hint, _, run⟩ := bind_eq_ok run
          obtain ⟨nodes, pushed, run⟩ := bind_eq_ok run
          obtain ⟨metas, _, run⟩ := bind_eq_ok run
          cases hint with
          | none => cases Result.ok_injective run; exact arena_push_base pushed
          | some hint =>
            obtain ⟨_, _, run⟩ := bind_eq_ok run
            cases Result.ok_injective run
            exact arena_push_base pushed

private theorem app_base {terms after function argument result}
    (run : term.Terms.app terms function argument = ok (result, after)) :
    after.scope.nodes.base = terms.scope.nodes.base := by
  change term.Terms.node terms (.App function argument) = ok (result, after) at run
  unfold term.Terms.node at run
  obtain ⟨⟨answer, scope⟩, constructed, run⟩ := bind_eq_ok run
  obtain ⟨index, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  unfold scope_backend.Storage.construct at constructed
  obtain ⟨leaf, _, constructed⟩ := bind_eq_ok constructed
  exact storage_app_base constructed

/-- An application call retains its immutable base and grows its logical prefix,
so validity of its output also certifies the input arena. -/
theorem app_arena_wf_before {terms after function argument result}
    (run : term.Terms.app terms function argument = ok (result, after))
    (storage : ArenaWF after.scope.nodes) : ArenaWF terms.scope.nodes := by
  refine ⟨?_, ?_⟩
  · rw [← app_base run]
    exact storage.base
  · exact Nat.le_trans (Terms.node_prefix run).1.length_le storage.bounded

private theorem apps_loop_arena_wf_before : ∀ iter terms function result after,
    term.Terms.apps_loop iter terms function = ok (result, after) →
    ArenaWF after.scope.nodes → ArenaWF terms.scope.nodes := by
  partial_induct term.Terms.apps_loop
  intro rec ih iter terms function result after run storage
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  cases item with
  | none => cases Result.ok_injective run; exact storage
  | some argument =>
    obtain ⟨⟨applied, middle⟩, call, run⟩ := bind_eq_ok run
    exact app_arena_wf_before call (ih _ _ _ _ _ run storage)

/-- Validity at the end of an application spine certifies its unchanged base
and every preceding prefix. -/
theorem apps_arena_wf_before {terms function args result after}
    (run : term.Terms.apps terms function args = ok (result, after))
    (storage : ArenaWF after.scope.nodes) : ArenaWF terms.scope.nodes := by
  unfold term.Terms.apps at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  exact apps_loop_arena_wf_before _ _ _ _ _ run storage

/-- Repeated application retains physical syntax validity. -/
theorem apps_loop_arena_wf : ∀ iter terms function result after,
    term.Terms.apps_loop iter terms function = ok (result, after) →
    ArenaWF terms.scope.nodes → ArenaWF after.scope.nodes := by
  partial_induct term.Terms.apps_loop
  intro rec ih iter terms function result after run storage
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  cases item with
  | none => cases Result.ok_injective run; exact storage
  | some argument =>
    obtain ⟨⟨applied, middle⟩, call, run⟩ := bind_eq_ok run
    exact ih _ _ _ _ _ run (Terms.public_node_arena_wf storage call)

/-- The public application spine constructor preserves syntax storage validity. -/
theorem apps_arena_wf {terms function args result after}
    (storage : ArenaWF terms.scope.nodes)
    (run : term.Terms.apps terms function args = ok (result, after)) : ArenaWF after.scope.nodes := by
  unfold term.Terms.apps at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  exact apps_loop_arena_wf _ _ _ _ _ run storage

/-- An application spine retains the original head handle and each exact application node. -/
inductive StoredApplications (terms : term.Terms) (head : U32) : List U32 → U32 → Prop
  | nil : StoredApplications terms head [] head
  | snoc {arguments function argument result} : StoredApplications terms head arguments function →
      (arenaData terms.scope.nodes)[result.val]? = some (.App function argument) →
      StoredApplications terms head (arguments ++ [argument]) result

/-- Appending term nodes retains the exact application spine. -/
theorem StoredApplications.mono {before after head arguments result}
    (spine : StoredApplications before head arguments result)
    (growth : ArenaExtends before.scope.nodes after.scope.nodes) :
    StoredApplications after head arguments result := by
  induction spine with
  | nil => exact .nil
  | snoc previous node ih => exact .snoc ih (growth _ _ node)

/-- The application loop extends an exact stored spine with precisely the iterator's remaining arguments. -/
theorem apps_loop_shape :
    ∀ iter terms function result after head leading,
      ArenaWF terms.scope.nodes →
      StoredApplications terms head leading function →
      term.Terms.apps_loop iter terms function = ok (result, after) →
      ArenaExtends terms.scope.nodes after.scope.nodes ∧
        StoredApplications after head (leading ++ iter.slice.val.drop iter.i) result := by
  partial_induct term.Terms.apps_loop
  intro rec ih iter terms function result after head leading storage spine run
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  have remaining := slice_next_remaining U32 _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective run
    exact ⟨.refl _, by simpa only [remaining, List.append_nil] using spine⟩
  | some argument =>
    obtain ⟨⟨applied, middle⟩, call, run⟩ := bind_eq_ok run
    obtain ⟨growth, stored⟩ := app_shape storage call
    have extended : StoredApplications middle head (leading ++ [argument]) applied :=
      .snoc (spine.mono growth) stored
    obtain ⟨tailGrowth, tail⟩ := ih _ _ _ _ _ _ _ (Terms.public_node_arena_wf storage call) extended run
    dsimp only at remaining
    refine ⟨fun id node stored => tailGrowth id node (growth id node stored), ?_⟩
    simpa only [remaining, List.append_assoc, List.singleton_append] using tail

/-- The public application constructor extends an exact spine in argument order. -/
theorem apps_shape_extend {terms after head leading function arguments result}
    (storage : ArenaWF terms.scope.nodes)
    (spine : StoredApplications terms head leading function)
    (run : term.Terms.apps terms function arguments = ok (result, after)) :
    ArenaExtends terms.scope.nodes after.scope.nodes ∧
      StoredApplications after head (leading ++ arguments.val) result := by
  unfold term.Terms.apps at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  simpa using apps_loop_shape _ _ _ _ _ _ _ storage spine run

/-- Two application calls construct the rule RHS applied to its formal leading and constructor fields, preserving its original stored handle at the head. -/
theorem rule_apps_shape {terms middle after rhs leading fields prefixed applied}
    (storage : ArenaWF terms.scope.nodes)
    (first : term.Terms.apps terms rhs leading = ok (prefixed, middle))
    (second : term.Terms.apps middle prefixed fields = ok (applied, after)) :
    StoredApplications after rhs (leading.val ++ fields.val) applied := by
  obtain ⟨_, initial⟩ := apps_shape_extend storage (.nil : StoredApplications terms rhs [] rhs) first
  simpa only [List.nil_append] using (apps_shape_extend (apps_arena_wf storage first) initial second).2

/-- A structurally matched engine reads every stored application as the same application in its evaluator world. -/
theorem StoredApplications.in_world {W G frame names engine head arguments result}
    (spine : StoredApplications engine.t head arguments result)
    (invariant : Nbe.Inv W G frame names engine) : Nbe.AppliedTerms W head arguments result := by
  induction spine with
  | nil => exact .nil
  | snoc previous node ih => exact .snoc ih (invariant.worldNode node)

/-- The actual RHS application calls and their accepted full inference certify the original RHS, under its source universe parameters. Later term allocation is allowed, while the checking world and derivation remain explicit. -/
theorem fullCheckTemplate_of_rule_apps {W G frame names engine terms middle after rhs leading fields prefixed applied parameters}
    (storage : ArenaWF terms.scope.nodes)
    (first : term.Terms.apps terms rhs leading = ok (prefixed, middle))
    (second : term.Terms.apps middle prefixed fields = ok (applied, after))
    (growth : ArenaExtends after.scope.nodes engine.t.scope.nodes)
    (invariant : Nbe.Inv W G frame names engine)
    (checked : Nbe.FullCheckTemplate W parameters applied) : Nbe.FullCheckTemplate W parameters rhs := by
  obtain ⟨sourceFrame, type, params, inference⟩ := checked
  exact Nbe.FullCheckTemplate.of_applied
    (((rule_apps_shape storage first second).mono growth).in_world invariant) params inference

end Kernel.Proof.Inductive
