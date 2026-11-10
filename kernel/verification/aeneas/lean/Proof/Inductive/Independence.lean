import Proof.Inductive.NodeScan
import Proof.Inductive.IndependentPositive
import Proof.Terms.Metadata
import Proof.Levels.Scope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! # Independence scans

`inductive.independent t e fields` rejects `e` when its stored syntax mentions
one of the locals `fields`. The scan skips every node whose metadata bounds its
locals below the least field local. A successful scan means the expression's
reading mentions none of the field locals. -/

theorem mentionsLocal_lt_fvarRange {i : Nat} :
    ∀ {x : ConLeche.Expr}, mentionsLocal i x = true → i < x.fvarRange := by
  intro x
  induction x with
  | fvar j ty => simp only [mentionsLocal, beq_iff_eq, ConLeche.Expr.fvarRange]; omega
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    simp only [mentionsLocal, Bool.or_eq_true, ConLeche.Expr.fvarRange]
    rintro (h | h)
    · exact Nat.lt_of_lt_of_le (iha h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ihb h) (Nat.le_max_right _ _)
  | letE a v b iha ihv ihb =>
    simp only [mentionsLocal, Bool.or_eq_true, ConLeche.Expr.fvarRange]
    rintro ((h | h) | h)
    · exact Nat.lt_of_lt_of_le (iha h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    · exact Nat.lt_of_lt_of_le (ihv h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    · exact Nat.lt_of_lt_of_le (ihb h) (Nat.le_max_right _ _)
  | proj _ _ a ih => simpa only [mentionsLocal, ConLeche.Expr.fvarRange] using ih
  | _ => simp [mentionsLocal]

private abbrev indexIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter U32)
    inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32

private theorem collect_indices_loop :
    ∀ iter acc out, ArenaWF (iter.f : term.Terms).scope.nodes →
      alloc.vec.FromIteratorVec.iterToList indexIterator iter acc = ok out →
      (∀ j ∈ acc, j ∈ out) ∧ ∀ h ∈ iter.iter.slice.val.drop iter.iter.i, ∀ j,
        (arenaData (iter.f : term.Terms).scope.nodes)[h.val]? = some (.Free j) → j ∈ out := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih iter acc out nodes h
  dsimp only at h
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    StdModel.mapIterator StdModel.mapNext at h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok,
      inductive.independent.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32U32.call_mut,
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨node, nodeCall, h⟩ := bind_eq_ok h
    have stored := Terms.node_index nodeCall nodes
    cases node <;> simp only at h
    all_goals try simp at h
    case Free index =>
      obtain ⟨retained, later⟩ := ih _ _ _ (by exact nodes) h
      refine ⟨fun j member => retained j (List.mem_cons_of_mem _ member), ?_⟩
      intro handle member j node
      rw [List.drop_eq_getElem_cons hbound] at member
      rcases List.mem_cons.mp member with rfl | member
      · have value : (arenaData (iter.f : term.Terms).scope.nodes)[(iter.iter.slice[iter.iter.i] : U32).val]? =
            some (.Free index) := by simpa using stored
        have current : (iter.iter.slice[iter.iter.i] : U32) = iter.iter.slice.val[iter.iter.i] := rfl
        rw [current] at value
        have same := Option.some.inj (node.symm.trans value)
        cases same
        exact retained _ List.mem_cons_self
      · exact later handle (by simpa using member) j node
  · simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.iter.slice.val.length ≤ iter.iter.i := by scalar_tac
    refine ⟨fun j member => by simpa using member, ?_⟩
    simp [List.drop_eq_nil_iff.mpr hi]

private theorem min_loop_lower :
    ∀ (self : core.slice.iter.Iter U32) (best out : U32),
      StdModel.minLoop (core.iter.traits.iterator.IteratorSliceIter U32)
        (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU32) self best = ok out →
      out.val ≤ best.val ∧ ∀ x ∈ self.slice.val.drop self.i, out.val ≤ x.val := by
  partial_induct StdModel.minLoop
  intro rec ih self best out h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok, Shared0A.Insts.CoreCmpOrd.cmp, liftFun2] at h
    obtain ⟨bestBound, laterBound⟩ := ih _ _ _ h
    rw [List.drop_eq_getElem_cons (by scalar_tac)]
    split at bestBound
    · next greater =>
      have current : (self.slice[self.i] : U32).val = (self.slice.val[self.i]).val := rfl
      have lt := greater
      simp only [core.cmp.impls.OrdU32.cmp, Nat.compare_eq_gt] at lt
      refine ⟨by omega, ?_⟩
      intro x member
      rcases List.mem_cons.mp member with rfl | member
      · exact bestBound
      · exact laterBound x (by simpa using member)
    · next notGreater =>
      have current : (self.slice[self.i] : U32).val = (self.slice.val[self.i]).val := rfl
      have le : best.val ≤ (self.slice[self.i] : U32).val := by
        simp only [core.cmp.impls.OrdU32.cmp, Nat.compare_eq_gt] at notGreater
        omega
      refine ⟨bestBound, ?_⟩
      intro x member
      rcases List.mem_cons.mp member with rfl | member
      · omega
      · exact laterBound x (by simpa using member)
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : self.slice.val.length ≤ self.i := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi]

/-- The least element of a nonempty slice bounds every element; an empty minimum means an empty slice. -/
theorem slice_min_spec {s : Slice U32} {o : Option U32}
    (h : core.iter.traits.iterator.Iterator.min.default (core.iter.traits.iterator.IteratorSliceIter U32)
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU32) ⟨s, 0⟩ = ok o) :
    match o with
    | none => s.val = []
    | some first => ∀ x ∈ s.val, first.val ≤ x.val := by
  unfold core.iter.traits.iterator.Iterator.min.default at h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok] at h
    obtain ⟨least, loop, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨bestBound, laterBound⟩ := min_loop_lower _ _ _ loop
    intro x member
    rw [← List.drop_zero (l := s.val), List.drop_eq_getElem_cons (by simpa using hbound)] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact bestBound
    · exact laterBound x (by simpa using member)
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    have empty : s.val.length = 0 := by scalar_tac
    exact List.length_eq_zero_iff.mp empty

/-- A handle the independence scan accepts without descending: every reading of it avoids the field locals. -/
def avoidsLeaf (t : term.Terms) (environment : env.Environment) (locals : U32 → Option ConLeche.Expr)
    (avoid : List Nat) (handle : U32) : Prop :=
  ∀ x, ExprReads t environment locals handle x → Avoids avoid x

private theorem independent_loop_certificate {environment locals} {avoid : List Nat} :
    ∀ todo t e indices first seen, ArenaWF t.scope.nodes → ArenaWF t.scope.meta →
      Terms.MetadataWF t environment locals →
      (∀ a ∈ avoid, first.val ≤ a) → (∀ a ∈ avoid, ∃ j ∈ indices.val, j.val = a) →
      inductive.independent_loop todo t e indices first seen = ok (.inl ()) →
      ScanCertificate t (avoidsLeaf t environment locals avoid) compoundNode todo seen := by
  partial_induct inductive.independent_loop
  intro rec ih todo t e indices first seen nodes metas metadata below listed run
  dsimp only at run
  obtain ⟨⟨item, rest⟩, pop, run⟩ := bind_eq_ok run
  have popData : todo.val.getLast? = item ∧ rest.val = todo.val.take (todo.val.length - 1) := by
    cases Result.ok_injective pop
    exact ⟨rfl, by simp [alloc.vec.Vec.val, alloc.vec.Vec.from]⟩
  cases item with
  | none =>
    have empty : todo.val = [] := List.getLast?_eq_none_iff.mp popData.1
    exact ⟨fun _ => False, by simp [empty], by simp⟩
  | some handle =>
    obtain ⟨initialPart, eq⟩ := List.getLast?_eq_some_iff.mp popData.1
    have restData : rest.val = initialPart := by simp [popData.2, eq]
    have todoData : todo.val = rest.val ++ [handle] := by rw [restData]; exact eq
    have finish : ∀ next nextSeen,
        (∀ i ∈ rest.val, i ∈ next.val) →
        (∀ i, scanMember nextSeen i → i = handle ∨ scanMember seen i) →
        ScanStep t (avoidsLeaf t environment locals avoid) compoundNode
          (fun i => i ∈ next.val ∨ scanMember nextSeen i) handle →
        rec next t e indices first nextSeen = ok (.inl ()) →
        ScanCertificate t (avoidsLeaf t environment locals avoid) compoundNode todo seen := by
      intro next nextSeen retained seenGrowth current call
      obtain ⟨known, coverage, steps⟩ := ih next t e indices first nextSeen nodes metas metadata below listed call
      let enlarged := fun i => known i ∨ i = handle
      have grow : ∀ i, known i ∨ scanMember nextSeen i → enlarged i ∨ scanMember seen i := by
        intro i included
        rcases included with included | included
        · exact .inl (.inl included)
        · rcases seenGrowth i included with same | included
          · exact .inl (.inr same)
          · exact .inr included
      refine ⟨enlarged, ?_, ?_⟩
      · intro i included
        rw [todoData] at included
        rcases List.mem_append.mp included with included | included
        · exact grow i (coverage i (retained i included))
        · exact .inl (.inr (by simpa using included))
      · intro i included
        rcases included with included | rfl
        · exact (steps i included).mono grow
        · exact current.mono (fun i included => grow i (included.elim (coverage i) Or.inr))
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at run
    obtain ⟨record, recordCall, run⟩ := bind_eq_ok run
    by_cases cutoff : record.free ≤ first
    · simp only [cutoff, ↓reduceIte, bind_ok] at run
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
      apply finish rest seen (fun _ member => member) (fun _ member => .inr member) (.inl ?_) run
      intro x reading a member
      have bound := (metadata.index metas reading recordCall).free
      cases mentions : mentionsLocal a x with
      | false => rfl
      | true =>
        have := mentionsLocal_lt_fvarRange mentions
        have := below a member
        have : record.free.val ≤ first.val := cutoff
        omega
    · simp only [cutoff, ↓reduceIte, Aeneas.Std.bind_assoc] at run
      obtain ⟨⟨fresh, nextSeen⟩, insertCall, run⟩ := bind_eq_ok run
      have members := scan_insert_members insertCall
      cases fresh with
      | false =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
        obtain ⟨known, coverage, steps⟩ := ih rest t e indices first nextSeen nodes metas metadata below listed run
        have grow : ∀ i, known i ∨ scanMember nextSeen i → known i ∨ scanMember seen i := by
          intro i included
          rcases included with included | included
          · exact .inl included
          · rcases (members.1 i).mp included with rfl | included
            · exact .inr (members.2 rfl)
            · exact .inr included
        refine ⟨known, ?_, fun i included => (steps i included).mono grow⟩
        intro i included
        rw [todoData] at included
        rcases List.mem_append.mp included with included | included
        · exact grow i (coverage i included)
        · have same : i = handle := by simpa using included
          subst i
          exact .inr (members.2 rfl)
      | true =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        try simp only [↓reduceIte, Aeneas.Std.bind_assoc] at run
        obtain ⟨node, nodeCall, run⟩ := bind_eq_ok run
        have stored : (arenaData t.scope.nodes)[handle.val]? = some node := by
          simpa using Terms.node_index nodeCall nodes
        have leaf : (∀ x, ExprReads t environment locals handle x → Avoids avoid x) →
            ScanStep t (avoidsLeaf t environment locals avoid) compoundNode
              (fun i => i ∈ rest.val ∨ scanMember nextSeen i) handle := .inl
        have inert : (∀ x, ExprReads t environment locals handle x → ∀ a, mentionsLocal a x = false) →
            ScanStep t (avoidsLeaf t environment locals avoid) compoundNode
              (fun i => i ∈ rest.val ∨ scanMember nextSeen i) handle :=
          fun h => leaf fun x reading a _ => h x reading a
        cases node <;> dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        all_goals simp only [Aeneas.Std.bind_assoc, bind_ok] at run
        case Free index =>
          simp only [alloc.vec.Vec.deref, Levels.contains_spec, bind_ok] at run
          split at run
          · obtain ⟨verdict, errorCall, run⟩ := bind_eq_ok run
            obtain ⟨_, _, errorCall⟩ := bind_eq_ok errorCall
            cases Result.ok_injective errorCall
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
            simp at run
          · rename_i absent
            try simp only [bind_ok] at run
            apply finish rest nextSeen (fun _ member => member) (fun i member => (members.1 i).mp member)
              (leaf ?_) run
            intro x reading a member
            obtain ⟨_, same, read⟩ := Terms.exprReads_node reading
            cases Option.some.inj (stored.symm.trans same)
            cases read with
            | free _ =>
              simp only [mentionsLocal, beq_eq_false_iff_ne]
              rintro rfl
              obtain ⟨j, jMember, value⟩ := listed _ member
              have : j = index := UScalar.eq_of_val_eq value
              subst this
              exact absent (by simpa using jMember)
        case App first second | Lam first second | Pi first second =>
          obtain ⟨next, firstPush, run⟩ := bind_eq_ok run
          obtain ⟨last, secondPush, run⟩ := bind_eq_ok run
          have data : last.val = rest.val ++ [first, second] := by
            simp [scan_push_data firstPush, scan_push_data secondPush, List.append_assoc]
          apply finish last nextSeen (by intro i included; rw [data]; exact List.mem_append_left _ included)
            (fun i member => (members.1 i).mp member) (.inr ⟨_, stored, trivial, ?_⟩) run
          intro i member
          have listed : i ∈ last.val := by
            simpa only [nodeChildren, data, List.mem_append, List.mem_cons, List.mem_singleton] using Or.inr member
          exact .inl listed
        case Let first second third =>
          obtain ⟨next, firstPush, run⟩ := bind_eq_ok run
          obtain ⟨next', secondPush, run⟩ := bind_eq_ok run
          obtain ⟨last, thirdPush, run⟩ := bind_eq_ok run
          have data : last.val = rest.val ++ [first, second, third] := by
            simp [scan_push_data firstPush, scan_push_data secondPush, scan_push_data thirdPush, List.append_assoc]
          apply finish last nextSeen (by intro i included; rw [data]; exact List.mem_append_left _ included)
            (fun i member => (members.1 i).mp member) (.inr ⟨_, stored, trivial, ?_⟩) run
          intro i member
          exact .inl (by simpa only [nodeChildren, data, List.mem_append] using Or.inr member)
        case Proj renderedName index body =>
          obtain ⟨last, push, run⟩ := bind_eq_ok run
          have data := scan_push_data push
          apply finish last nextSeen (by intro i included; rw [data]; exact List.mem_append_left _ included)
            (fun i member => (members.1 i).mp member) (.inr ⟨_, stored, trivial, ?_⟩) run
          intro i member
          exact .inl (by simpa only [nodeChildren, data, List.mem_append] using Or.inr member)
        all_goals
          apply finish rest nextSeen (fun _ member => member) (fun i member => (members.1 i).mp member)
            (inert ?_) run
          intro x reading a
          obtain ⟨_, same, read⟩ := Terms.exprReads_node reading
          cases Option.some.inj (stored.symm.trans same)
          cases read; rfl

private theorem avoids_closed {t environment locals avoid} {known : U32 → Prop}
    (steps : ∀ handle, known handle → ScanStep t (avoidsLeaf t environment locals avoid) compoundNode known handle) :
    ∀ {handle expression}, ExprReads t environment locals handle expression → known handle →
      Avoids avoid expression := by
  intro handle expression reading
  induction reading with
  | bound node | free node _ | sort node _ | nat node _ | str node =>
    intro included
    rcases steps _ included with leaf | ⟨stored, same, kind, _⟩
    · exact leaf _ (by constructor <;> assumption)
    · cases Option.some.inj (same.symm.trans node); simp [compoundNode] at kind
  | const node nameRead levelsRead =>
    intro included
    rcases steps _ included with leaf | ⟨stored, same, kind, _⟩
    · exact leaf _ (.const node nameRead levelsRead)
    · cases Option.some.inj (same.symm.trans node); simp [compoundNode] at kind
  | app node first second ih₁ ih₂ | lam node first second ih₁ ih₂ | pi node first second ih₁ ih₂ =>
    intro included
    rcases steps _ included with leaf | ⟨stored, same, _, deps⟩
    · first
        | exact leaf _ (.app node first second)
        | exact leaf _ (.lam node first second)
        | exact leaf _ (.pi node first second)
    · cases Option.some.inj (same.symm.trans node)
      intro a member
      simp [mentionsLocal, ih₁ (deps _ (by simp [nodeChildren])) a member,
        ih₂ (deps _ (by simp [nodeChildren])) a member]
  | letE node first second third ih₁ ih₂ ih₃ =>
    intro included
    rcases steps _ included with leaf | ⟨stored, same, _, deps⟩
    · exact leaf _ (.letE node first second third)
    · cases Option.some.inj (same.symm.trans node)
      intro a member
      simp [mentionsLocal, ih₁ (deps _ (by simp [nodeChildren])) a member,
        ih₂ (deps _ (by simp [nodeChildren])) a member, ih₃ (deps _ (by simp [nodeChildren])) a member]
  | proj node nameRead body ih =>
    intro included
    rcases steps _ included with leaf | ⟨stored, same, _, deps⟩
    · exact leaf _ (.proj node nameRead body)
    · cases Option.some.inj (same.symm.trans node)
      intro a member
      simp [mentionsLocal, ih (deps _ (by simp [nodeChildren])) a member]

/-- **A successful independence scan certifies avoidance**: when `independent` accepts `e` against the field handles `fields`, the reading of `e` mentions none of the locals those handles read as. -/
theorem independent_avoids {t environment locals handle expression} {fields : Slice U32} {avoid : List Nat}
    (nodes : ArenaWF t.scope.nodes) (metas : ArenaWF t.scope.meta)
    (metadata : Terms.MetadataWF t environment locals)
    (fieldLocals : ∀ a ∈ avoid, ∃ field ∈ fields.val, ∃ type, ExprReads t environment locals field (.fvar a type))
    (run : inductive.independent t handle fields = ok (.Ok ()))
    (reading : ExprReads t environment locals handle expression) : Avoids avoid expression := by
  unfold inductive.independent at run
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_ok] at run
  obtain ⟨indices, indicesCall, run⟩ := bind_eq_ok run
  have collected : ∀ field ∈ fields.val, ∀ j,
      (arenaData t.scope.nodes)[field.val]? = some (.Free j) → j ∈ indices.val := by
    unfold core.iter.traits.iterator.Iterator.collect.default
      core.iter.traits.collect.FromIteratorVec alloc.vec.FromIteratorVec.from_iter at indicesCall
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at indicesCall
    obtain ⟨list, collection, indicesCall⟩ := bind_eq_ok indicesCall
    obtain ⟨-, later⟩ := collect_indices_loop _ _ _ nodes collection
    split at indicesCall
    · cases Result.ok_injective indicesCall
      intro field member j node
      simpa using later field (by simpa using member) j node
    · simp at indicesCall
  have listed : ∀ a ∈ avoid, ∃ j ∈ indices.val, j.val = a := by
    intro a member
    obtain ⟨field, fieldMember, type, fieldReading⟩ := fieldLocals a member
    cases fieldReading with
    | @free _ j _ node _ => exact ⟨j, collected field fieldMember j node, rfl⟩
  obtain ⟨least, leastCall, run⟩ := bind_eq_ok run
  have bounds := slice_min_spec leastCall
  have derefData : (alloc.vec.Vec.deref indices).val = indices.val := by simp [alloc.vec.Vec.deref]
  cases least with
  | none =>
    intro a member
    obtain ⟨j, jMember, -⟩ := listed a member
    simp only [derefData] at bounds
    simp [bounds] at jMember
  | some first =>
    simp only [lift, bind_ok] at run
    obtain ⟨seen, initial, run⟩ := bind_eq_ok run
    obtain ⟨verdict, loop, run⟩ := bind_eq_ok run
    cases verdict with
    | inr => simp at run
    | inl =>
      have below : ∀ a ∈ avoid, first.val ≤ a := by
        intro a member
        obtain ⟨j, jMember, rfl⟩ := listed a member
        exact bounds j (by rw [derefData]; exact jMember)
      obtain ⟨known, root, steps⟩ := (independent_loop_certificate _ t handle indices first seen nodes metas metadata
        below listed loop).root (handle := handle) (scan_default_empty initial)
        (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make])
      exact avoids_closed steps reading root

end Kernel.Proof.Inductive
