import Proof.Inductive.NodeScan
import Proof.Levels.Scope
import Proof.Inductive.Syntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! # Member occurrence scans

`inductive.has_occ t e names` scans the stored syntax of `e` for a constant
whose name handle is among `names`. A negative verdict means no constant of the
expression's reading is a member, when the member names read exactly from those
handles. -/

/-- A handle the occurrence scan accepts without descending: a node with no children that is not a member constant. -/
def occLeaf (t : term.Terms) (names : Slice U32) (handle : U32) : Prop :=
  ∃ node, (arenaData t.scope.nodes)[handle.val]? = some node ∧ nodeChildren node = [] ∧
    ∀ n us, node = .Const n us → n ∉ names.val

/-- The nodes the occurrence scan descends through. -/
def occDescends : expr_ast.Node → Prop
  | .App .. | .Lam .. | .Pi .. | .Let .. | .Proj .. => True
  | _ => False

private theorem occ_loop_certificate (names : Slice U32) (t : term.Terms) (nodes : ArenaWF t.scope.nodes) :
    ∀ todo seen, inductive.has_occ_loop names todo t seen = ok false →
      ScanCertificate t (occLeaf t names) occDescends todo seen := by
  partial_induct inductive.has_occ_loop
  intro rec ih todo seen run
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
        ScanStep t (occLeaf t names) occDescends (fun i => i ∈ next.val ∨ scanMember nextSeen i) handle →
        rec next nextSeen = ok false → ScanCertificate t (occLeaf t names) occDescends todo seen := by
      intro next nextSeen retained seenGrowth current call
      obtain ⟨known, coverage, steps⟩ := ih next nextSeen call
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
    obtain ⟨⟨fresh, nextSeen⟩, insertCall, run⟩ := bind_eq_ok run
    have members := scan_insert_members insertCall
    cases fresh with
    | false =>
      dsimp! only at run
      obtain ⟨known, coverage, steps⟩ := ih rest nextSeen run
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
      dsimp! only at run
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at run
      obtain ⟨node, nodeCall, run⟩ := bind_eq_ok run
      have stored : (arenaData t.scope.nodes)[handle.val]? = some node := by
        simpa using Terms.node_index nodeCall nodes
      have leaf : ∀ (h : nodeChildren node = []), (∀ n us, node = .Const n us → n ∉ names.val) →
          ScanStep t (occLeaf t names) occDescends (fun i => i ∈ rest.val ∨ scanMember nextSeen i) handle :=
        fun h hc => .inl ⟨node, stored, h, hc⟩
      cases node <;> dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
      all_goals simp only [Aeneas.Std.bind_assoc, bind_ok] at run
      case Const n us =>
        simp only [Levels.contains_spec, bind_ok] at run
        split at run
        · simp at run
        · rename_i absent
          simp only [bind_ok] at run
          exact finish rest nextSeen (fun _ member => member) (fun i member => (members.1 i).mp member)
            (leaf rfl fun n' us' h => by cases h; simpa using absent) run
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
        exact finish rest nextSeen (fun _ member => member) (fun i member => (members.1 i).mp member)
          (leaf rfl fun _ _ h => nomatch h) run

/-- The member constant handles read exactly the member names: a constant reading a member name has a member handle. -/
def MemberHandlesRead (environment : env.Environment) (names : Slice U32) (members : List ConLeche.Name) : Prop :=
  ∀ n nm, NameReads environment.name_keys n nm → ConLeche.Name.ofLeanName nm ∈ members → n ∈ names.val

private theorem occurs_closed {t environment locals names members}
    (read : MemberHandlesRead environment names members) {known : U32 → Prop}
    (steps : ∀ handle, known handle → ScanStep t (occLeaf t names) occDescends known handle) :
    ∀ {handle expression}, ExprReads t environment locals handle expression → known handle →
      occurs members expression = false := by
  intro handle expression reading
  induction reading with
  | bound | free | sort | nat | str => intro _; rfl
  | @const i n us nm levels node nameRead _ =>
    intro included
    rcases steps _ included with ⟨stored, same, _, notMember⟩ | ⟨stored, same, kind, _⟩
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      have absent := notMember n us rfl
      simp only [occurs, List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
      intro m mem heq
      exact absent (read n nm nameRead (heq ▸ mem))
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      exact kind.elim
  | app node _ _ ih₁ ih₂ | lam node _ _ ih₁ ih₂ | pi node _ _ ih₁ ih₂ =>
    intro included
    rcases steps _ included with ⟨stored, same, empty, _⟩ | ⟨stored, same, _, deps⟩
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      simp [nodeChildren] at empty
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      simp [occurs, ih₁ (deps _ (by simp [nodeChildren])), ih₂ (deps _ (by simp [nodeChildren]))]
  | letE node _ _ _ ih₁ ih₂ ih₃ =>
    intro included
    rcases steps _ included with ⟨stored, same, empty, _⟩ | ⟨stored, same, _, deps⟩
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      simp [nodeChildren] at empty
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      simp [occurs, ih₁ (deps _ (by simp [nodeChildren])), ih₂ (deps _ (by simp [nodeChildren])),
        ih₃ (deps _ (by simp [nodeChildren]))]
  | proj node _ _ ih =>
    intro included
    rcases steps _ included with ⟨stored, same, empty, _⟩ | ⟨stored, same, _, deps⟩
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      simp [nodeChildren] at empty
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      simp [occurs, ih (deps _ (by simp [nodeChildren]))]

/-- **A negative occurrence scan certifies no member occurrence**: when `has_occ` finds no member constant handle, the expression's reading mentions no member name. -/
theorem has_occ_false {t environment locals handle expression} {names : Slice U32}
    {members : List ConLeche.Name} (nodes : ArenaWF t.scope.nodes)
    (read : MemberHandlesRead environment names members)
    (run : inductive.has_occ t handle names = ok false)
    (reading : ExprReads t environment locals handle expression) : occurs members expression = false := by
  unfold inductive.has_occ at run
  simp only [lift, bind_ok] at run
  obtain ⟨seen, initial, run⟩ := bind_eq_ok run
  obtain ⟨known, root, steps⟩ := (occ_loop_certificate names t nodes _ seen run).root
    (handle := handle) (scan_default_empty initial) (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make])
  exact occurs_closed read steps reading root

end Kernel.Proof.Inductive
