import Proof.Inductive.SuppliedUniverseGuard
import Proof.Terms.Memo
import Proof.Terms.LevelEquiv
import Proof.Levels.Scope

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private abbrev Seen := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global
private def member (seen : Seen) (handle : U32) : Prop := (handle, ()) ∈ seen.map.contents.entries

private def children : expr_ast.Node → List U32
  | .App a b | .Lam a b | .Pi a b => [a, b]
  | .Let a v b => [a, v, b]
  | .Proj _ _ a => [a]
  | _ => []

private def compound : expr_ast.Node → Prop
  | .Sort _ | .Const _ _ => False
  | _ => True

private def Good (t : term.Terms) (environment : env.Environment) (parameters : List ConLeche.Name)
    (handle : U32) : Prop :=
  ∀ expression, ExprReads t environment noLocals handle expression → Terms.UniverseSupported parameters expression

private def Step (t : term.Terms) (environment : env.Environment) (parameters : List ConLeche.Name)
    (known : U32 → Prop) (handle : U32) : Prop :=
  Good t environment parameters handle ∨ ∃ node,
    (arenaData t.scope.nodes)[handle.val]? = some node ∧ compound node ∧
      ∀ child ∈ children node, known child

private theorem Step.mono {t environment parameters known known' handle}
    (step : Step t environment parameters known handle) (growth : ∀ i, known i → known' i) :
    Step t environment parameters known' handle := by
  rcases step with good | ⟨node, reading, kind, deps⟩
  · exact .inl good
  · exact .inr ⟨node, reading, kind, fun i member => growth i (deps i member)⟩

private theorem closed_steps {t environment parameters known}
    (steps : ∀ handle, known handle → Step t environment parameters known handle)
    {handle expression} (reading : ExprReads t environment noLocals handle expression)
    (included : known handle) : Terms.UniverseSupported parameters expression := by
  induction reading with
  | free _ impossible => cases impossible
  | bound node | nat node _ | str node => intro left right agree; rfl
  | sort node level | const node renderedName levels =>
    rcases steps _ included with good | ⟨stored, same, kind, deps⟩
    · exact good _ (by constructor <;> assumption)
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      exact False.elim kind
  | app node first second ih₁ ih₂ | lam node first second ih₁ ih₂ | pi node first second ih₁ ih₂ =>
    rcases steps _ included with good | ⟨stored, same, kind, deps⟩
    · exact good _ (by constructor <;> assumption)
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      have first := ih₁ (deps _ (by simp [children]))
      have second := ih₂ (deps _ (by simp [children]))
      intro left right agree
      simp only [Terms.evalLevels, first left right agree, second left right agree]
  | letE node first second third ih₁ ih₂ ih₃ =>
    rcases steps _ included with good | ⟨stored, same, kind, deps⟩
    · exact good _ (.letE node first second third)
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      intro left right agree
      simp only [Terms.evalLevels, ih₁ (deps _ (by simp [children])) left right agree,
        ih₂ (deps _ (by simp [children])) left right agree,
        ih₃ (deps _ (by simp [children])) left right agree]
  | proj node renderedName body ih =>
    rcases steps _ included with good | ⟨stored, same, kind, deps⟩
    · exact good _ (.proj node renderedName body)
    · have eq := Option.some.inj (same.symm.trans node)
      subst stored
      intro left right agree
      simp only [Terms.evalLevels, ih (deps _ (by simp [children])) left right agree]

private theorem level_nonpolymorphic {level : ConLeche.Level} (left right : ConLeche.Name → Nat)
    (flag : level.hasParam = false) : level.eval left = level.eval right := by
  induction level <;> simp_all [ConLeche.Level.hasParam, ConLeche.Level.eval]

private theorem nonpolymorphic_supported {expression : ConLeche.Expr} {parameters}
    (closed : expression.hasFvar = false) (flag : Terms.storedHasLevelParam expression = false) :
    Terms.UniverseSupported parameters expression := by
  intro left right agree
  induction expression <;> simp_all [ConLeche.Expr.hasFvar, Terms.storedHasLevelParam, Terms.evalLevels]
  · exact congrArg Terms.numeralLevel (level_nonpolymorphic left right flag)
  · intro level member
    exact congrArg Terms.numeralLevel (level_nonpolymorphic left right (flag level member))

private theorem insert_members {seen after : Seen} {handle fresh}
    (run : std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher seen handle = ok (fresh, after)) :
    (∀ i, member after i ↔ i = handle ∨ member seen i) ∧ (fresh = false → member seen handle) := by
  classical
  unfold std.collections.hash.set.HashSet.insert at run
  obtain ⟨⟨old, updated⟩, insertion, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have contents := Terms.map_insert_contents Terms.u32_eq_spec insertion
  constructor
  · intro i
    simp only [member, contents, Model.FiniteMap.put, Model.FiniteMap.erase,
      List.mem_cons, Prod.mk.injEq, true_and, and_true, List.mem_filter, decide_eq_true_eq]
    tauto
  · intro occupied
    unfold std.collections.hash.map.HashMap.insert at insertion
    rw [Model.search_identity _ Terms.u32_eq_spec] at insertion
    obtain ⟨found, finding, insertion⟩ := bind_eq_ok insertion
    obtain ⟨_, _, insertion⟩ := bind_eq_ok insertion
    cases Result.ok_injective insertion
    cases found with
    | none => simp at occupied
    | some entry =>
      have key := Model.find_key _ _ _ (Result.ok_injective finding)
      have mem := List.mem_of_find?_eq_some (Result.ok_injective finding)
      rcases entry with ⟨i, value⟩
      cases value
      simpa only [member, ← key] using mem

private theorem push_data {todo next : alloc.vec.Vec U32} {handle}
    (run : alloc.vec.Vec.push todo handle = ok next) : next.val = todo.val ++ [handle] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run; simp
  · simp at run

private def ScanCertificate (t : term.Terms) (environment : env.Environment)
    (parameters : List ConLeche.Name) (todo : alloc.vec.Vec U32) (seen : Seen) : Prop :=
  ∃ known : U32 → Prop,
    (∀ handle ∈ todo.val, known handle ∨ member seen handle) ∧
    ∀ handle, known handle → Step t environment parameters (fun i => known i ∨ member seen i) handle

private theorem params_within_loop_certificate {environment parameters ps}
    (params : Levels.ParamsRead environment.name_keys ps.val parameters) :
    ∀ todo t seen, ArenaWF t.scope.nodes → ArenaWF t.scope.meta → ArenaWF t.u.levels →
      Terms.MetadataWF t environment noLocals →
      inductive.params_within_loop ps todo t seen = ok true →
      ScanCertificate t environment parameters todo seen := by
  partial_induct inductive.params_within_loop
  intro rec ih todo t seen nodes metas levels invariant run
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
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at run
    obtain ⟨metadata, metadataCall, run⟩ := bind_eq_ok run
    have finish : ∀ next nextSeen,
        (∀ i ∈ rest.val, i ∈ next.val) →
        (∀ i, member nextSeen i → i = handle ∨ member seen i) →
        Step t environment parameters (fun i => i ∈ next.val ∨ member nextSeen i) handle →
        rec next t nextSeen = ok true → ScanCertificate t environment parameters todo seen := by
      intro next nextSeen retained seenGrowth current call
      obtain ⟨known, coverage, steps⟩ := ih next t nextSeen nodes metas levels invariant call
      let enlarged := fun i => known i ∨ i = handle
      have grow : ∀ i, known i ∨ member nextSeen i → enlarged i ∨ member seen i := by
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
    cases flag : metadata.polymorphic with
    | false =>
      simp only [flag, Bool.false_eq_true, ↓reduceIte] at run
      apply finish rest seen (fun _ member => member) (fun _ member => .inr member) (.inl ?_) run
      intro expression reading
      have exactFlag := invariant.index metas reading metadataCall
      exact nonpolymorphic_supported (Terms.ExprReads.noLocals_hasFvar reading)
        (exactFlag.polymorphic.symm.trans flag)
    | true =>
      simp only [flag, ↓reduceIte] at run
      obtain ⟨⟨fresh, nextSeen⟩, insertCall, run⟩ := bind_eq_ok run
      have members := insert_members insertCall
      cases fresh with
      | false =>
        dsimp! only at run
        obtain ⟨known, coverage, steps⟩ := ih rest t nextSeen nodes metas levels invariant run
        have grow : ∀ i, known i ∨ member nextSeen i → known i ∨ member seen i := by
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
        simp only [lift, bind_ok] at run
        obtain ⟨node, nodeCall, run⟩ := bind_eq_ok run
        have stored : (arenaData t.scope.nodes)[handle.val]? = some node := by
          simpa using Terms.node_index nodeCall nodes
        cases node <;> dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        all_goals simp only [Aeneas.Std.bind_assoc, bind_ok] at run
        case «Sort» level =>
          obtain ⟨allowed, allowedCall, run⟩ := bind_eq_ok run
          cases allowed with
          | false => simp at run
          | true =>
            simp only [↓reduceIte, bind_ok] at run
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
            try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
            apply finish rest nextSeen (fun _ member => member) (fun i member => (members.1 i).mp member) (.inl ?_) run
            intro expression reading left right agree
            obtain ⟨_, same, read⟩ := Terms.exprReads_node reading
            have eq := Option.some.inj (stored.symm.trans same)
            subst_vars
            cases read with
            | sort levelRead =>
              simp only [Terms.evalLevels]
              rw [Levels.allowed_eval_ext levels levelRead params allowedCall agree]
        case Const renderedName universes =>
          obtain ⟨slice, sliceCall, run⟩ := bind_eq_ok run
          simp only [core.slice.Slice.iter, bind_ok] at run
          obtain ⟨⟨bad, after⟩, testing, run⟩ := bind_eq_ok run
          cases bad with
          | true => simp at run
          | false =>
            try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
            try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
            apply finish rest nextSeen (fun _ member => member) (fun i member => (members.1 i).mp member) (.inl ?_) run
            have stable : ∀ state item verdict after,
                inductive.params_within.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut state item =
                  ok (verdict, after) → after = state := by
              intro state item verdict after call
              unfold inductive.params_within.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut at call
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              exact (congrArg Prod.snd (Result.ok_injective call)).symm
            have calls := slice_any_false_calls _ stable _ _ _ testing
            intro expression reading left right agree
            obtain ⟨_, same, read⟩ := Terms.exprReads_node reading
            have eq := Option.some.inj (stored.symm.trans same)
            cases eq
            cases read with
            | const nameRead universeRead =>
              simp only [Terms.evalLevels]
              congr 1
              apply List.map_congr_left
              intro levelValue included
              obtain ⟨index, member, levelRead⟩ := forall₂_mem_right universeRead included
              have call := calls index (by simpa only [Terms.universe_args_slice sliceCall, List.drop_zero] using member)
              unfold inductive.params_within.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut at call
              obtain ⟨allowed, allowedCall, call⟩ := bind_eq_ok call
              have positive : allowed = true := by
                cases allowed with
                | false => cases congrArg Prod.fst (Result.ok_injective call)
                | true => rfl
              subst allowed
              rw [Levels.allowed_eval_ext levels levelRead params allowedCall agree]
        case App first second | Lam first second | Pi first second =>
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
          try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
          obtain ⟨next, firstPush, run⟩ := bind_eq_ok run
          obtain ⟨last, secondPush, run⟩ := bind_eq_ok run
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
          try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
          have data : last.val = rest.val ++ [first, second] := by
            simp [push_data firstPush, push_data secondPush, List.append_assoc]
          apply finish last nextSeen (by intro i included; rw [data]; exact List.mem_append_left _ included) (fun i member => (members.1 i).mp member)
            (.inr ⟨_, stored, trivial, ?_⟩) run
          intro i member
          exact .inl (by simpa only [children, data, List.mem_append, List.mem_cons, List.mem_singleton] using Or.inr member)
        case Let first second third =>
          obtain ⟨next, firstPush, run⟩ := bind_eq_ok run
          obtain ⟨next', secondPush, run⟩ := bind_eq_ok run
          obtain ⟨last, thirdPush, run⟩ := bind_eq_ok run
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
          try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
          have data : last.val = rest.val ++ [first, second, third] := by
            simp [push_data firstPush, push_data secondPush, push_data thirdPush, List.append_assoc]
          apply finish last nextSeen (by intro i included; rw [data]; exact List.mem_append_left _ included) (fun i member => (members.1 i).mp member)
            (.inr ⟨_, stored, trivial, ?_⟩) run
          intro i member
          exact .inl (by simpa only [children, data, List.mem_append] using Or.inr member)
        case Proj renderedName index body =>
          obtain ⟨last, push, run⟩ := bind_eq_ok run
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
          try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
          have data := push_data push
          apply finish last nextSeen (by intro i included; rw [data]; exact List.mem_append_left _ included) (fun i member => (members.1 i).mp member)
            (.inr ⟨_, stored, trivial, ?_⟩) run
          intro i member
          exact .inl (by simpa only [children, data, List.mem_append] using Or.inr member)
        all_goals
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
          try simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
          exact finish rest nextSeen (fun _ member => member) (fun i member => (members.1 i).mp member)
            (.inr ⟨_, stored, trivial, by simp [children]⟩) run

/-- The executable parameter scan establishes support in exactly the supplied record's formal universe names. Memo entries retain syntax dependencies until all queued nodes have been processed. -/
theorem params_within_support {t environment assignment ps parameters handle expression}
    (invariant : Terms.TermsWF t environment assignment)
    (params : Levels.ParamsRead environment.name_keys ps.val parameters)
    (reading : ExprReads t environment noLocals handle expression)
    (run : inductive.params_within t handle ps = ok true) :
    Terms.UniverseSupported parameters expression := by
  unfold inductive.params_within at run
  simp only [lift, bind_ok] at run
  obtain ⟨seen, initial, run⟩ := bind_eq_ok run
  have empty : ∀ i, ¬ member seen i := by
    unfold std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default at initial
    obtain ⟨memo, creation, initial⟩ := bind_eq_ok initial
    cases Result.ok_injective initial
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at creation
    obtain ⟨builder, _, creation⟩ := bind_eq_ok creation
    cases Result.ok_injective creation
    simp [member, Model.FiniteMap.empty]
  have metadata : Terms.MetadataWF t environment noLocals := by
    intro i expression record reading found
    have ambient : ExprReads t environment assignment i expression := by
      clear found
      induction reading <;> simp_all [noLocals]
      all_goals constructor <;> assumption
    exact invariant.metadata i expression record ambient found
  obtain ⟨known, coverage, steps⟩ := params_within_loop_certificate params _ _ _ invariant.nodes invariant.metas invariant.levels.storage metadata run
  have included : known handle := (coverage handle (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice, Array.make])).resolve_right (empty handle)
  exact closed_steps (fun i included => (steps i included).mono (fun j included => included.resolve_right (empty j))) reading included

end Kernel.Proof.Inductive
