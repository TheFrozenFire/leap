import Proof.Reader.DeclarationCapture
import Proof.Reader.NameRendering
import Proof.Reader.LiteralDependency

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Reader

open Spec

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The display-map lookup used by the generated literal support check. -/
def literalNameLookup (input : parse.Input) (text : Str) : Result (Option U32) :=
  storage.Map.get
    (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
    Str.Insts.CoreHashHash Str.Insts.CoreCmpEq Str.Insts.Leap_kernelStorageStableHash
    (core.borrow.BorrowArc Str) (alloc.sync.Arc.deref input.env.name_map) text

/-- A required literal-support display resolves to an actually installed declaration. -/
def LiteralDeclared (input : parse.Input) (text : Str) : Prop :=
  ∃ id declaration, literalNameLookup input text = ok (some id) ∧
    env.Environment.get input.env id = ok (.Ok declaration)

/-- Literal-support lookup uses the exact mathematical display-map binding. -/
theorem literalNameLookup_eq (input : parse.Input) (text : Str) :
    literalNameLookup input text = displayLookup input.env text := by
  have stable : alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash =
      Str.Insts.Leap_kernelStorageStableHash := by
    unfold alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash
      Str.Insts.Leap_kernelStorageStableHash
    congr 1
    funext key
    simp only [alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash.stable_hash,
      alloc.sync.Arc.deref, lift, bind_ok]
  unfold literalNameLookup displayLookup
  rw [stable]
  rfl

/-- Escape-free support displays identify their structural names, rather than only a rendered spelling. -/
theorem LiteralDeclared.structural {input : parse.Input} {text : Str} {display : String}
    {nm : Lean.Name} (coherent : NamesCoherent input.env) (rendered : NamesRendered input.env)
    (literal : StrReads text display) (equation : display.toList = renderName nm)
    (safe : '«' ∉ display.toList) (declared : LiteralDeclared input text) :
    ∃ id declaration, env.Environment.get input.env id = ok (.Ok declaration) ∧
      CNameReads input.env id (ConLeche.Name.ofLeanName nm) := by
  obtain ⟨id, declaration, lookup, checked⟩ := declared
  rw [literalNameLookup_eq] at lookup
  have binding := lookup
  obtain ⟨actual, shown, reading, shownReading, shownEquation⟩ :=
    rendered id text (coherent.displaySound text id binding)
  have same := StrReads.functional shownReading literal
  subst shown
  have namesEqual : nm = actual := renderName_injective_escapeFree
    (equation ▸ safe) (equation.symm.trans shownEquation)
  subst actual
  exact ⟨id, declaration, checked, nm, reading, rfl⟩

/-- Successful support traversal checks every remaining display against the declaration table. -/
theorem literal_dependencies_loop_declared (input : parse.Input) : ∀ iter,
    parse.Input.literal_dependencies_loop iter input = ok (.Ok ()) →
    ∀ text ∈ iter.slice.val.drop iter.i, LiteralDeclared input text := by
  partial_induct parse.Input.literal_dependencies_loop
  intro loop ih iter run
  dsimp only at run
  obtain ⟨⟨item, next⟩, stepped, run⟩ := bind_eq_ok run
  unfold core.slice.iter.IteratorSliceIter.next at stepped
  split at stepped
  · next bound =>
    cases Result.ok_injective stepped
    change iter.i < iter.slice.val.length at bound
    rw [List.drop_eq_getElem_cons bound]
    simp only [lift, bind_ok] at run
    obtain ⟨found, lookup, run⟩ := bind_eq_ok run
    cases found with
    | none =>
      repeat' dependency_step run
      all_goals cases Result.ok_injective run
    | some id =>
      simp only [core.option.Option.ok_or_else, bind_ok] at run
      obtain ⟨result, checked, run⟩ := bind_eq_ok run
      cases result with
      | Err error => cases Result.ok_injective run
      | Ok declaration =>
        have tail := ih _ run
        intro text member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨id, declaration, lookup, checked⟩
        · exact tail text member
  · next notBound =>
    cases Result.ok_injective stepped
    change ¬ iter.i < iter.slice.val.length at notBound
    have bound : iter.slice.val.length ≤ iter.i := by omega
    simp [List.drop_eq_nil_of_le bound]

/-- The generated support checker verifies every display in its complete argument slice. -/
theorem literal_dependencies_declared {input names}
    (run : parse.Input.literal_dependencies input names = ok (.Ok ())) :
    ∀ text ∈ names.val, LiteralDeclared input text := by
  simp only [parse.Input.literal_dependencies,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  exact literal_dependencies_loop_declared _ _ run

/-- Successful string support checking retains every wrapper and every character-code support declaration. -/
theorem string_literal_declared {input}
    (run : parse.Input.literal_dependencies input stringDependencyNames = ok (.Ok ())) :
    ∀ text ∈ stringDependencyNames.val, LiteralDeclared input text :=
  literal_dependencies_declared run

/-- String-node support checking includes all three declarations required by its natural character codes. -/
theorem string_literal_nat_support {input}
    (run : parse.Input.literal_dependencies input stringDependencyNames = ok (.Ok ())) :
    ∀ text ∈ [toStr "Nat", toStr "Nat.zero", toStr "Nat.succ"], LiteralDeclared input text := by
  intro text member
  apply string_literal_declared run text
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> simp [stringDependencyNames]

/-- Every name used by an expanded string literal has an installed declaration under its exact structural name. -/
theorem string_literal_structural {input text nm}
    (coherent : NamesCoherent input.env) (rendered : NamesRendered input.env)
    (run : parse.Input.literal_dependencies input stringDependencyNames = ok (.Ok ()))
    (used : ExprUses (.lit (.strVal text)) nm) :
    ∃ id declaration, env.Environment.get input.env id = ok (.Ok declaration) ∧
      CNameReads input.env id nm := by
  have support := string_literal_declared run
  have member := string_literal_dependency used
  simp only [stringLiteralSupport, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
  | exact LiteralDeclared.structural coherent rendered (nm := ``String.ofList)
      (text := toStr "String.ofList") (display := "String.ofList")
      (str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))) (by decide) (by decide)
      (support _ (by simp [stringDependencyNames]))
  | exact LiteralDeclared.structural coherent rendered (nm := ``List.nil)
      (text := toStr "List.nil") (display := "List.nil")
      (str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))) (by decide) (by decide)
      (support _ (by simp [stringDependencyNames]))
  | exact LiteralDeclared.structural coherent rendered (nm := ``List.cons)
      (text := toStr "List.cons") (display := "List.cons")
      (str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))) (by decide) (by decide)
      (support _ (by simp [stringDependencyNames]))
  | exact LiteralDeclared.structural coherent rendered (nm := ``Char)
      (text := toStr "Char") (display := "Char")
      (str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))) (by decide) (by decide)
      (support _ (by simp [stringDependencyNames]))
  | exact LiteralDeclared.structural coherent rendered (nm := ``Char.ofNat)
      (text := toStr "Char.ofNat") (display := "Char.ofNat")
      (str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))) (by decide) (by decide)
      (support _ (by simp [stringDependencyNames]))
  | exact LiteralDeclared.structural coherent rendered (nm := ``Nat.zero)
      (text := toStr "Nat.zero") (display := "Nat.zero")
      (str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))) (by decide) (by decide)
      (support _ (by simp [stringDependencyNames]))
  | exact LiteralDeclared.structural coherent rendered (nm := ``Nat.succ)
      (text := toStr "Nat.succ") (display := "Nat.succ")
      (str_of_string_reads (Native.FixedEval.runtime_string_eq _ (by rw [U32.max_eq]; decide))) (by decide) (by decide)
      (support _ (by simp [stringDependencyNames]))

/-- A successful generated string-node visit establishes structural support for its complete constructor expansion. -/
theorem string_node_dependencies {before after : parse.Input} {todo rest handle bytes text nm}
    (coherent : NamesCoherent before.env) (rendered : NamesRendered before.env)
    (storage : ArenaWF before.t.scope.nodes)
    (popped : alloc.vec.Vec.pop alloc.alloc.Global todo = ok (some handle, rest))
    (stored : (arenaData before.t.scope.nodes)[handle.val]? = some (.Str bytes))
    (called : parse.Input.check_dependencies_loop todo before = ok (.inl after))
    (used : ExprUses (.lit (.strVal text)) nm) :
    ∃ id declaration, env.Environment.get before.env id = ok (.Ok declaration) ∧
      CNameReads before.env id nm :=
  string_literal_structural coherent rendered (string_literal_dependency_check storage popped stored called) used

end

end Kernel.Proof.Reader
