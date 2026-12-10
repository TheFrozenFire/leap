import Layered.Check.ModuleLevelWrites

/-! # Term keys and row selection in the section writer -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val)

namespace Layered.Check.ModuleCodec

abbrev Node := expr_ast.Node

noncomputable section

abbrev TermKeyMap :=
  std.collections.hash.map.HashMap Node U32 rustc_hash.FxBuildHasher alloc.alloc.Global

abbrev lookupTermId (encoder : Encoder) (source : U32) : Result U32 :=
  parse.artifact.arena.Encoder.term_key.closure.Insts.CoreOpsFunctionFnTupleU32U32.call
    encoder source

/-- A term key retains each node field except child handles, which become
section-local indices selected from the writer's term map. -/
def TermKeyFields (encoder : Encoder) (source key : Node) : Prop :=
  match source, key with
  | .App a b, .App x y | .Lam a b, .Lam x y | .Pi a b, .Pi x y =>
    lookupTermId encoder a = Result.ok x ∧ lookupTermId encoder b = Result.ok y
  | .Let a b c, .Let x y z =>
    lookupTermId encoder a = Result.ok x ∧ lookupTermId encoder b = Result.ok y ∧
      lookupTermId encoder c = Result.ok z
  | .Proj parent field child, .Proj parent' field' row =>
    parent = parent' ∧ field = field' ∧ lookupTermId encoder child = Result.ok row
  | .App .., _ | .Lam .., _ | .Pi .., _ | .Let .., _ | .Proj .., _ => False
  | _, _ => source = key

theorem term_key_fields {encoder : Encoder} {source key : Node}
    (call : encoder.term_key source = Result.ok key) : TermKeyFields encoder source key := by
  cases source with
  | App a b | Lam a b | Pi a b =>
    unfold parse.artifact.arena.Encoder.term_key at call
    obtain ⟨x, left, call⟩ := bind_eq_ok call
    obtain ⟨y, right, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨left, right⟩
  | Let a b c =>
    unfold parse.artifact.arena.Encoder.term_key at call
    obtain ⟨x, type, call⟩ := bind_eq_ok call
    obtain ⟨y, value, call⟩ := bind_eq_ok call
    obtain ⟨z, body, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨type, value, body⟩
  | Proj parent field child =>
    unfold parse.artifact.arena.Encoder.term_key at call
    obtain ⟨row, childAt, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, rfl, childAt⟩
  | Bound i | Free i | «Sort» i =>
    simpa [parse.artifact.arena.Encoder.term_key, expr_ast.Node.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU32.clone, lift, bind_ok, TermKeyFields] using call
  | Const parent args =>
    cases args <;>
      simpa [parse.artifact.arena.Encoder.term_key, expr_ast.Node.Insts.CoreCloneClone.clone,
        expr_ast.universe_args.UniverseArgs.Insts.CoreCloneClone.clone,
        core.clone.impls.CloneU32.clone, alloc.sync.Arc.clone, lift, bind_ok, TermKeyFields]
        using call
  | Nat value | Str value =>
    simpa [parse.artifact.arena.Encoder.term_key, expr_ast.Node.Insts.CoreCloneClone.clone,
      alloc.sync.Arc.clone, lift, bind_ok, TermKeyFields] using call

abbrev lookupTermKey (keys : TermKeyMap) (key : Node) : Result (Option U32) :=
  std.collections.hash.map.HashMap.get expr_ast.Node.Insts.CoreCmpEq
    expr_ast.Node.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket Node) expr_ast.Node.Insts.CoreHashHash
    expr_ast.Node.Insts.CoreCmpEq keys key

abbrev rememberTermKey (keys : TermKeyMap) (key : Node) (id : U32) :
    Result (Option U32 × TermKeyMap) :=
  std.collections.hash.map.HashMap.insert expr_ast.Node.Insts.CoreCmpEq
    expr_ast.Node.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    keys key id

/-- Recording a term either reuses a key without any mutation or writes its
key and appends its source handle at the next local index. -/
inductive TermRecording (before : Encoder) (source : U32) (key : Node) :
    U32 → Encoder → Prop
  | reused {id} (lookup : lookupTermKey before.term_keys key = Result.ok (some id)) :
      TermRecording before source key id before
  | added {id written handles previous keys}
      (lookup : lookupTermKey before.term_keys key = Result.ok none)
      (idAt : id.val = before.rows.terms.val.length)
      (write : before.write_term key = Result.ok (.Ok (), written))
      (handlesAt : handles.val = written.rows.terms.val ++ [source])
      (remember : rememberTermKey written.term_keys key id = Result.ok (previous, keys)) :
      TermRecording before source key id
        { written with rows := { written.rows with terms := handles }, term_keys := keys }

theorem record_term_fields {before after : Encoder} {source id : U32} {key : Node}
    (call : before.record_term source key = Result.ok (.Ok id, after)) :
    TermRecording before source key id after := by
  unfold parse.artifact.arena.Encoder.record_term at call
  obtain ⟨found, lookup, call⟩ := bind_eq_ok call
  simp only [core.option.OptionShared0T.copied, bind_ok] at call
  cases found with
  | some present =>
    cases Result.ok_injective call
    exact .reused lookup
  | none =>
    obtain ⟨index, foundIndex, call⟩ := bind_eq_ok call
    cases index with
    | Err error => cases congrArg Prod.fst (Result.ok_injective call)
    | Ok index =>
      obtain ⟨⟨status, written⟩, write, call⟩ := bind_eq_ok call
      cases status with
      | Err error => cases congrArg Prod.fst (Result.ok_injective call)
      | Ok accepted =>
        obtain ⟨handles, pushed, call⟩ := bind_eq_ok call
        obtain ⟨⟨previous, keys⟩, remember, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .added lookup (by simpa using index32_value foundIndex) write
          (vec_push_val pushed) remember

abbrev rememberTermId (encoder : Encoder) (source id : U32) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher encoder.term_ids source id

abbrev termNode (encoder : Encoder) (source : U32) : Result Node := do
  let storage ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref encoder.input.t
  let index ← lift (UScalar.cast .Usize source)
  verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record storage.nodes index

abbrev termIdPresent (encoder : Encoder) (source : U32) : Result Bool :=
  std.collections.hash.map.HashMap.contains_key core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
    U32.Insts.CoreHashHash core.cmp.EqU32 encoder.term_ids source

/-- The encoder's successful ready steps visit unmemoized source nodes, record
their canonical local keys and memoize the row selected for each source handle. -/
inductive TermKeySteps : Encoder → Encoder → Prop
  | nil {encoder} : TermKeySteps encoder encoder
  | cons {encoder written final source node key id previous memo}
      (fresh : termIdPresent encoder source = Result.ok false)
      (reads : termNode encoder source = Result.ok node)
      (fields : TermKeyFields encoder node key)
      (recorded : TermRecording encoder source key id written)
      (remember : rememberTermId written source id = Result.ok (previous, memo))
      (following : TermKeySteps { written with term_ids := memo } final) :
      TermKeySteps encoder final

private theorem term_loop_steps :
    ∀ pending encoder root row final,
      parse.artifact.arena.Encoder.term_loop pending encoder root =
        Result.ok (.Ok row, final) →
      TermKeySteps encoder final ∧
        row.slot = parse.artifact.wire.SELF_SLOT ∧ lookupTermId final root = Result.ok row.index := by
  partial_induct parse.artifact.arena.Encoder.term_loop
  intro rec ih pending encoder root row final call
  dsimp only at call
  obtain ⟨⟨head, suffix⟩, _, call⟩ := bind_eq_ok call
  cases head with
  | none =>
    obtain ⟨index, found, call⟩ := bind_eq_ok call
    simp only [parse.artifact.arena.local, bind_ok] at call
    cases Result.ok_injective call
    exact ⟨.nil, rfl, found⟩
  | some element =>
    rcases element with ⟨source, ready⟩
    obtain ⟨known, present, call⟩ := bind_eq_ok call
    cases known
    case true =>
      simp only [bind_ok, ↓reduceIte] at call
      exact ih _ _ _ _ _ call
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc] at call
      obtain ⟨storage, deref, call⟩ := bind_eq_ok call
      obtain ⟨index, cast, call⟩ := bind_eq_ok call
      obtain ⟨node, read, call⟩ := bind_eq_ok call
      cases ready
      case true =>
        simp only [↓reduceIte, Aeneas.Std.bind_assoc] at call
        obtain ⟨key, keyed, call⟩ := bind_eq_ok call
        obtain ⟨⟨status, written⟩, recorded, call⟩ := bind_eq_ok call
        cases status with
        | Err error =>
          try dsimp! only at call
          try simp only [bind_ok] at call
          cases congrArg Prod.fst (Result.ok_injective call)
        | Ok selected =>
          try dsimp! only at call
          simp only [Aeneas.Std.bind_assoc] at call
          obtain ⟨⟨previous, memo⟩, remember, call⟩ := bind_eq_ok call
          dsimp! only at call
          simp only [bind_ok] at call
          obtain ⟨following, slot, atRoot⟩ := ih _ _ _ _ _ call
          have reads : termNode encoder source = Result.ok node := by
            simp only [termNode, deref, cast, read, bind_ok]
          exact ⟨.cons present reads (term_key_fields keyed) (record_term_fields recorded)
            remember following, slot, atRoot⟩
      case false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_assoc] at call
        obtain ⟨rest, _, call⟩ := bind_eq_ok call
        cases node
        all_goals
          try dsimp! only at call
          try simp only [bind_ok, Aeneas.Std.bind_assoc] at call
        all_goals try exact ih _ _ _ _ _ call
        case Free =>
          obtain ⟨_, _, rejected⟩ := bind_eq_ok call
          cases congrArg Prod.fst (Result.ok_injective rejected)
        case Proj =>
          obtain ⟨_, _, following⟩ := bind_eq_ok call
          exact ih _ _ _ _ _ following
        case Let =>
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, following⟩ := bind_eq_ok call
          exact ih _ _ _ _ _ following
        all_goals
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          exact ih _ _ _ _ _ call

/-- A root returned by the term encoder is the local index in its final source
memo, reached by the ordered key-recording steps. -/
theorem term_write_steps {encoder final : Encoder} {root : U32} {row}
    (call : encoder.term root = Result.ok (.Ok row, final)) :
    TermKeySteps encoder final ∧
      row.slot = parse.artifact.wire.SELF_SLOT ∧ lookupTermId final root = Result.ok row.index := by
  unfold parse.artifact.arena.Encoder.term at call
  simp only [lift, bind_ok] at call
  exact term_loop_steps _ _ _ _ _ call

end

end Layered.Check.ModuleCodec
