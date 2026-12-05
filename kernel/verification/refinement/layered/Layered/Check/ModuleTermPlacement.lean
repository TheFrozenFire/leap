import Layered.Check.ModulePayloadReads
import Layered.Check.ModuleRuleFuel
import Layered.Session.Spelling

/-! # Relocation of the inspected operands of a term record -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement ModuleWire
open Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)

namespace Layered.Check.ModuleCodec

private theorem universe_copy {values : Slice U32} :
    ∀ copied (index : Usize) output,
      expr_ast.universe_args.UniverseArgs.from_slice_loop values copied index = Result.ok output →
      output.val = copied.val ++ values.val.drop index.val := by
  partial_induct expr_ast.universe_args.UniverseArgs.from_slice_loop
  intro loop ih copied index output call
  dsimp only at call
  split at call
  · rename_i within
    have bound : index.val < values.val.length := by simpa using within
    obtain ⟨entry, selected, call⟩ := bind_eq_ok call
    obtain ⟨next, pushed, call⟩ := bind_eq_ok call
    simp only [lift, bind_ok] at call
    have entryAt : values.val[index.val] = entry := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem bound] at selected
      exact Result.ok_injective selected
    have advance := usize_wrapping_succ_val index bound values.property
    rw [ih _ _ _ call, vec_push_val pushed, advance, List.drop_eq_getElem_cons bound,
      entryAt, List.append_assoc, List.singleton_append]
  · rename_i past
    cases Result.ok_injective call
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt past), List.append_nil]

private theorem universe_args_handles {values : Slice U32} {args : expr_ast.universe_args.UniverseArgs}
    (call : term.universe_args values = Result.ok args) : UniverseArgs.toList args = values.val := by
  unfold term.universe_args expr_ast.universe_args.UniverseArgs.from_slice at call
  obtain ⟨copied, copiedAt, call⟩ := bind_eq_ok call
  have contents : copied.val = values.val := by
    simpa only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, show (0#usize).val = 0 by rfl, List.drop_zero,
      List.nil_append] using universe_copy _ _ _ copiedAt
  unfold expr_ast.universe_args.UniverseArgs.new at call
  simp only [alloc.vec.Vec.is_empty, bind_ok] at call
  split at call
  · rename_i empty
    cases Result.ok_injective call
    simpa [UniverseArgs.toList, contents] using ((List.isEmpty_iff.mp empty).symm)
  · simp only [lift, bind_ok] at call
    cases Result.ok_injective call
    exact contents

private theorem mapped_level_args {level : Nat → Nat}
    {source target : parse.artifact.arena.Rows}
    {sourceImports targetImports : Slice parse.artifact.InstalledRows}
    (placed : ∀ l r u v a b, wireRow l = wireRow r →
      LevelRowAt source sourceImports l u a → LevelRowAt target targetImports r v b →
      v.val = level u.val ∧ a = b) :
    ∀ (left right : List LevelOperand),
      left.map (wireRow ∘ Prod.fst) = right.map (wireRow ∘ Prod.fst) →
      (∀ op ∈ left, LevelRowAt source sourceImports op.1 op.2.1 op.2.2) →
      (∀ op ∈ right, LevelRowAt target targetImports op.1 op.2.1 op.2.2) →
      right.map (fun op => op.2.1.val) = left.map (fun op => level op.2.1.val) := by
  intro left
  induction left with
  | nil =>
    intro right aligned _ _
    cases right <;> simp_all
  | cons l rest ih =>
    intro right aligned old new
    cases right with
    | nil => simp at aligned
    | cons r later =>
      obtain ⟨head, tail⟩ := List.cons.inj (by simpa only [List.map_cons] using aligned)
      have headAt := (placed _ _ _ _ _ _ head (old l (by simp)) (new r (by simp))).1
      simp only [List.map_cons, headAt]
      exact congrArg (List.cons (level l.2.1.val))
        (ih later tail (fun _ found => old _ (List.mem_cons_of_mem _ found))
          (fun _ found => new _ (List.mem_cons_of_mem _ found)))

/-- The two readings of one term record have relocated node fields when their
qualified operands resolve to the corresponding handles at the reading sites. -/
theorem term_node_placed {ρ : Leap.ModuleTheory.Reloc}
    {source target : parse.artifact.arena.Rows} {sourceImports targetImports : Slice parse.artifact.InstalledRows}
    (terms : ∀ ref s t, TermRowOperand source sourceImports .Terms ref s →
      TermRowOperand target targetImports .Terms ref t → t.val = ρ.node s.val)
    (decls : ∀ ref s t, TermRowOperand source sourceImports .Declarations ref s →
      TermRowOperand target targetImports .Declarations ref t → t.val = ρ.decl s.val)
    (levels : ∀ l r u v a b, wireRow l = wireRow r →
      LevelRowAt source sourceImports l u a → LevelRowAt target targetImports r v b →
      v.val = ρ.level u.val ∧ a = b)
    {record : TermRec} {s t : expr_ast.Node}
    (sAt : TermNodeAt source sourceImports record s) (tAt : TermNodeAt target targetImports record t) :
    Layered.Terms.physicalNodeV t = Leap.ModuleTheory.NodeView.reloc ρ (Layered.Terms.physicalNodeV s) := by
  cases record <;> cases s
  all_goals first
    | exact sAt.elim
    | simp only [TermNodeAt] at sAt
  all_goals cases t
  all_goals first
    | exact tAt.elim
    | simp only [TermNodeAt] at tAt
  all_goals simp only [Layered.Terms.physicalNodeV, Layered.Session.nodeV, Leap.ModuleTheory.NodeView.reloc]
  case bound.Bound.Bound =>
    rw [← sAt, ← tAt]
  case sort.Sort.Sort =>
    obtain ⟨l, a, lr, atLeft⟩ := sAt
    obtain ⟨r, b, rr, atRight⟩ := tAt
    rw [(levels _ _ _ _ _ _ (lr.trans rr.symm) atLeft atRight).1]
  case const.Const.Const =>
    obtain ⟨fromDecl, fromValues, left, refsFrom, leftAt, prefixLeft, copiedLeft⟩ := sAt
    obtain ⟨toDecl, toValues, right, refsTo, rightAt, prefixRight, copiedRight⟩ := tAt
    rw [decls _ _ _ fromDecl toDecl, universe_args_handles copiedLeft, universe_args_handles copiedRight]
    simp only [alloc.vec.Vec.deref, Slice.from_val, leftAt, rightAt, List.map_map, Function.comp_def]
    rw [mapped_level_args levels left right (refsFrom.symm.trans refsTo) prefixLeft prefixRight]
  case app.App.App | lam.Lam.Lam | pi.Pi.Pi =>
    rw [terms _ _ _ sAt.1 tAt.1, terms _ _ _ sAt.2 tAt.2]
  case letE.Let.Let =>
    rw [terms _ _ _ sAt.1 tAt.1, terms _ _ _ sAt.2.1 tAt.2.1, terms _ _ _ sAt.2.2 tAt.2.2]
  case proj.Proj.Proj =>
    rw [decls _ _ _ sAt.1 tAt.1, ← tAt.2.1, sAt.2.1, terms _ _ _ sAt.2.2 tAt.2.2]
  case natLit.Nat.Nat =>
    obtain ⟨left, words, leftAt⟩ := sAt
    obtain ⟨right, words', rightAt⟩ := tAt
    have same : left.val = right.val := by
      have alike := words.symm.trans words'
      generalize left.val = xs, right.val = ys at alike ⊢
      induction xs generalizing ys with
      | nil => cases ys <;> simp_all
      | cons x xs ih =>
        cases ys with
        | nil => simp at alike
        | cons y ys =>
          obtain ⟨head, tail⟩ := List.cons.inj (by simpa only [List.map_cons] using alike)
          rw [UScalar.eq_of_val_eq head, ih ys tail]
    have vec : left = right := by
      apply alloc.vec.Vec.ext
      exact same
    have value := Result.ok_injective (leftAt.symm.trans (vec.symm ▸ rightAt))
    exact congrArg (fun raw : num_bigint.biguint.BigUint => Leap.SessionTheory.NodeView.natLit raw.val) value.symm
  case strLit.Str.Str =>
    obtain ⟨left, fromText, leftAt⟩ := sAt
    obtain ⟨right, toText, rightAt⟩ := tAt
    have same := Layered.Session.strToUTF8_inj fromText toText
    have value := Result.ok_injective (leftAt.symm.trans (same.symm ▸ rightAt))
    exact congrArg Leap.SessionTheory.NodeView.strLit value.symm

/-- The selected term uses the exact prefix of previously read term indices.
The name, universe and declaration tables are already fixed at that bind. -/
theorem TermRowsRead.member_at {imports input reader rows needs literals records
    output tail outRows outNeeds outLiterals}
    (read : TermRowsRead imports input reader rows needs literals records output tail outRows outNeeds outLiterals)
    {i : Nat} {record : TermRec} {key : U32} (selected : records[i]? = some (record, key)) :
    ∃ (before : parse.Input) (start finish : parse.artifact.wire.Reader)
        (atRows : parse.artifact.arena.Rows) (fields : expr_ast.Node) (poly : Bool) (scope : scope_backend.Storage),
      atRows = { rows with terms := atRows.terms } ∧
      atRows.terms.val = rows.terms.val ++ (records.take i).map Prod.snd ∧
      reads readTerm (remainingBytes start) record (remainingBytes finish) ∧
      TermNodeAt atRows imports record fields ∧
      scope_backend.Storage.construct_artifact before.t.scope fields poly = Result.ok (some key, scope) := by
  induction read generalizing i with
  | nil => simp at selected
  | @cons input reader rows needs literals literals' after need poly node head scope id termRows nextNeeds
      rest out endReader outRows outNeeds outLiterals wire operands intern assign needAt restRead ih =>
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
      exact ⟨input, reader, after, rows, node, poly, scope, rfl, by simp, wire, operands, intern⟩
    | succ i =>
      obtain ⟨before, start, finish, atRows, fields, generic, arena, frame, termsAt, readAt, fieldAt, made⟩ :=
        ih (i := i) (by simpa using selected)
      refine ⟨before, start, finish, atRows, fields, generic, arena, ?_, ?_, readAt, fieldAt, made⟩
      · rw [frame]
      · simpa only [vec_push_val assign, List.take_succ_cons, List.map_cons, List.append_assoc,
          List.singleton_append] using termsAt

/-- A term in the independent section decoder is read at the corresponding
interner bind, with the actual term-prefix table for its local operands. -/
theorem ReaderBinds.term_at {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    {records : SectionRecords} (decoded : decodeSection (bytes.val.map (fun b => UInt8.ofNat b.val)) = some records)
    {i : Nat} {record : TermRec} (selected : records.terms[i]? = some record) :
    ∃ (key : U32) (receiver : parse.Input) (start finish : parse.artifact.wire.Reader)
        (atRows : parse.artifact.arena.Rows) (fields : expr_ast.Node) (poly : Bool) (scope : scope_backend.Storage),
      call.rows.terms.val[call.replay.dirRows.terms.val.length + i]? = some key ∧
      atRows = { call.replay.dirRows with terms := atRows.terms } ∧
      atRows.terms.val = call.rows.terms.val.take (call.replay.dirRows.terms.val.length + i) ∧
      reads readTerm (remainingBytes start) record (remainingBytes finish) ∧
      TermNodeAt atRows call.replay.imported.deref record fields ∧
      scope_backend.Storage.construct_artifact receiver.t.scope fields poly = Result.ok (some key, scope) := by
  obtain ⟨observed, read, _, terms, _, _, termsEq, handles, trace⟩ := call.decoded_section
  have same := Option.some.inj (decoded.symm.trans read)
  rw [same, termsEq, List.getElem?_map] at selected
  obtain ⟨⟨field, key⟩, indexed, fieldEq⟩ := Option.map_eq_some_iff.mp selected
  change field = record at fieldEq
  subst field
  obtain ⟨receiver, start, finish, atRows, fields, poly, scope, frame, prefixAt, wire, operands, interned⟩ :=
    trace.member_at indexed
  refine ⟨key, receiver, start, finish, atRows, fields, poly, scope, ?_, frame, ?_, wire, operands, interned⟩
  · rw [handles, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, indexed]
    rfl
  · rw [prefixAt, handles, List.take_length_add_append, List.map_take]

end Layered.Check.ModuleCodec
