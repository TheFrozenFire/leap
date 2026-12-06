import Layered.Check.ModuleRegistryPlacement
import Layered.Check.QuotientReplayFrame
import Layered.Session.Import

/-! # Physical stores through an artifact payload -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session

namespace Layered.Check.ModuleCodec

/-- An accepted row's type is read through the generated metadata index at
the payload's actual predecessor. -/
theorem declaration_type_closed {block : parse.artifact.decls.BlockReader} {input : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {index : Usize} {row : env.Decl} (store : StoreOK input.t.u.levels input.t.scope)
    (call : block.declaration input reader group index = Result.ok (.Ok row, tail)) : TermClosed input.t row.ty := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ty, _, _, _, _, termAt, _, _, typeAt, _⟩ :=
    declaration_payload_header call
  obtain ⟨_, _, metadata, derefAt, indexed, noFree, _⟩ := block_term_fields termAt
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at derefAt
  cases Result.ok_injective derefAt
  have cell := arena_index_cell store.terms.metasWF indexed
  rw [cast_usize_val] at cell
  have inBounds : ty.val < arenaLen input.t.scope.nodes := by
    rw [← store.terms.len]
    exact arenaCell_some_lt store.terms.metasWF cell
  obtain ⟨raw, decoded⟩ := store.terms.decodes ty inBounds
  rw [typeAt]
  have free := store.terms.free ty metadata raw cell decoded
  rw [noFree] at free
  exact ⟨raw, decoded, by simpa using free.symm⟩

private theorem DeclarationReads.types_closed {block input group start index reader declarations tail}
    (read : DeclarationReads block input group start index reader declarations tail)
    (store : StoreOK input.t.u.levels input.t.scope) :
    ∀ row ∈ declarations, TermClosed input.t row.ty := by
  induction read with
  | nil => simp
  | cons call _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact declaration_type_closed store call
    · exact ih row earlier

private theorem closed_at_growing_nodes {entry exit : term.Terms} {ty : U32}
    (closed : TermClosed entry ty) (grows : ArenaExtends entry.scope.nodes exit.scope.nodes) :
    TermClosed exit ty := by
  obtain ⟨T, read, bound⟩ := closed
  exact ⟨T, read.mono grows, bound⟩

/-- Physical preservation at the checker call reached by a successful
quotient replay. -/
def QuotientSortPreservesStore : Prop :=
  ∀ (input : parse.Input) (d : env.Decl) (display : U32) (out : parse.Input)
      (e : env.Environment) (start : term.Terms) (s : nbe.Store) (ps : alloc.vec.Vec U32)
      (base stage checked : check.Checker) (l : U32) (T : RawTerm),
      quotient.check_replayed input d display = Result.ok (.Ok (), out) →
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s →
      check.Checker.new start e synthetic.Context.LIVE s ps = Result.ok base →
      Grown base stage → ScopeOnly base.en.t stage.en.t → stage.en.locals.val ≠ [] →
      ImportTermsOK stage.en.t → RawTermDenotes (arenaCell stage.en.t.scope.nodes) d.ty T →
      check.Checker.infer_sort stage d.ty true = Result.ok (.Ok l, checked) →
      ImportTermsOK checked.en.t ∧ ArenaExtends stage.en.t.scope.nodes checked.en.t.scope.nodes ∧
        ArenaExtends stage.en.t.u.levels checked.en.t.u.levels

/-- Each publication reads its types in the predecessor's store. A quotient
uses the actual checker and sort call before its declaration is installed. -/
theorem PayloadBlocksRead.preserves_store {imports needs rows directory index block input reader
    declarations output tail} (trace : PayloadBlocksRead imports needs rows directory index block
      input reader declarations output tail) {prior : U32 → Option env.Decl}
    (table : EnvRows input.env prior) (entry : ImportTermsOK input.t)
    (types : ∀ key row, prior key = some row → TermClosed input.t row.ty)
    (distinct : (declarations.flatten.map env.Decl.name).Nodup)
    (inferSort : QuotientSortPreservesStore) :
    ImportTermsOK output.t ∧ ArenaExtends input.t.scope.nodes output.t.scope.nodes ∧
      ArenaExtends input.t.u.levels output.t.u.levels ∧
      ∀ key row, installedByKey declarations.flatten prior key = some row → TermClosed output.t row.ty := by
  induction trace generalizing prior with
  | nil => exact ⟨entry, .refl _, .refl _, types⟩
  | @cons _ _ input _ _ _ _ decoded _ complete next _ rest _ _ _ _ _ _ read decodedAt publication _ _ ih =>
    have parts : (decoded.map env.Decl.name ++ rest.flatten.map env.Decl.name).Nodup := by
      simpa only [List.flatten_cons, List.map_append] using distinct
    obtain ⟨headKeys, restKeys, _⟩ := List.nodup_append.mp parts
    have published := (block_publication_calls publication).2
    have rowTypes := read.types_closed entry.store
    obtain ⟨nextRows, _, _⟩ := published.rows_frame table (by simpa only [decodedAt] using headKeys)
    rw [decodedAt] at nextRows
    obtain ⟨nextStore, nextNodes, nextLevels⟩ := published.preserves_terms table
      (P := fun t => ImportTermsOK t ∧ ArenaExtends input.t.scope.nodes t.scope.nodes ∧
        ArenaExtends input.t.u.levels t.u.levels) ⟨entry, .refl _, .refl _⟩ (by
        intro row display checked selected replayed
        rw [decodedAt] at selected
        obtain ⟨T, decoded, _⟩ := rowTypes row (List.mem_of_getElem? selected)
        obtain ⟨e, start, s, ps, base, stage, final, l, defaultAt, newAt, grown, scope, locals, store, levels,
          inst, nodes, univs, readType, sorted, outputAt⟩ :=
          replayed_quotient_sort_entry replayed table entry.store entry.levels entry.inst
            (fun key row found => by
              obtain ⟨raw, typed, _⟩ := types key row found
              exact ⟨raw, typed⟩) decoded
        obtain ⟨finished, finalNodes, finalLevels⟩ :=
          inferSort input row display checked e start s ps base stage final l T replayed defaultAt newAt
            grown scope locals ⟨store, levels, inst⟩ readType sorted
        rw [outputAt]
        exact ⟨finished, nodes.trans finalNodes, univs.trans finalLevels⟩)
    have nextTypes key row (found : installedByKey decoded prior key = some row) : TermClosed next.t row.ty := by
      apply closed_at_growing_nodes _ nextNodes
      unfold installedByKey at found
      cases selected : decoded.find? (fun d => d.name == key) with
      | none => exact types key row (by simpa only [selected, Option.orElse_none] using found)
      | some foundRow =>
        have same : foundRow = row := Option.some.inj (by simpa only [selected, Option.orElse_some] using found)
        subst foundRow
        exact rowTypes row (List.mem_of_find?_eq_some selected)
    obtain ⟨final, finalNodes, finalLevels, finalTypes⟩ := ih nextRows nextStore nextTypes restKeys
    refine ⟨final, nextNodes.trans finalNodes, nextLevels.trans finalLevels, ?_⟩
    rw [← installedByKey_reverse prior distinct, List.flatten_cons, List.reverse_append,
      installedByKey_append, installedByKey_reverse prior headKeys, installedByKey_reverse _ restKeys]
    exact finalTypes

/-- The stores at the end of replay extend the predecessor cells through both
opening checkpoints, table decoding and all payload publications. -/
theorem ReaderBinds.replayed_store {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK before) {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (types : ∀ key row, prior key = some row → TermClosed before.t row.ty)
    (inferSort : QuotientSortPreservesStore) :
    ImportTermsOK call.replayed.t ∧ ArenaExtends before.t.scope.nodes call.replayed.t.scope.nodes ∧
      ArenaExtends before.t.u.levels call.replayed.t.u.levels := by
  obtain ⟨store, levels, memo, levelGrow, nodeGrow, _⟩ :=
    call.syntax_store_of_ready arc mapErr mapErrOk ready unmasked registry
  obtain ⟨_, _, effective, opened, mask, _⟩ := call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨declarations, trace, names, _, _⟩ := call.replayed_rows opened
  have effectiveTypes key row (found : effective key = some row) :
      TermClosed call.replay.afterTerms.t row.ty := by
    apply closed_at_growing_nodes _ nodeGrow
    by_cases outside : ∀ saved ∈ call.opened.views.partial_definitions.val, saved.name ≠ key
    · exact types key row ((mask.2 key outside).symm.trans found)
    · push_neg at outside
      obtain ⟨saved, member, same⟩ := outside
      obtain ⟨original, _, masked, read, _, _, typeAt⟩ := mask.1 saved member
      rw [same, found] at read
      rw [Option.some.inj read, typeAt]
      exact types saved.name saved original
  obtain ⟨final, nodes, univs, _⟩ := trace.preserves_store (opened.kept prepared.1.1)
    ⟨store, levels, memo⟩ effectiveTypes (names.symm ▸ distinct) inferSort
  exact ⟨final, nodeGrow.trans nodes, levelGrow.trans univs⟩

end Layered.Check.ModuleCodec
