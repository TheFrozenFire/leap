module

public import Proof.Spec.History
import all Kernel.Funs
import all Aeneas.Std.Scalar.EqOrd

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Kernel.Proof.Reader

noncomputable section

/-- The generated export-index equality dictionary is total and agrees with structural equality. -/
theorem index_eq_spec : Model.EqSpec ingest.Index.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [ingest.Index.Insts.CoreCmpPartialEqIndex.eq, ingest.Index.read_discriminant, lift,
      core.cmp.impls.PartialEqU64.eq]
  rename_i a b
  cases a
  cases b
  simp

/-- The mathematical lookup of the generated export map: dense entries take precedence over sparse bindings. -/
def indexLookup (m : parse.IndexMap) (ix : ingest.Index) : Option U32 :=
  match ix with
  | .Small n => (m.dense.val[n.val]?).or (m.sparse.contents.lookup ix)
  | .Big _ => m.sparse.contents.lookup ix

private theorem sparse_get (m : parse.IndexMap) (ix : ingest.Index) :
    std.collections.hash.map.HashMap.get ingest.Index.Insts.CoreCmpEq
      ingest.Index.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket ingest.Index) ingest.Index.Insts.CoreHashHash
      ingest.Index.Insts.CoreCmpEq m.sparse ix = ok (m.sparse.contents.lookup ix) := by
  have hb : Model.BorrowSpec (core.borrow.Borrow.Blanket ingest.Index)
      ingest.Index.Insts.CoreCmpEq id := ⟨fun _ => rfl, index_eq_spec⟩
  have hs := Model.search_spec _ _ id hb ix m.sparse.contents.entries
  unfold std.collections.hash.map.HashMap.get
  erw [hs]
  simp only [bind_ok, Model.FiniteMap.lookup, id_eq]

/-- Generated export lookup reads the dense prefix or the precise sparse binding. -/
theorem index_get_eq (m : parse.IndexMap) (ix : ingest.Index) :
    parse.IndexMap.get m ix = ok (indexLookup m ix) := by
  cases ix with
  | Big b => simp [parse.IndexMap.get, indexLookup, sparse_get]
  | Small n =>
    unfold parse.IndexMap.get
    simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      core.num.tryFromUScalar]
    split
    · rename_i hb
      have hc := UScalar.cast_inBounds_spec .Usize n hb
      simp only [lift, spec_ok] at hc
      simp only [bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, hc]
      cases hn : m.dense.val[n.val]? <;> simp [hn, sparse_get, indexLookup]
    · rename_i hb
      have hn : m.dense.val[n.val]? = none := by
        apply List.getElem?_eq_none_iff.mpr
        have hl := m.dense.property
        scalar_tac
      simp [bind_ok, sparse_get, indexLookup, hn]

/-- Export lookup exposes its mathematical value to generated-code proof steps. -/
@[step] theorem index_get_spec (m : parse.IndexMap) (ix : ingest.Index) :
    parse.IndexMap.get m ix ⦃ result => result = indexLookup m ix ⦄ := by
  simp [index_get_eq]

/-- Membership testing agrees exactly with export-map lookup. -/
@[step] theorem index_contains_spec (m : parse.IndexMap) (ix : ingest.Index) :
    parse.IndexMap.contains_key m ix ⦃ result => result = (indexLookup m ix).isSome ⦄ := by
  simp [parse.IndexMap.contains_key, index_get_eq, core.option.Option.is_some]

private theorem ok_or_else_ok_iff {T E C : Type} (f : core.ops.function.FnOnce C Unit E)
    (c : C) (o : Option T) (value : T) :
    core.option.Option.ok_or_else f o c = ok (.Ok value) ↔ o = some value := by
  cases o with
  | some x => simp [core.option.Option.ok_or_else]
  | none =>
    constructor
    · intro h
      simp only [core.option.Option.ok_or_else] at h
      obtain ⟨_, _, h⟩ := Shell.bind_eq_ok h
      simp at h
    · simp

/-- Successful generated name-index access returns precisely its export-map binding. -/
theorem name_index_ok_iff (input : parse.Input) (ix : ingest.Index) (id : U32) :
    parse.Input.name_index input ix = ok (.Ok id) ↔ indexLookup input.names ix = some id := by
  simp only [parse.Input.name_index, index_get_eq, bind_ok, core.option.OptionShared0T.copied]
  exact ok_or_else_ok_iff _ _ _ _

/-- Successful generated universe-index access returns precisely its export-map binding. -/
theorem level_index_ok_iff (input : parse.Input) (ix : ingest.Index) (id : U32) :
    parse.Input.level_index input ix = ok (.Ok id) ↔ indexLookup input.levels ix = some id := by
  simp only [parse.Input.level_index, index_get_eq, bind_ok, core.option.OptionShared0T.copied]
  exact ok_or_else_ok_iff _ _ _ _

/-- Successful generated expression-index access returns precisely its export-map binding. -/
theorem expr_index_ok_iff (input : parse.Input) (ix : ingest.Index) (id : U32) :
    parse.Input.expr_index input ix = ok (.Ok id) ↔ indexLookup input.exprs ix = some id := by
  simp only [parse.Input.expr_index, index_get_eq, bind_ok, core.option.OptionShared0T.copied]
  exact ok_or_else_ok_iff _ _ _ _

end

end Kernel.Proof.Reader
