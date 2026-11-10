import Proof.Native.ExprTraceGraph
import Proof.Native.Names

open Aeneas Aeneas.Std Result Proof.Fixpoint

namespace Kernel.Proof.Native

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 16777216
set_option backward.isDefEq.respectTransparency false

/-- The remaining paired recursor rules of the generated slice zip. -/
def rulePairs (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter env.Rule)
    (core.slice.iter.Iter env.Rule)) : List (env.Rule × env.Rule) :=
  (iter.fst.slice.val.drop iter.fst.i).zip (iter.snd.slice.val.drop iter.snd.i)

/-- The zip iterator consumes precisely the head of the remaining rule
pairs, or returns none exactly when that list is empty. -/
theorem rulePairs_next {iter next : core.iter.adapters.zip.Zip (core.slice.iter.Iter env.Rule)
    (core.slice.iter.Iter env.Rule)} {item}
    (h : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter env.Rule)
      (core.iter.traits.iterator.IteratorSliceIter env.Rule) iter = ok (item, next)) :
    match item with
    | none => rulePairs iter = []
    | some pair => rulePairs iter = pair :: rulePairs next := by
  by_cases hleft : iter.fst.i < iter.fst.slice.len
  · by_cases hright : iter.snd.i < iter.snd.slice.len
    · simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
        hleft, hright, ↓reduceDIte, bind_ok] at h
      cases Result.ok_injective h
      unfold rulePairs
      rw [List.drop_eq_getElem_cons hleft, List.drop_eq_getElem_cons hright]
      rfl
    · simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
        hleft, hright, ↓reduceDIte, bind_ok] at h
      cases Result.ok_injective h
      unfold rulePairs
      have hd : iter.snd.slice.val.drop iter.snd.i = [] :=
        List.drop_eq_nil_iff.mpr (by simpa using hright)
      rw [hd]
      simp
  · simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
      hleft, ↓reduceDIte, bind_ok] at h
    cases Result.ok_injective h
    unfold rulePairs
    have hd : iter.fst.slice.val.drop iter.fst.i = [] :=
      List.drop_eq_nil_iff.mpr (by simpa using hleft)
    rw [hd]
    rfl

/-- Successful recursor-rule comparisons in their stored order. -/
inductive RuleSequence : native.Match → List (env.Rule × env.Rule) → native.Match → Prop
  | nil (m) : RuleSequence m [] m
  | cons {m mid out a b rest} : native.Match.name m a.ctor b.ctor = ok true →
      a.nfields = b.nfields → ExprTrace m a.rhs b.rhs mid →
      RuleSequence mid rest out → RuleSequence m ((a, b) :: rest) out

/-- The generated rule loop checks every zipped pair, including constructor
names, field counts, and complete rule bodies. -/
theorem match_kind_loop_sequence :
    ∀ iter m a b ap ai am an ar ak i bp bi bm bn br bk j s t e r out,
      native.Match.kind_loop iter m a b ap ai am an ar ak i bp bi bm bn br bk j s t e r =
        ok (Sum.inl out) → RuleSequence m (rulePairs iter) out := by
  refine native.Match.kind_loop.fixpoint_induct
    (motive := fun rec => ∀ iter m a b ap ai am an ar ak i bp bi bm bn br bk j s t e r out,
      rec iter m a b ap ai am an ar ak i bp bi bm bn br bk j s t e r = ok (Sum.inl out) →
        RuleSequence m (rulePairs iter) out) ?_ ?_
  · admissible_ok_imp
  intro rec ih iter m a b ap ai am an ar ak i bp bi bm bn br bk j s t e r out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have hnext := rulePairs_next hn
  cases item with
  | none =>
    cases Result.ok_injective h
    rw [hnext]
    exact .nil _
  | some pair =>
    try dsimp only at h
    obtain ⟨yes, hname, h⟩ := bind_eq_ok h
    cases yes with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      split at h
      · simp at h
      · rename_i hfields
        simp only [Aeneas.Std.bind_assoc] at h
        obtain ⟨⟨yes, mid⟩, hc, h⟩ := bind_eq_ok h
        cases yes with
        | false => simp at h
        | true =>
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp only [ite_true, bind_ok] at h
          change rec next mid a b ap ai am an ar ak i bp bi bm bn br bk j s t e r =
            ok (Sum.inl out) at h
          rw [hnext]
          have hcount : pair.1.nfields = pair.2.nfields := by scalar_tac
          exact .cons hname hcount (match_expr_trace _ _ _ _ hc) (by apply ih next mid; exact h)

/-- The checked syntax of a declaration kind. Recursor parent identifiers do
not occur in `KindReads`; their equality belongs to the named installer bridge. -/
inductive KindTrace : native.Match → env.Kind → env.Kind → native.Match → Prop
  | axiomK (m) : KindTrace m .Axiom .Axiom m
  | opaqueK (m) : KindTrace m .Opaque .Opaque m
  | definition {m out a b ha hb} : ExprTrace m a b out →
      KindTrace m (.Definition a ha) (.Definition b hb) out
  | inductiveK {m np ni ac bc rec ar an br bn aa ba} : NamesCompared m ac.val bc.val →
      NamesCompared m aa.val ba.val →
      KindTrace m (.Inductive np ni ac rec ar an aa) (.Inductive np ni bc rec br bn ba) m
  | constructorK {m n k np nf} : native.Match.name m n k = ok true →
      KindTrace m (.Constructor n np nf) (.Constructor k np nf) m
  | recursor {m out np ni nm minors ar br k p q} : ar.val.length = br.val.length →
      RuleSequence m (ar.val.zip br.val) out →
      KindTrace m (.Recursor np ni nm minors ar k p) (.Recursor np ni nm minors br k q) out
  | quot (m s) : KindTrace m (.Quot s) (.Quot s) m

private theorem recursor_metadata {ap ai am an bp bi bm bn : Usize} {ak bk : Bool}
    (h : TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqUsize)
      (core.cmp.PartialEqShared core.cmp.PartialEqBool)
      (ap, ai, am, an, ak) (bp, bi, bm, bn, bk) = ok false) :
    ap = bp ∧ ai = bi ∧ am = bm ∧ an = bn ∧ ak = bk := by
  simp [TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne,
    core.cmp.PartialEqShared, core.cmp.PartialEqUsize, core.cmp.PartialEqBool,
    core.cmp.PartialEq.ne.trait_default, core.cmp.impls.PartialEqBool.eq] at h
  split_ifs at h <;> simp_all <;> scalar_tac

/-- Every successful generated kind test supplies the corresponding checked
trace, with equality up to the definition hints the matcher ignores. -/
theorem match_kind_trace {m out : native.Match} {a b : env.Kind}
    (h : native.Match.kind m a b = ok (true, out)) : KindTrace m a b out := by
  unfold native.Match.kind at h
  repeat' first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  | simp only [lift, bind_ok, Aeneas.Std.bind_assoc, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
      alloc.string.String.Insts.CoreCmpPartialEqString.eq,
      core.cmp.impls.PartialEqUsize.eq, core.cmp.impls.PartialEqBool.eq,
      TupleXWVUT.Insts.CoreCmpPartialEqTupleXWVUT.ne, core.cmp.PartialEqShared,
      core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.trait_default,
      core.cmp.impls.PartialEqUsize.ne, core.cmp.impls.PartialEqBool.ne] at h
  | (fail_if_success (have _ := match_names_compared h)
     split at h)
  | (guard_cursor_bind h
     have hs := bind_eq_ok h
     clear h
     obtain ⟨value, hr, h⟩ := hs
     first
     | (have hstate := match_names_state hr
        have hcomp := fun (ht : value.1 = true) => match_names_compared
          (by simpa only [← ht, Prod.eta] using hr))
     | skip)
  all_goals try simp_all only [lift, core.cmp.impls.PartialEqUsize.eq,
    core.cmp.impls.PartialEqBool.eq, alloc.string.String.Insts.CoreCmpPartialEqString.eq,
    Result.ok.injEq, Prod.mk.injEq, decide_eq_true_eq, beq_iff_eq]
  all_goals first
  | (simp at h; done)
  | exact .definition (match_expr_trace _ _ _ _ h)
  | (
     have hlast := match_names_compared h
     obtain ⟨hslast, hclast⟩ := hlast
     obtain ⟨hsfirst, hcfirst⟩ := hcomp (by trivial)
     simp_all only [decide_eq_true_eq, decide_eq_true_eq]
     subst_vars
     exact .inductiveK (by simpa [alloc.vec.Vec.deref] using hcfirst)
       (by simpa [alloc.vec.Vec.deref] using hclast))

  | (try simp only [Result.ok.injEq, Prod.mk.injEq] at h
     obtain ⟨htrue, rfl⟩ := h
     first
     | contradiction
     | exact .axiomK _
     | exact .opaqueK _
     | (try simp_all only [decide_eq_true_eq]
        subst_vars
        exact .constructorK (by assumption))
     | (try simp_all only [beq_iff_eq]
        subst_vars
        exact .quot _ _)
     | (have hm := recursor_metadata (by assumption)
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩
        simp_all only [core.slice.Slice.iter, bind_ok,
          core.iter.traits.iterator.Iterator.zip.trait_default,
          core.iter.traits.iterator.Iterator.zip.default,
          SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
          Result.ok.injEq]
        subst_vars
        apply KindTrace.recursor
        · scalar_tac
        · have ht := match_kind_loop_sequence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
          simpa [rulePairs, alloc.vec.Vec.deref, alloc.vec.Vec.val] using ht))



end Kernel.Proof.Native
