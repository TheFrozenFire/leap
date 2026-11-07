import Proof.Terms.Block
import Proof.Terms.SubstFrame
import Proof.Terms.SubstPublic

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Terms

/-- The simultaneous-substitution cache has a readable stored argument context. -/
def BlockCacheWF (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : Prop :=
  ∃ xs, List.Forall₂ (ExprReads t env locals) t.scope.values.val xs ∧
    BlockMemoWF t env locals xs t.scope.block_cache

private theorem exprs_read_unique {t env locals ids xs ys}
    (hx : List.Forall₂ (ExprReads t env locals) ids xs)
    (hy : List.Forall₂ (ExprReads t env locals) ids ys) : xs = ys := by
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | cons hx hxs ih =>
    cases hy with
    | cons hy hys => exact congrArg₂ List.cons (hx.functional hy) (ih hys)

/-- A stored block-argument vector has one semantic context. -/
theorem BlockCacheWF.for_context {t env locals xs} (hw : BlockCacheWF t env locals)
    (ha : List.Forall₂ (ExprReads t env locals) t.scope.values.val xs) :
    BlockMemoWF t env locals xs t.scope.block_cache := by
  obtain ⟨ys, hy, hm⟩ := hw
  rwa [exprs_read_unique hy ha] at hm

/-- Replacing the simultaneous-substitution arguments retains its memo only for the identical vector. -/
theorem set_arguments_spec {t env locals values xs s'}
    (hw : TermsWF t env locals) (hm : BlockCacheWF t env locals)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : scope_backend.Storage.set_arguments t.scope values = ok s') :
    TermsWF {t with scope := s'} env locals ∧
      ReadingExtends t {t with scope := s'} env env ∧ s'.values = values ∧
      BlockMemoWF {t with scope := s'} env locals xs s'.block_cache := by
  unfold scope_backend.Storage.set_arguments at h
  obtain ⟨old, hold, h⟩ := bind_eq_ok h
  obtain ⟨new, hnew, h⟩ := bind_eq_ok h
  obtain ⟨same, hsame, h⟩ := bind_eq_ok h
  cases same with
  | true =>
    cases Result.ok_injective h
    have he := same_indices_sound hsame
    cases Result.ok_injective hold
    cases Result.ok_injective hnew
    have he' : t.scope.values.val = values.val := he
    obtain ⟨ys, hy, hm⟩ := hm
    have hxy := exprs_read_unique (he' ▸ hy) ha
    subst ys
    exact ⟨hw, ⟨.refl _, .refl _, .refl _⟩, alloc.vec.Vec.ext _ _ he', hm⟩
  | false =>
    obtain ⟨empty, hc, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨hw.transport rfl rfl rfl, ⟨.refl _, .refl _, .refl _⟩, rfl, packed_memo_clear hc⟩

/-- With at most one loose bound variable, simultaneous substitution uses only its newest argument. -/
theorem instantiateMany_bound_one (xs : List ConLeche.Expr) (hne : xs ≠ [])
    (x : ConLeche.Expr) (depth : Nat) (h : x.bvarBound ≤ depth + 1) :
    instantiateMany xs depth x = x.instantiate1Lift
      (xs[xs.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)) depth := by
  have hlen := List.length_pos_iff.mpr hne
  induction x generalizing depth with
  | bvar i =>
    simp only [ConLeche.Expr.bvarBound] at h
    by_cases hi : i < depth
    · simp [instantiateMany, ConLeche.Expr.instantiate1Lift, hi,
        show i ≠ depth by omega, show ¬ i > depth by omega]
    · have heq : i = depth := by omega
      subst i
      simp [instantiateMany, ConLeche.Expr.instantiate1Lift, hlen]
  | _ => simp_all [ConLeche.Expr.bvarBound, instantiateMany, ConLeche.Expr.instantiate1Lift]

/-- The storage wrapper implements simultaneous capture-avoiding substitution, including its empty, closed, and single-variable fast paths. -/
theorem many_spec {t env locals values xs e x out}
    (hw : TermsWF t env locals) (hm : BlockCacheWF t env locals)
    (hs : SubstMemoWF t env locals t.scope.subst_cache)
    (hr : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : scope_backend.Storage.many t.scope e values = ok out) :
    ScopeResult t env locals t.scope (instantiateMany xs 0 x) out := by
  unfold scope_backend.Storage.many at h
  obtain ⟨empty, he, h⟩ := bind_eq_ok h
  cases empty with
  | true =>
    cases Result.ok_injective h
    have hv : values.val = [] := by simpa [alloc.vec.Vec.is_empty] using he
    rw [hv] at ha
    cases ha
    rw [instantiateMany_nil]
    exact .keep hw hr
  | false =>
    have hv : values.val ≠ [] := by simpa [alloc.vec.Vec.is_empty] using he
    have hxpos : 0 < xs.length := by rw [← ha.length_eq]; exact List.length_pos_iff.mpr hv
    have hx : xs ≠ [] := List.ne_nil_of_length_pos hxpos
    obtain ⟨bound, hb, h⟩ := bind_eq_ok h
    have hbound := bound_spec hw hr hb
    split at h
    · cases Result.ok_injective h
      rw [instantiateMany_closed (by scalar_tac : x.bvarBound ≤ 0)]
      exact .keep hw hr
    · split at h
      · obtain ⟨last, hl, h⟩ := bind_eq_ok h
        obtain ⟨value, hvalue, h⟩ := bind_eq_ok h
        have hlast : last.val = values.val.length - 1 := by
          have hh := UScalar.sub_equiv (alloc.vec.Vec.len values) 1#usize
          rw [hl] at hh
          simp only [Result.match.ok] at hh
          scalar_tac
        have hlt : last.val < values.val.length := by
          have hp := List.length_pos_iff.mpr hv
          omega
        rw [alloc.vec.Vec.index_slice_index] at hvalue
        have hidx := alloc.vec.Vec.index_usize_spec values last hlt
        rw [hvalue, WP.spec_ok] at hidx
        have hread : ExprReads t env locals value (xs[xs.length - 1]'(by omega)) := by
          rw [hidx]
          have hrel := ha.get hlt (by rw [← ha.length_eq]; exact hlt)
          simpa only [List.get_eq_getElem, hlast, ha.length_eq] using hrel
        have hout := subst_spec t env locals value t.scope e 0#u32 out x (xs[xs.length - 1]'(by omega))
          hw hs hr hread h
        have hscope := hout.toScopeResult
        rw [instantiateMany_bound_one xs hx x 0 (by scalar_tac)]
        exact hscope
      · obtain ⟨next, hset, h⟩ := bind_eq_ok h
        obtain ⟨hw', hg, hvalues, hm'⟩ := set_arguments_spec hw hm ha hset
        have ha' : List.Forall₂ (ExprReads {t with scope := next} env locals) next.values.val xs := by
          rw [hvalues]
          exact ha.imp fun _ _ h => h.mono hg
        have hout := block_spec t env locals xs next e 0#u32 out x hw' hm' (hr.mono hg) ha' h
        exact hout.toScopeResult.prefix hg.nodes

/-- Copying a handle slice into a vector preserves its exact argument order. -/
theorem handles_to_vec {s : Slice U32} {v}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨cloned, hc, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hs := Slice.clone_spec (s := s) (clone := core.clone.CloneU32.clone) (by intros; rfl)
  rw [hc, WP.spec_ok] at hs
  exact congrArg Slice.val hs.symm

/-- The public simultaneous-substitution adapter reads as the expression operation with oldest-to-newest arguments. -/
theorem subst_many_of_memo {t env locals values xs e x result t'}
    (hw : TermsWF t env locals) (hm : BlockCacheWF t env locals)
    (hs : SubstMemoWF t env locals t.scope.subst_cache)
    (hr : ExprReads t env locals e x)
    (ha : List.Forall₂ (ExprReads t env locals) values.val xs)
    (h : term.Terms.subst_many t e values = ok (result, t')) :
    TermsWF t' env locals ∧ ReadingExtends t t' env env ∧
      ExprReads t' env locals result (instantiateMany xs 0 x) := by
  unfold term.Terms.subst_many term.scope_adapter.many at h
  dsimp only at h
  split at h
  · obtain ⟨value, hvalue, h⟩ := bind_eq_ok h
    have hlen : values.val.length = 1 := by scalar_tac
    have hvl : values.val = [value] := by
      have hv := Slice.index_usize_spec values 0#usize (by scalar_tac)
      rw [hvalue, WP.spec_ok] at hv
      have hlist := List.eq_cons_of_length_one hlen
      simp only [show (0#usize : Usize).val = 0 from rfl] at hv
      simpa only [List.get_eq_getElem, List.singleton] using hlist.trans (congrArg List.singleton hv.symm)
    rw [hvl] at ha
    cases ha with
    | cons hv has =>
      cases has
      obtain ⟨hw', hg, _, hr'⟩ := subst_at_of_memo hw hs hr hv h
      exact ⟨hw', hg, by simpa only [instantiateMany_singleton, show (0#u32 : U32).val = 0 from rfl] using hr'⟩
  · obtain ⟨copied, hcopy, h⟩ := bind_eq_ok h
    obtain ⟨⟨out, next⟩, hmany, h⟩ := bind_eq_ok h
    obtain ⟨index, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hout := many_spec hw hm hs hr (by simpa only [handles_to_vec hcopy] using ha) hmany
    refine ⟨hout.wf, ⟨hout.extension, .refl _, .refl _⟩, hout.reads result ?_⟩
    cases out <;> simp_all [core.option.Option.expect, Result.ofOption]

end Kernel.Proof.Terms
