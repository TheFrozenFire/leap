import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- The neutral subject recorded by a typed traversal after a segment of eliminations. Nonneutral subjects keep their code, as in `CVal.snoc`. -/
def CVal.snocAll (value : CVal) (eliminations : List CElim) : CVal :=
  eliminations.foldl CVal.snoc value

@[simp] theorem CVal.snocAll_nil (value : CVal) : value.snocAll [] = value := rfl

@[simp] theorem CVal.snocAll_cons (value : CVal) (elimination : CElim) (rest : List CElim) :
    value.snocAll (elimination :: rest) = (value.snoc elimination).snocAll rest := rfl

@[simp] theorem CVal.snocAll_append (value : CVal) (first rest : List CElim) :
    value.snocAll (first ++ rest) = (value.snocAll first).snocAll rest :=
  List.foldl_append

@[simp] theorem CVal.snocAll_neutral (head : CHead) (segment eliminations : List CElim) :
    (CVal.neutral head segment).snocAll eliminations = .neutral head (segment ++ eliminations) := by
  induction eliminations generalizing segment with
  | nil => simp [CVal.snocAll]
  | cons elimination rest ih =>
    simpa only [CVal.snocAll_cons, CVal.snoc, List.append_assoc, List.singleton_append] using
      ih (segment ++ [elimination])

/-- A typed elimination list splits at any segment, retaining the intermediate type and the exact subject used by its continuation. -/
theorem Derives.spine_split {W frame grade value type first rest result}
    (typed : Derives W frame (.spine grade value type (first ++ rest) result)) :
    ∃ middle, Derives W frame (.spine grade value type first middle) ∧
      Derives W frame (.spine grade (value.snocAll first) middle rest result) := by
  induction first generalizing value type with
  | nil => exact ⟨type, .spineNil, typed⟩
  | cons elimination first ih =>
    cases typed with
    | spineAppIO reduced pi instantiated tail =>
      obtain ⟨middle, segment, continuation⟩ := ih tail
      exact ⟨middle, .spineAppIO reduced pi instantiated segment, continuation⟩
    | spineAppFull reduced pi domain argument comparison comparison' instantiated tail =>
      obtain ⟨middle, segment, continuation⟩ := ih tail
      exact ⟨middle, .spineAppFull reduced pi domain argument comparison comparison' instantiated segment,
        continuation⟩
    | spineProj projected tail =>
      obtain ⟨middle, segment, continuation⟩ := ih tail
      exact ⟨middle, .spineProj projected segment, continuation⟩

/-- Typed elimination segments compose for every subject, grade and mixture of applications and projections. -/
theorem Derives.spine_compose {W frame grade value type first middle rest result}
    (segment : Derives W frame (.spine grade value type first middle))
    (continuation : Derives W frame (.spine grade (value.snocAll first) middle rest result)) :
    Derives W frame (.spine grade value type (first ++ rest) result) := by
  induction first generalizing value type with
  | nil => cases segment; exact continuation
  | cons elimination first ih =>
    cases segment with
    | spineAppIO reduced pi instantiated tail =>
      exact .spineAppIO reduced pi instantiated (ih tail continuation)
    | spineAppFull reduced pi domain argument comparison comparison' instantiated tail =>
      exact .spineAppFull reduced pi domain argument comparison comparison' instantiated (ih tail continuation)
    | spineProj projected tail => exact .spineProj projected (ih tail continuation)

/-- Actual elimination execution splits at a segment and retains its actual intermediate result, including reductions before projections. -/
theorem Derives.applyElims_split {W frame value first rest result}
    (applied : Derives W frame (.applyElims value (first ++ rest) result)) :
    ∃ middle, Derives W frame (.applyElims value first middle) ∧
      Derives W frame (.applyElims middle rest result) := by
  induction first generalizing value with
  | nil => exact ⟨value, .elimsNil, applied⟩
  | cons elimination first ih =>
    cases applied with
    | elimsApp applied tail =>
      obtain ⟨middle, segment, continuation⟩ := ih tail
      exact ⟨middle, .elimsApp applied segment, continuation⟩
    | elimsProjRed reducible reduced projected tail =>
      obtain ⟨middle, segment, continuation⟩ := ih tail
      exact ⟨middle, .elimsProjRed reducible reduced projected segment, continuation⟩
    | elimsProj irreducible projected tail =>
      obtain ⟨middle, segment, continuation⟩ := ih tail
      exact ⟨middle, .elimsProj irreducible projected segment, continuation⟩

/-- Actual elimination executions compose at their common intermediate result. -/
theorem Derives.applyElims_compose {W frame value first middle rest result}
    (segment : Derives W frame (.applyElims value first middle))
    (continuation : Derives W frame (.applyElims middle rest result)) :
    Derives W frame (.applyElims value (first ++ rest) result) := by
  induction first generalizing value with
  | nil => cases segment; exact continuation
  | cons elimination first ih =>
    cases segment with
    | elimsApp applied tail => exact .elimsApp applied (ih tail)
    | elimsProjRed reducible reduced projected tail =>
      exact .elimsProjRed reducible reduced projected (ih tail)
    | elimsProj irreducible projected tail => exact .elimsProj irreducible projected (ih tail)

/-- A value-typing spine for a neutral head supplies the full continuation after any recorded segment,
for the neutral itself or for the tag variant a value-typing memo typed. -/
theorem VTypeD.neutral_continuation {W frame grade head first rest result}
    (typed : VTypeD W frame grade (.neutral head (first ++ rest)) result) :
    ∃ head' first' rest' initial middle,
      (head' = head ∧ first' = first ∧ rest' = rest ∨
        CHead.TagVariant W.ClassFits head head' ∧ CElim.TagVariants W.ClassFits first first' ∧
          CElim.TagVariants W.ClassFits rest rest') ∧
      Derives W frame (.headTy grade head' initial) ∧
      Derives W frame (.spine grade (.neutral head' []) initial first' middle) ∧
      Derives W frame (.spine grade (.neutral head' first') middle rest' result) := by
  unfold VTypeD at typed
  generalize hf : Form.vtype grade (.neutral head (first ++ rest)) result = f at typed
  induction typed generalizing head first rest result with
  | vPiIO pi => cases hf; cases pi
  | vNeutral headType spine =>
    cases hf
    obtain ⟨middle, segment, continuation⟩ := spine.spine_split
    exact ⟨_, _, _, _, middle, Or.inl ⟨rfl, rfl, rfl⟩, headType, segment,
      by simpa only [CVal.snocAll_neutral, List.nil_append] using continuation⟩
  | vtypeVariant variant _ ih =>
    cases hf
    obtain ⟨head₁, _, rfl, hh, hs⟩ := variant.neutral_inv
    obtain ⟨first₁, rest₁, rfl, hfirst, hrest⟩ := hs.append_inv
    obtain ⟨head', first', rest', initial, middle, hv, hty, segment, continuation⟩ := ih rfl
    refine ⟨head', first', rest', initial, middle, Or.inr ?_, hty, segment, continuation⟩
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨hh', hf', hr'⟩
    · exact ⟨hh, hfirst, hrest⟩
    · exact ⟨TagRel.trans hh hh', TagRel.trans hfirst hf', TagRel.trans hrest hr'⟩
  | _ => cases hf

end Kernel.Proof.Nbe
