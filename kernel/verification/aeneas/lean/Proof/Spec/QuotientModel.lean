import Proof.Nbe.SemanticSpec
import ConLeche.Model.BasisQuot

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- Application preserves the proof point along every spine. -/
theorem appN_pt (xs : List V) : Nbe.appN pt xs = pt := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [Nbe.appN, List.foldl_cons, app_pt] using ih

/-- Application preserves the empty graph along every spine. -/
theorem appN_empty (xs : List V) : Nbe.appN empty xs = empty := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [Nbe.appN, List.foldl_cons, app_empty] using ih

/-- A result distinct from both absorbing values forces a lambda argument
into its domain, even when subsequent arguments are unchecked. -/
theorem lamV_domain_of_spine {A : V} {F : V → V} {a : V} {xs : List V}
    (hp : Nbe.appN (app (lamV A F) a) xs ≠ pt)
    (he : Nbe.appN (app (lamV A F) a) xs ≠ empty) : a ∈ˢ A := by
  classical
  by_contra ha
  by_cases hf : lamV A F = pt
  · exact hp (by rw [hf, app_pt, appN_pt])
  · exact he (by rw [lamV_eq_graph hf, app_graph_of_not_mem ha, appN_empty])

/-- Positive quotient members cannot be the empty graph. -/
theorem ne_empty_of_mem_quotSet_pos {u : Nat} (hu : u ≠ 0) {A R q : V}
    (hq : q ∈ˢ quotSet u A R) : q ≠ empty := by
  obtain ⟨a, _, rfl⟩ := quotClass_surj hq
  rw [quotClass, ite_eq_right hu]
  exact ne_empty_of_mem (mem_upair_left _ _)

/-- A constructor application belonging to a positive quotient fits its own
three domains, has positive source universe, and is the target quotient's
class of the same representative. No source telescope premise is needed. -/
theorem quotMkV_positive_recovery {u w : Nat} (hu : u ≠ 0) {A R X S a : V}
    (major : Nbe.appN (quotMkV V w) [X, S, a] ∈ˢ quotSet u A R) :
    X ∈ˢ (univ w : V) ∧ S ∈ˢ relSpace V X ∧ a ∈ˢ X ∧ w ≠ 0 ∧
      a ∈ˢ A ∧ Nbe.appN (quotMkV V w) [X, S, a] = quotClass u A R a := by
  have hp : Nbe.appN (quotMkV V w) [X, S, a] ≠ pt :=
    ne_pt_of_mem_strict (strict_quotSet hu A R) major
  have he := ne_empty_of_mem_quotSet_pos hu major
  have hX : X ∈ˢ (univ w : V) :=
    lamV_domain_of_spine (xs := [S, a]) hp he
  have hS : S ∈ˢ relSpace V X := by
    apply lamV_domain_of_spine (xs := [a])
    · simpa only [quotMkV, Nbe.appN, List.foldl_cons, List.foldl_nil, app_lamV hX] using hp
    · simpa only [quotMkV, Nbe.appN, List.foldl_cons, List.foldl_nil, app_lamV hX] using he
  have ha : a ∈ˢ X := by
    apply lamV_domain_of_spine (xs := [])
    · simpa only [quotMkV, Nbe.appN, List.foldl_cons, List.foldl_nil,
        app_lamV hX, app_lamV hS] using hp
    · simpa only [quotMkV, Nbe.appN, List.foldl_cons, List.foldl_nil,
        app_lamV hX, app_lamV hS] using he
  have value : Nbe.appN (quotMkV V w) [X, S, a] = quotClass w X S a :=
    quotMkV_app V hX hS ha
  have hw : w ≠ 0 := by
    intro hw
    exact hp (by rw [value, quotClass, ite_eq_left hw])
  obtain ⟨target, same⟩ := quotClass_of_mem_quotSet_pos hu hw ha (value ▸ major)
  exact ⟨hX, hS, ha, hw, target, value.trans same⟩

/-- Quotient lift computes with a fitting representative at every universe. -/
theorem quotient_lift {u v : Nat} {A R B f h a : V}
    (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A)
    (hB : B ∈ˢ (univ v : V)) (hf : f ∈ˢ piV A fun _ => B)
    (hh : h ∈ˢ quotInvSpace V A R f) (ha : a ∈ˢ A) :
    Nbe.appN (quotLiftV V u v) [A, R, B, f, h, quotClass u A R a] = app f a :=
  Model.quotLiftV_fired hA hR hB hf hh ha

/-- At a positive target universe, major membership recovers the
representative and the lift equation across arbitrary constructor parameters
and source universe. -/
theorem quotient_lift_positive {u v w : Nat} (hu : u ≠ 0) {A R B f h X S a : V}
    (hA : A ∈ˢ (univ u : V)) (hR : R ∈ˢ relSpace V A)
    (hB : B ∈ˢ (univ v : V)) (hf : f ∈ˢ piV A fun _ => B)
    (hh : h ∈ˢ quotInvSpace V A R f)
    (major : Nbe.appN (quotMkV V w) [X, S, a] ∈ˢ quotSet u A R) :
    a ∈ˢ A ∧ Nbe.appN (quotLiftV V u v)
      [A, R, B, f, h, Nbe.appN (quotMkV V w) [X, S, a]] = app f a := by
  obtain ⟨_, _, _, _, ha, same⟩ := quotMkV_positive_recovery hu major
  exact ⟨ha, by rw [same]; exact quotient_lift hA hR hB hf hh ha⟩

/-- Quotient induction is proof-valued: a fitting minor returns the proof
point, which is also the induction head's interpretation. -/
theorem quotient_induction {u : Nat} {A R B h a : V}
    (prop : ∀ q, q ∈ˢ quotSet u A R → app B q ∈ˢ (univZero : V))
    (minor : h ∈ˢ piV A fun x => app B (quotClass u A R x)) (ha : a ∈ˢ A) :
    Nbe.appN pt [A, R, B, h, quotClass u A R a] = app h a := by
  rw [appN_pt]
  have typed : app h a ∈ˢ app B (quotClass u A R a) := app_mem_piV minor ha
  exact (eq_pt_of_mem_univZero (prop _ (quotClass_mem ha)) typed).symm

/-- Positive quotient induction recovers its representative from major
membership, without comparing constructor parameters or universes. -/
theorem quotient_induction_positive {u w : Nat} (hu : u ≠ 0) {A R B h X S a : V}
    (prop : ∀ q, q ∈ˢ quotSet u A R → app B q ∈ˢ (univZero : V))
    (minor : h ∈ˢ piV A fun x => app B (quotClass u A R x))
    (major : Nbe.appN (quotMkV V w) [X, S, a] ∈ˢ quotSet u A R) :
    a ∈ˢ A ∧ Nbe.appN pt [A, R, B, h, Nbe.appN (quotMkV V w) [X, S, a]] = app h a := by
  obtain ⟨_, _, _, _, ha, same⟩ := quotMkV_positive_recovery hu major
  exact ⟨ha, by rw [same]; exact quotient_induction prop minor ha⟩

end Kernel.Proof.ModelConstruction
