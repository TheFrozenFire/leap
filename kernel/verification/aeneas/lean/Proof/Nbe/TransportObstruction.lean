import Proof.Nbe.IORel

open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

universe u v

variable {Code : Type u} {V : Type v} [SetTheory V]

noncomputable section

open Classical

/-- A family of types with an empty fibre at the empty truth value. -/
def testFibre (x : V) : V := if x = empty then empty else univZero

/-- A graph that uses the infer-only point clause at the empty fibre. -/
def testBody (x : V) : V := if x = empty then pt else empty

def testShape (code : Code) : TypeShape Code V :=
  .pi code univZero (fun x => .atom (testFibre x))

def testGraph : V := graph testBody univZero

theorem testShape_graded (code : Code) : (testShape (V := V) code).Graded := by
  refine ⟨IsTy_univZero, fun x _ => ?_⟩
  change IsTy (testFibre x)
  unfold testFibre
  split
  · exact IsTy_empty
  · exact IsTy_univZero

theorem testShape_meaning (code : Code) : (testShape (V := V) code).meaning = empty := by
  apply ext
  intro f
  constructor
  · intro hf
    have ha : (empty : V) ∈ˢ univZero := mem_univZero.mpr (empty_subset _)
    have hb := app_mem_piV hf ha
    change app f empty ∈ˢ testFibre empty at hb
    simp only [testFibre] at hb
    exact (not_mem_empty _ hb).elim
  · intro hf
    exact (not_mem_empty _ hf).elim

theorem testGraph_ne_point : (testGraph : V) ≠ pt := graph_ne_pt

theorem testGraph_io (code : Code) : IORel (testShape code) (testGraph : V) := by
  apply IORel.hereditary IsTy_univZero
  · exact ⟨fun x => sing (testBody x), graph_mem_piSet (fun _ _ => mem_sing.mpr rfl)⟩
  · refine ⟨unitSet, mem_univZero.mpr (Subset.refl _), ?_⟩
    change app (graph testBody univZero) unitSet ≠ pt
    rw [app_graph (mem_univZero.mpr (Subset.refl _))]
    simpa only [testBody, ite_eq_right unitSet_ne_empty] using (pt_ne_empty (V := V)).symm
  · intro x hx
    change IORel (.atom (testFibre x)) (app (graph testBody univZero) x)
    rw [app_graph hx]
    by_cases h : x = empty
    · simp only [testBody, ite_eq_left h]
      exact .point
    · apply IORel.member
      simp only [IOMem, TypeShape.Graded, TypeShape.meaning, testFibre, testBody, ite_eq_right h]
      exact ⟨IsTy_univZero, mem_univZero.mpr (empty_subset _)⟩

theorem testGraph_not_io_atom : ¬ IORel (.atom (empty : V) : TypeShape Code V) testGraph := by
  intro h
  rcases IORel.atom_iff.mp h with h | h
  · exact testGraph_ne_point h
  · exact not_mem_empty _ h.2

/-- Type denotation equality, even for graded types, cannot transport the
hereditary infer-only certificate. Cache transport must preserve type views. -/
theorem io_transport_not_extensional (code : Code) :
    ∃ (T U : TypeShape Code V) (f : V),
      T.Graded ∧ U.Graded ∧ T.meaning = U.meaning ∧ IORel T f ∧ ¬ IORel U f :=
  ⟨testShape code, .atom empty, testGraph, testShape_graded code, IsTy_empty,
    testShape_meaning code, testGraph_io code, testGraph_not_io_atom⟩

/-- An infer-only semantic certificate for the body cannot select a lambda's
delayed codomain: the point satisfies every such certificate, including an
empty codomain that does not contain the abstraction. An independent
inference derivation must select the body type. -/
theorem io_body_does_not_select_delayed_type (code : Code) :
    let A : V := unitSet
    let B : V → TypeShape Code V := fun _ => .atom empty
    (∀ x, x ∈ˢ A → IORel (B x) pt) ∧
      ¬ lamV A (fun _ => pt) ∈ˢ (TypeShape.pi code A B).meaning := by
  refine ⟨fun _ _ => .point, ?_⟩
  intro h
  have hb := app_mem_piV h pt_mem_unitSet
  exact not_mem_empty _ hb

/-- Even semantic membership in a binder's domain does not identify an
infer-only argument type. An identity body's delayed inference observes the
argument representation's type evidence, not only its denotation. -/
theorem io_argument_does_not_determine_type :
    ∃ (A x : V) (T U : TypeShape Code V),
      IsTy A ∧ x ∈ˢ A ∧ T.Graded ∧ U.Graded ∧
      IORel T x ∧ IORel U x ∧ T.meaning ≠ U.meaning := by
  refine ⟨unitSet, pt, .atom unitSet, .atom empty, ?_, pt_mem_unitSet,
    ?_, IsTy_empty, .point, .point, unitSet_ne_empty⟩
  all_goals exact Or.inl (mem_univZero.mpr (Subset.refl _))

end

end Kernel.Proof.Nbe
