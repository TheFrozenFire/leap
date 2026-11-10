module

public import Proof.Spec.History

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

universe w

open ConLeche.SetTheory ConLeche.SetModel

/-- Con-leche's `Model` shape with membership asserted exactly for clean constants. The proof point and graph representation are those of `SetTheory`/`SetModel`, not an externally chosen marker. -/
def RelevantModel (V : Type w) [ConLeche.SetTheory V] (env : ConLeche.Env)
    (clean : ConLeche.Name → Prop) : Prop :=
  ∃ cval : ConLeche.Name → (ConLeche.LevelParam → Nat) → V,
    (∀ c ∈ env.consts, clean c.name → ∀ (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V),
      ∃ T, ConLeche.Denotes cval env φ ρ c.toConstantVal.type T ∧ cval c.name φ ∈ˢ T) ∧
    (∀ (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V) (F : V),
      ConLeche.Denotes cval env φ ρ (.const ConLeche.falseName []) F → F = empty) ∧
    (∀ (u : ConLeche.Level) (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V) (E A a b : V),
      ConLeche.Denotes cval env φ ρ (.const ConLeche.eqName [u]) E →
      A ∈ˢ univ (ConLeche.Level.eval φ u) → a ∈ˢ A → b ∈ˢ A →
      app (app (app E A) a) b = eqv a b)

/-- The restricted model is consistent on the empty semantic export, even if every name is marked clean. This does not assert that the executable accepts a zero-byte input (it requires metadata). -/
theorem relevantModel_empty (V : Type w) [ConLeche.SetTheory V] (clean : ConLeche.Name → Prop) :
    RelevantModel V ConLeche.Env.empty clean := by
  refine ⟨fun _ _ => empty, ?_, ?_, ?_⟩
  · simp [ConLeche.Env.empty]
  · intro φ ρ F h
    cases h with
    | const hf _ => simp [ConLeche.Env.find?, ConLeche.Env.empty] at hf
  · intro u φ ρ E A a b h
    cases h with
    | const hf _ => simp [ConLeche.Env.find?, ConLeche.Env.empty] at hf

/-- A nonempty semantic environment can require membership for every stored constant: its single inductive denotes the empty proposition and its type denotes the universe of propositions. -/
theorem relevantModel_singleton_false (V : Type w) [ConLeche.SetTheory V] :
    RelevantModel V ⟨[.indInfo ⟨ConLeche.falseName, [], .sort .zero⟩ { all := [ConLeche.falseName] }], []⟩ (fun _ => True) := by
  refine ⟨fun _ _ => empty, ?_, ?_, ?_⟩
  · intro c hc _ φ ρ
    simp only [List.mem_singleton] at hc
    subst c
    exact ⟨_, .sort, empty_mem_univ 0⟩
  · intro φ ρ F h
    cases h
    rfl
  · intro u φ ρ E A a b h
    cases h with
    | const hf _ =>
      simp [ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
        ConLeche.eqName, ConLeche.falseName] at hf

/-- Membership for a clean constant whose type is `False` contradicts the fixed meaning of `False`. -/
theorem RelevantModel.no_false {V : Type w} [ConLeche.SetTheory V] {env clean}
    (h : RelevantModel V env clean) {c} (hc : c ∈ env.consts) (hclean : clean c.name)
    (ht : c.toConstantVal.type = .const ConLeche.falseName []) : False := by
  obtain ⟨cval, hmem, hfalse, _⟩ := h
  obtain ⟨T, hT, hm⟩ := hmem c hc hclean (fun _ => 0) (fun _ => empty)
  rw [ht] at hT
  rw [hfalse _ _ _ hT] at hm
  exact not_mem_empty _ hm

end
end Kernel.Proof.Spec
