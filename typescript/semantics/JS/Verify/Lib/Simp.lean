import Lean

/-- Simplification rules for generated TypeScript models and their contracts. -/
register_simp_attr ts_simp

/-- Proven bridges from contract specification models to canonical library predicates. -/
register_simp_attr ts_predicate
