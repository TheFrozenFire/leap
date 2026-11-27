# The Mathlib check's module changes

Each all-Mathlib run's changes to mathlib-check.txt (bench/remote/mathlib-check-adapt.py), with their reasons.

## 1127-0200-19c873522 against 1126-0212-bcffb9a9b

- added `Mathlib.CategoryTheory.Monoidal.Action.Basic` (563 modules): it regressed in 1127-0200-19c873522 against 1126-0212-bcffb9a9b (module exceeded 1800 CPU seconds), outside the check's closures and the mathlib part's build (1127-1230-85cbc030b); its closure has 12 of the run's 16 regressed modules
- dropped `Mathlib.Data.List.MinMax`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Data.Finset.Preimage`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Algebra.Algebra.Defs`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Order.SupIndep`: it lies in the closure of another of the check's modules
- dropped `Mathlib.Order.Interval.Finset.Fin`: the mathlib part (1127-1230-85cbc030b) builds its whole closure (779 modules), and the check's closures were over their earlier size
- dropped `Mathlib.Data.Set.Card`: the mathlib part (1127-1230-85cbc030b) builds its whole closure (969 modules), and the check's closures were over their earlier size

The check's closures: 1303 modules before, 1278 after.
