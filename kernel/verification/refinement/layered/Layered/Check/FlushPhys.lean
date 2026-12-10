import Layered.Check.EntryPhysCore
import Layered.Check.CommitRewind
import Layered.Check.NdjsonBuilders

/-! A successful `flush` keeps the tables of an entry point. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- `flush` (`parse.rs:2079-2083`) succeeds by a successful `submit`, a successful `finish`, and no open mutual
block. -/
theorem flush_steps {inp inp' : parse.Input} (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    ∃ (sb : Usize) (i1 : parse.Input), parse.Input.submit inp sb = Result.ok (.Ok (), i1) ∧
      parse.Input.finish i1 = Result.ok (.Ok (), inp') ∧ inp'.clique = none := by
  sorry

#print axioms flush_steps

/-- A successful `flush` keeps the tables of an entry point and closes the mutual block. -/
theorem flush_physCore
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    (hArcGetMut : ∀ {α : Type} [Leap.EndStatement.ArenaRecord α] (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {inp inp' : parse.Input}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : FlushNameTablesOK inp.env) (hP : PhysCore inp)
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    PhysCore inp' ∧ inp'.clique = none := by
  sorry

#print axioms flush_physCore

end Layered.Check
