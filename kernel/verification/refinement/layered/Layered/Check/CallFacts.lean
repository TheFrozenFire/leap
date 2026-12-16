import Layered.Check.InputBuilders
import Layered.Check.HolderTransport
import Layered.Check.NativeFrame
import Layered.Check.FlushFrames
import Layered.Check.PackageContext
import Layered.Check.DeclareFrames
import Layered.Check.NdjsonDeps

/-!
# Facts of Single Kernel Calls

What one call of the kernel keeps, stated from the input before the call to the input after it, with only the
facts the call's proof reads. The M1 entry steps and the session theorem compose these per call.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem insert_arc_nameMap {ev : env.Environment} {d : alloc.sync.Arc env.Decl} {p}
    (h : env.Environment.insert_arc ev d = Result.ok p) : p.2.name_map = ev.name_map := by
  sorry

theorem insert_nameMap {ev : env.Environment} {d : env.Decl} {p}
    (h : env.Environment.insert ev d = Result.ok p) : p.2.name_map = ev.name_map := by
  unfold env.Environment.insert at h
  simp only [lift, bind_ok] at h
  exact insert_arc_nameMap h

theorem str_name_callFrame {ev ev' : env.Environment} {pre n : U32} {part : Str} (hnt : NameTablesOK ev)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
      ArenaExtends ev.names ev'.names ∧ RowsKept ev ev' := by
  sorry

theorem num_name_callFrame {ev ev' : env.Environment} {pre n : U32} {num : num_bigint.biguint.BigUint}
    (hnt : NameTablesOK ev) (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat ∧ ArenaExtends ev.name_keys ev'.name_keys ∧
      ArenaExtends ev.names ev'.names ∧ RowsKept ev ev' := by
  sorry

theorem snapshot_for_checking_nameMap {ev : env.Environment} {p}
    (h : env.Environment.snapshot_for_checking ev = Result.ok p) : p.2.name_map = ev.name_map := by
  unfold env.Environment.snapshot_for_checking at h
  unwind h
  cases Result.ok_injective h
  rfl

end Layered.Check
