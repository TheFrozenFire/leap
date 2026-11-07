module
public import Kernel.Model.FxHash
@[expose] public section
open Aeneas Aeneas.Std
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace Kernel.Model.Fx

def referenceSample (n : Nat) : List U8 :=
  (List.range n).map (fun j => U8.ofNatCore ((j * 73 + 19) % 256)
    (by exact Nat.mod_lt _ (by decide)))

/-- Independent rustc-hash 2.1.3 reference values at the byte-compression and bulk-loop boundaries on x86-64. -/
theorem byte_reference_vectors :
    ([0, 1, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 65, 99]).map (fun n => (fxFinish [referenceSample n]).val) =
      [17606491139363777937, 2830420108025519982, 1368841896554682361, 7390898091566079193, 8602004460916723254, 17092281753488296114, 2632856682511111942, 3094328676936782730, 9718741910871891019, 1839587182060705810, 4611891679178922680, 15432216777888245613, 12872207463598772011, 17284007102964258994] := by decide +kernel

/-- Separate byte writes are compressed separately by Rust's Hasher implementation. -/
theorem write_boundary_reference_vectors :
    ([0, 1, 8, 16, 32, 49] : List Nat).map
      (fun n => (fxFinish [referenceSample n, referenceSample (2*n+1)]).val) =
      [15551759699633540313, 12821092824079363141, 17808938743681181575, 6901071932661811763, 8580049920689701742, 9288478053075199314] := by decide +kernel

end Kernel.Model.Fx
