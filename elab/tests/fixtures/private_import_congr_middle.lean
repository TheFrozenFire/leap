module
import CompPoly.Data.Bytes.Bias
public section

/-! A module that imports the one that realized `Function.Involutive.toPerm.congr_simp` privately: its importers do
not load that module's data. -/

def privateImportCongrMiddle : Nat := 0
