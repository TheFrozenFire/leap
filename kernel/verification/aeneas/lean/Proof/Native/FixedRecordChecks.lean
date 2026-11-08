import Proof.Native.FixedDocument
import Proof.Native.FixedParserReduction

/-! Kernel-checked decoding of fixed source records. -/

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedData.Checks

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option cbv.maxSteps 2000000

checked_result universeParamNameSource := StdModel.strOfString "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}"
checked_result universeParamName := ingest.decode document universeParamNameSource
checked_result universeParam := ingest.decode document (toStr "{\"il\":1,\"param\":2}")
checked_result unicodeName := ingest.decode document (toStr "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"\\u03b1\"}}")
checked_result sortExpr := ingest.decode document (toStr "{\"ie\":0,\"sort\":1}")


/-- The factored fixed source decodes to its exact string-name record. -/
theorem universeParamName_record : universeParamName.1 =
    .Ok (.Name (.Small 2#u64) (.Small 0#u64) (.Str (toStr "u"))) := by
  rw [toStr_eq "u" (by rw [U32.max_eq]; decide +kernel)]
  with_unfolding_all rfl

/-- The fixed universe row preserves its source index and parameter index. -/
theorem universeParam_record : universeParam.1 =
    .Ok (.Level (.Small 1#u64) (.Param (.Small 2#u64))) := by rfl

/-- The JSON Unicode escape has the exact decoded structural name component. -/
theorem unicodeName_record : unicodeName.1 =
    .Ok (.Name (.Small 3#u64) (.Small 0#u64) (.Str (toStr "α"))) := by
  rw [toStr_eq "α" (by rw [U32.max_eq]; decide +kernel)]
  with_unfolding_all rfl

/-- The fixed sort row retains both the expression and universe source indices. -/
theorem sortExpr_record : sortExpr.1 =
    .Ok (.Expr (.Small 0#u64) (.Sort (.Small 1#u64))) := by rfl

end Kernel.Proof.Native.FixedData.Checks
