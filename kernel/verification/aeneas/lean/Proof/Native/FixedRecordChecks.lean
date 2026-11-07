import Proof.Native.FixedRecordTrace
import Proof.Native.FixedParserReduction

/-! Kernel-checked record transitions for the fixed-data evaluator. -/

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native.FixedData.Checks

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option cbv.maxSteps 2000000

checked_result universeParamName := native.Reference.record initial document (toStr "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}")
checked_result universeParam := native.Reference.record universeParamName.1 document (toStr "{\"il\":1,\"param\":2}")
checked_result unicodeName := native.Reference.record universeParam.1 document (toStr "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"\\u03b1\"}}")
checked_result sortExpr := native.Reference.record unicodeName.1 document (toStr "{\"ie\":0,\"sort\":1}")

end Kernel.Proof.Native.FixedData.Checks
