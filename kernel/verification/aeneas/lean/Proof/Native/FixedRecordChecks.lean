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

end Kernel.Proof.Native.FixedData.Checks
