import JS.Verify
import JS.Verify.Lib

namespace EsToolkit

set_option ts.traceObligations true in
verify_ts "../estoolkit/difference.ts"

end EsToolkit
