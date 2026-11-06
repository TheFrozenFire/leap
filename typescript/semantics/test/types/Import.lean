import JS.Types.Import

open JS JS.Types

import_typed_js "../../../examples/sorting/sort.ts"
import_js "../../../examples/sorting/sort.ts"

/-- The typed import carries the same syntax as the untyped one. -/
example : sort.typedModule.module = sort.module := rfl

/-- The declared type of `insert`, at the path of its function node. -/
example : sort.typedModule.types.lookup [0, 1] =
    some (.fn [] .unknown [.number, .array .number false] none (.array .number false)) := rfl
