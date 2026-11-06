import JS.Import

import_js "programs/bool_true.js"
import_js "programs/exports.ts"
import_js "programs/destructure_object.js"
import_js "programs/try_catch_finally.js"
import_js "programs/template.js"
import_js "programs/negative_zero.js"

example : bool_true.module.exports = [("main", "main")] := by decide

example : bool_true.module.body =
    [.funDecl "main" (.mk (some "main") [] none [.return (some (.bool true))] .normal)] := rfl

example : exports.module.exports = [("flag", "a"), ("b", "b"), ("main", "main")] := by decide

example : negative_zero.module.body =
    [.funDecl "main" (.mk (some "main") [] none
      [.return (some (.unary .neg (.num ⟨0⟩)))] .normal)] := rfl
