# JavaScript reference semantics

A deep embedding of a subset of JavaScript in Lean: the strict-mode semantics of ECMAScript modules as ECMA-262 (2025) defines it, which is what a TypeScript module means once its types are erased. It is a definitional interpreter that consumes fuel on every step. Where it does not model something it aborts with `unsupported`, which never stands for a JavaScript result: a program in the covered subset either gets exactly the result a conforming engine gives, runs out of fuel, or aborts.

| module | what |
| --- | --- |
| `JS/Syntax.lean` | the AST, the contract with frontends |
| `JS/Number*`, `JS/String*` | binary64 Numbers by bit pattern with exact rational operations; UTF-16 strings |
| `JS/Value.lean`, `JS/Object.lean` | values, objects with data and accessor properties, environment records, the state and the evaluation monad; the internal methods of ordinary and exotic objects |
| `JS/Operations.lean`, `JS/Iterator.lean` | type conversion, comparison and the operators; the iterator protocol |
| `JS/Interp.lean` | evaluation of expressions, statements, functions, classes and modules; the small-step machine for the bodies of generators, async functions and modules with top-level `await`, which suspend |
| `JS/Builtins/`, `JS/Realm.lean` | the built-in objects, among them promises and their jobs, and the initial realm; properties of the specification that are not modelled are marked, so that looking them up aborts |
| `JS/Host.lean` | the host-defined globals, as specifications separate from ECMA-262: `console.log` and its output trace, `setTimeout` and `clearTimeout` |
| `JS/Run.lean`, `JSRun.lean` | running a module's export and the host's event loop (the job queue, then the timers), and `jsrun`, the executable the differential tests use |
| `JS/Json.lean`, `JS/Import.lean` | decoding the frontend's JSON AST, and `import_js "file.ts"`, which defines `<stem>.module : JS.Module` |
| `JS/Logic/` | the program logic for proofs about programs: weakest preconditions and total correctness; specifications of the object operations, dense arrays, `push`, `slice`, `Math.floor` and the iterator protocol over arrays; rules for expressions, statements, calls, function bodies (`Frame`) and modules; that the initial realm is a well-formed world; fuel stability, and the admissibility of built-ins |
| `JS/Types/` | the typing layer for TypeScript's annotations: types, the typing judgment, a checker proved sound against it, value and store typing, and type safety: every module the checker accepts evaluates from the initial realm, for any fuel, without reaching an unmodelled case, to exports of their types (`moduleSafety`), and calls of typed function values, from typed states whose closures run code of the fragment such as those a module's evaluation leaves, complete as their types say (`fragment_callSafety`) |

The semantics is validated three ways, from `typescript/parse/` after `lake build` here: `node difftest.mjs ../semantics/test/programs/<suite>` runs the corpus programs in Node and through `jsrun` and compares their results; `test/test262/` runs the official conformance suite (see its README); and `test/number/`, `test/string/` check the Number and String modules against hardware floating point and Node.
