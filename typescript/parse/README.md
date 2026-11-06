# JavaScript syntax frontend

This Node 26 package translates JavaScript and TypeScript modules into the deep embedding in [`JS/Syntax.lean`](../semantics/JS/Syntax.lean). TypeScript 5.9.3 is pinned in the lockfile. Install with `npm ci` in this directory; build the Lean package with `lake build` in `../semantics` (Lean 4.35.0, no Mathlib).

```sh
node ts2ast.ts ../semantics/test/programs/bool_true.js > /tmp/main.json
../semantics/.lake/build/bin/jsrun /tmp/main.json main 10000
node difftest.mjs ../semantics/test/programs
npm run check
npm test
cd ../semantics
lake env lean test/Json.lean
lake env lean test/Import.lean
node ../parse/ts2ast.ts --typed ../examples/sorting/sort.ts > /tmp/sort.json
.lake/build/bin/jstypecheck /tmp/sort.json
lake env lean test/types/Import.lean
node test/types/run.mjs
```

`ts2ast.ts FILE.ts|FILE.js` writes one JSON module to stdout. Diagnostics go to stderr as `file:line:column: message`, with a nonzero exit status. `.ts` inputs are checked with TypeScript's strict mode, ESNext target and module mode, standard library types, and no ambient type packages; type errors stop translation. `.js` inputs get syntax and ECMAScript module early-error checks, without type checking. Both inputs are ECMAScript modules in strict mode, including files with no explicit exports. The translator erases interfaces, type aliases, annotations, generics, assertions, non-null assertions, `satisfies`, TypeScript `this` parameters, access modifiers, `readonly`, `override`, optional and definite-assignment field markers, and `implements` clauses.

`jsrun AST.json EXPORT FUEL` decodes a module, evaluates it, calls the named export with no arguments and runs the host's event loop (`JS.Host`): the job queue, then the timers of `setTimeout`. A module with top-level `await` is evaluated before the call, as Node imports it. Its stdout is exactly `Outcome.serializeRun`: one line `log:` plus the serialized string per `console.log` call, then the outcome. When the export returns a promise, the outcome is its fulfillment value, `throw:` and its rejection reason, or `pending` if it never settles; an exception thrown by a timer callback ends the run and is the outcome. Malformed JSON, a malformed AST, or an invalid invocation goes to stderr and exits nonzero. `difftest.mjs DIR` processes the directory's `.js` and `.ts` files in name order using their `main` exports, 10000 fuel and a sixty-second timeout per subprocess. It prints each pass, each difference with Node and Lean outputs, frontend/semantics unsupported cases, out-of-fuel cases, and totals. A difference or subprocess failure exits nonzero. Out-of-fuel and unsupported cases skip execution in Node, so an infinite program can be reported without hanging the harness. Temporary AST files are removed when the harness exits.

The Node runner erases `.ts` types with TypeScript before importing the resulting module; `.js` source is imported as an ECMAScript module independently of the surrounding package type. It calls `main` with `this = undefined` and no arguments, catches exceptions from module initialization and the call, awaits a promise result, records each `console.log` call's `util.format` output, ignores unhandled rejections, and prints the trace and the outcome when the event loop is empty (`pending` for a promise that never settles), or at the first uncaught exception, with `throw:` followed by the thrown value's serialization. `serialize.mjs` exports `serialize(value)` and `serializeString(value)`. Values use `u`, `null`, booleans, `n:` plus binary64 bits (`n:nan` for NaN), UTF-16 hexadecimal strings, `symbol:` plus the serialization of a symbol's description (`u` when it has none), arrays with empty fields for holes, `function`, `error:` plus the serialization of an error's `name` (the messages of errors an engine throws are implementation-defined), and enumerable own String-keyed object properties in ECMAScript property-key order. Objects at depth zero are `…`; the initial depth is eight, including for functions and errors. Accessor properties serialize as `accessor` without invoking a getter.

`jsrun AST.json --module FUEL` evaluates the module body without calling an export, runs the event loop and emits a JSON record. Its `status` is `completed`, `threw`, `pending`, `unsupported`, or `out-of-fuel`; `threw` includes the serialized `value` and the thrown object's constructor name as `errorType` (or `null`), `unsupported` includes a `reason`, and the other statuses include the `output` trace as a list of strings. A module with top-level `await` completes, throws or stays pending as its evaluation's promise settles. The [test262 runner](../semantics/test/test262/README.md) uses this mode for tests whose assertions execute at module initialization.

## JSON encoding

A module is exactly `{"body": [Stmt, ...], "exports": [[exportedName, localName], ...]}`. Each inductive constructor is exactly `{"tag": "constructorName", "args": [argument, ...]}`, including zero-argument constructors and operators. Constructor names match Lean, without identifier quotation marks. The surrounding type determines the constructor: `Expr.array` and `Pattern.array`, for example, have different arguments. There are no extra fields.

Lists are JSON arrays, pairs are arrays of exactly two elements, and `Option α` is `null` for `none` or the encoding of `α` for `some`. A Lean `String` is a JSON string. A `JSString` is an array of integers from 0 through 65535, preserving lone surrogates. A `Number` is exactly sixteen lowercase hexadecimal digits, most significant first, encoding its binary64 bits. `DataView.setFloat64` evaluates the JavaScript number before its bits are extracted; numeric separators and bases follow the engine's literal value. A negative literal is a unary negation of its positive literal, so `-0` has the positive zero literal under `Expr.unary neg`.

For example, `export function main() { return true; }` is:

```json
{
  "body": [{"tag":"funDecl","args":["main",{"tag":"mk","args":["main",[],null,[{"tag":"return","args":[{"tag":"bool","args":[true]}]}],{"tag":"normal","args":[]}]}]}],
  "exports": [["main","main"]]
}
```

The tables give each constructor's `args` in order. `?T` means `Option T`, `[T]` means `List T`, `(A, B)` means a pair, `Name` means Lean `String`, and `Units` means `JSString`.

| Type | Tag | Arguments |
| --- | --- | --- |
| `Expr` | `num` | `Number` |
| `Expr` | `str` | `Units` |
| `Expr` | `bool` | `Bool` |
| `Expr` | `null`, `undefined`, `this` | none |
| `Expr` | `template` | `[Units], [Expr]` (one more cooked string than substitutions) |
| `Expr` | `ident` | `Name` |
| `Expr` | `array` | `[ArrayElem]` |
| `Expr` | `object` | `[PropDef]` |
| `Expr` | `function` | `Function` |
| `Expr` | `unary` | `UnaryOp, Expr` |
| `Expr` | `binary` | `BinaryOp, Expr, Expr` |
| `Expr` | `logical` | `LogicalOp, Expr, Expr` |
| `Expr` | `cond` | `Expr, Expr, Expr` |
| `Expr` | `assign` | `?BinaryOp, Expr, Expr` (operator, target, value) |
| `Expr` | `update` | `Bool, Bool, Expr` (increment, prefix, target) |
| `Expr` | `member` | `Expr, Name` |
| `Expr` | `index` | `Expr, Expr` |
| `Expr` | `call`, `new` | `Expr, [ArrayElem]` |
| `Expr` | `seq` | `Expr, Expr` |
| `Expr` | `class` | `?Name, Class` (binding name, class) |
| `Expr` | `superMember` | `Name` |
| `Expr` | `superIndex` | `Expr` |
| `Expr` | `superCall` | `[ArrayElem]` |
| `Expr` | `optionalChain` | `Expr, [ChainLink]` (base, links; the first follows `?.`) |
| `Expr` | `yield` | `?Expr` |
| `Expr` | `yieldStar`, `await` | `Expr` |
| `ChainLink` | `member` | `Name` |
| `ChainLink` | `index` | `Expr` |
| `ChainLink` | `call` | `[ArrayElem]` |
| `ArrayElem` | `expr`, `spread` | `Expr` |
| `ArrayElem` | `hole` | none |
| `PropDef` | `init` | `PropName, Expr` |
| `PropDef` | `spread` | `Expr` |
| `PropDef` | `method` | `MethodKind, PropName, Function` |
| `Class` | `mk` | `?Expr, ?Function, [ClassElem]` (heritage, constructor, other elements) |
| `ClassElem` | `method` | `Bool, MethodKind, PropName, Function` (static, kind, key, function) |
| `ClassElem` | `field` | `Bool, PropName, ?Expr` (static, key, initializer) |
| `PropName` | `lit` | `Units` |
| `PropName` | `computed` | `Expr` |
| `Pattern` | `ident` | `Name` |
| `Pattern` | `array` | `[?Pattern], ?Pattern` (elements with holes, rest) |
| `Pattern` | `object` | `[(PropName, Pattern)], ?Name` (properties, rest identifier) |
| `Pattern` | `default` | `Pattern, Expr` |
| `Function` | `mk` | `?Name, [Pattern], ?Pattern, [Stmt], FunctionKind` (name, parameters, rest, body, kind) |
| `Stmt` | `expr` | `Expr` |
| `Stmt` | `decl` | `DeclKind, [(Pattern, ?Expr)]` |
| `Stmt` | `funDecl` | `Name, Function` |
| `Stmt` | `classDecl` | `Name, Class` |
| `Stmt` | `block` | `[Stmt]` |
| `Stmt` | `empty` | none |
| `Stmt` | `if` | `Expr, Stmt, ?Stmt` |
| `Stmt` | `while` | `Expr, Stmt` |
| `Stmt` | `doWhile` | `Stmt, Expr` |
| `Stmt` | `for` | `?ForInit, ?Expr, ?Expr, Stmt` |
| `Stmt` | `forOf` | `?DeclKind, Pattern, Expr, Stmt` |
| `Stmt` | `return` | `?Expr` |
| `Stmt` | `break`, `continue` | `?Name` |
| `Stmt` | `throw` | `Expr` |
| `Stmt` | `try` | `[Stmt], ?(?Pattern, [Stmt]), ?[Stmt]` (block, catch, finally) |
| `Stmt` | `labeled` | `Name, Stmt` |
| `Stmt` | `switch` | `Expr, [(?Expr, [Stmt])]` (`null` test is the default clause) |
| `ForInit` | `decl` | `DeclKind, [(Pattern, ?Expr)]` |
| `ForInit` | `expr` | `Expr` |

| Operator type | Zero-argument tags |
| --- | --- |
| `UnaryOp` | `neg`, `plus`, `not`, `bitNot`, `typeof`, `void` |
| `BinaryOp` | `add`, `sub`, `mul`, `div`, `rem`, `exp`, `lt`, `gt`, `le`, `ge`, `strictEq`, `strictNe`, `looseEq`, `looseNe`, `bitAnd`, `bitOr`, `bitXor`, `shl`, `sar`, `shr`, `instanceof`, `in` |
| `LogicalOp` | `and`, `or`, `nullish` |
| `DeclKind` | `var`, `let`, `const` |
| `FunctionKind` | `normal`, `arrow`, `method`, `classConstructor`, `generator`, `generatorMethod`, `async`, `asyncArrow`, `asyncMethod` |
| `MethodKind` | `method`, `get`, `set` |

`JS.Module.ofJson` validates fields, constructor names, arities, scalar types, pairs, code-unit bounds and number encodings. Errors identify the JSON path, for example `$.body[0].args[1].args[3][0]: return: expected 1 arguments, got 0`. It decodes syntax rather than performing JavaScript's static semantics on hand-authored ASTs.

## Supported source

The translator covers every constructor and operator in `JS.Syntax`: literals; cooked templates; arrays, holes and spread; object properties, methods, shorthand, spread and computed keys; functions and arrows; classes with constructors, public instance and static fields, methods, getters and setters, heritage and class expressions; object accessors; calls, constructors, `this` and `super`; optional chains; unary, binary and short-circuiting operators; conditional and comma expressions; assignment, nested destructuring assignment with defaults and rest, and compound assignment; prefix and postfix updates; all declaration kinds; nested binding patterns with holes, defaults and rest; blocks, conditionals and loops; `for-of` declarations and assignment to binding names/patterns; return, break, continue, throw, labels on loops and other statements, switch, catch with or without a binding, and finally; generator declarations, expressions and methods with `yield` and `yield*`; async function declarations, expressions, arrows and methods with `await`; and `await` at the top level of a module. Arrows with expression bodies become `[return expression]`. Unshadowed `undefined` reads become `Expr.undefined`; shadowed reads and assignment targets remain `Expr.ident`.

Exports include named class, function and variable declarations and local export lists with renaming. `export const {a, b: c} = ...` exports the bound names. The JSON export pair is `[externalName, localName]`.

Async generators, `for await`, `eval`, `delete`, regular expressions, imports and re-exports, default exports, `for-in`, logical assignment, property targets in `for-of`, BigInt, tagged templates, `new.target`, JSX, debugger/with statements, ambient declarations, enums, namespaces and resource-management declarations are rejected. Classes reject private names (`#x`), static blocks, decorators, `accessor` fields, constructor parameter properties, `declare` fields, abstract members and index signatures. TypeScript `private` and `protected` modifiers erase; they do not introduce JavaScript private names. Any remaining unknown statement or expression is rejected at its source position.

Class constructors have no function binding name and kind `classConstructor`; class and object methods, getters and setters have no function binding name and kind `method`, or `generatorMethod` and `asyncMethod` for generator and async methods. Function declarations and expressions have kind `generator` or `async` when they are generators or async functions, and async arrows kind `asyncArrow`. A class without an explicit constructor has a `null` constructor. Other elements retain source order. Computed keys and heritage inherit the enclosing `super` context; `super` properties require a method, accessor, constructor or field initializer, and `super()` requires a derived constructor. Arrows inherit that context, while ordinary nested functions do not.

Optional chains group ordinary accesses and calls after each `?.` into one `Expr.optionalChain`; another `?.` nests a chain, and parentheses end the chain. Thus `a?.b.c()` has base `a` and links `member b`, `member c`, `call []`, while `a?.b?.()` has an optional-call chain whose base is the optional-member chain. TypeScript non-null assertions erase without ending a chain.

Destructuring assignment uses array and object literal targets of `Expr.assign none`, following its docstring in `JS/Syntax.lean`. Array elements wrap targets in `ArrayElem.expr`, elisions use `hole`, and rest uses `spread`; object entries use `PropDef.init`, including shorthand names. Defaults use nested `Expr.assign none` nodes. Assignment targets preserve identifiers such as `undefined` and may include properties and `super` properties; object rest requires a simple target. Binding declarations and `for-of` binding targets use `Pattern` instead.

## Lean imports and tests

```lean
import JS.Import

import_js "programs/bool_true.js"

example : bool_true.module.exports = [("main", "main")] := by decide
example : bool_true.module.body =
    [.funDecl "main" (.mk (some "main") [] none [.return (some (.bool true))] .normal)] := rfl
```

The path is relative to the Lean source file. The declaration is `<stem>.module` in the current Lean namespace; stems containing punctuation can be referenced with Lean's `«quoted identifiers»`. Frontend, decoding and process errors point to the command's string literal. `JS.ToExpr` instances construct closed constructor applications, so the definition unfolds directly in proofs. The frontend's absolute path is embedded when `JS.Import` is compiled; rebuild the Lean package after moving the checkout.

`test/Import.lean` checks imports and definitional equalities. `test/Json.lean` checks valid and malformed JSON. `npm test` checks literal fidelity, source rejection, strict type checking, serialization, exception handling and out-of-fuel reporting; it also translates every root and class corpus module and passes it to `jsrun` with zero fuel to validate the complete frontend/decoder interface independently of evaluation. The corpus in `../semantics/test/programs` contains small modules covering every AST constructor and operator. Its `classes/`, `builtins/`, `builtins-primitive/`, `descriptors/`, `iterators/`, `generators/` and `async/` directories have separate differential suites for classes, accessors, optional chains, destructuring assignment, standard-library operations, property descriptors, symbols, the iterator protocol, Map and Set, generators, and promises, async functions, jobs, timers and `console.log`.

## Typed modules

`ts2ast.ts --typed FILE.ts` writes a typed module for the [typing layer](../semantics/JS/Types/Judgment.lean): `{"file": path, "module": Module, "types": [[Path, Ty], ...], "typeArgs": [[Path, [Ty, ...]], ...], "positions": [[Path, [line, column]], ...]}`. A `Path` is an array of naturals locating a node in the module's encoding: the index into `$.body`, then each constructor argument, list element and pair component on the way to the node (`Option` adds no step). The untyped encoding of the module is unchanged. `types` gives the declared type TypeScript assigns to every function node (`mk`: its signature), every name bound by a declaration, parameter, `for-of` head or `catch` clause (its `Pattern.ident` node), and every array and object literal; `typeArgs` gives the inferred or explicit type arguments of calls to generic functions; `positions` gives the source position of every node, for messages.

Types use the constructor encoding of `JS.Types.Ty`: `never`, `unknown`, `undefined`, `null`, `boolean`, `number`, `string`, `lit` of a `Lit` (`bool`, `num` with a binary64 `Number`, `str` with code units), `union [Ty]`, `array Ty Bool` and `tuple [Ty] Bool` (the flag is readonly), `object [[name, [FieldMode, Ty]]]` with `FieldMode` `mk readonly optional`, `fn [tparam] receiver [param] ?restElement result`, and `var name`. `void` becomes `undefined`; an optional or defaulted parameter's type includes `undefined`; the type of an optional property excludes the `undefined` of its absence. A function without a `this` parameter has receiver `unknown`.

Typed mode rejects, with the source position, TypeScript types outside these: `any`, the `object` type, type assertions, non-null assertions, conditional, mapped, indexed access, `keyof`, `typeof` and template literal types, `infer`, type predicates, intersections other than of object types, index signatures, construct and overloaded call signatures, accessor properties, constrained type parameters, the `this` type, optional and rest tuple elements, classes, standard library types other than arrays (such as `Map` or `Date`), and recursive types. `jstypecheck TYPED.json` (in `../semantics`) checks a typed module and prints each export with its type, or the first type error as `file:line:column: message` with exit status 1. `import_typed_js "FILE.ts"` (in `JS.Types.Import`) defines `<stem>.typedModule`. `test/types/run.mjs` in `../semantics` checks that the programs in `test/types/accept` and the sorting examples are accepted, and that each program in `test/types/reject`, which TypeScript accepts, is rejected with the message on its first line.

## Generating verified shallow models

`node verify.ts FILE.ts` writes a Lean file for the module's shallow models, declaration facts, environment predicate, module evaluation theorem, function link theorems, `_call` corollaries and module `_initial` corollary. Import `JS.Verify` and use `verify_ts "FILE.ts"` to generate and elaborate these commands directly; paths are relative to the Lean file. Lean checks the emitted proofs against the independently imported deep AST. The generator is outside the trusted base. `verify_ts` requires Node and this package's dependencies.

Functions have explicit `number`, `boolean` or `number[]` parameters and results. Array elements and numeric parameters are binary64 `JS.Number`, so NaN, infinities, signed zero and rounding keep their JavaScript meanings. Lengths, nonnegative integer literals and local counters become `Nat`; the link proof must establish the exactness and nonnegativity conditions for their arithmetic. Supported expressions include comparisons, boolean conjunction and disjunction, `+`, `-`, indexing, length, spread, conditional expressions, `slice`, module function calls and `Math.floor(n / 2)`. Statements include initialized `const`/`let`, identifier parameters, `[head, ...tail]` declarations, early returns, conditionals, `push` on fresh local arrays and natural counter updates. Names must be distinct within a function. Mutual recursion, assignment expressions and declarations inside nested blocks are rejected.

Recursive models use the sum of the array arguments' sizes as their measure. A function can contain one loop, with one fresh array accumulator and natural counters guarded by `i < array.length`, or a conjunction of these bounds. Its helper takes the variables the loop reads and writes and measures the sum of `array.size - i`. The generated simulation invariant relates the live bindings and dense accumulator to that helper, carries the counter and accumulator bounds, and equates the helper's result to its result at loop entry. Lean proves termination, invariant initialization and preservation, indexing bounds, capacity bounds and the helper's unfolding equations. This requires an empty initial accumulator and zero initial counters; loops with different invariants are rejected when their obligations fail.

For array-returning functions, the generator tries an affine size equation: the sum of the input array lengths plus the number of elements in an initial literal base case. It proves this equation by functional induction; for loops it also proves conservation of accumulator size plus remaining counter distances. A program whose size is outside that form needs a richer size analysis. When a result may exceed the JavaScript array length limit, the generated theorem has an explicit capacity precondition. Returning an input in the first guard preserves that object's identity; other array results must be fresh. Unsupported syntax is reported at its TypeScript location. Failed Lean obligations include the function or loop location, with expression locations for arithmetic and indexing failures. No incomplete proof is accepted.

Run `npm run check` and `npm test` for the frontend checks. After building `JS.Verify` in `../semantics`, `npm run test:verify` checks source diagnostics and verifies that Lean rejects out-of-bounds indexing, nondecreasing recursion, natural subtraction underflow and integer overflow. `lake build` in `../examples` checks both generated sorts, eight further modules and their hand-written functional properties.
