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

`ts2ast.ts FILE.ts|FILE.js` writes the JSON program of the module graph rooted at the file to stdout: the file and the modules it evaluates, transitively. Diagnostics go to stderr as `file:line:column: message`, with a nonzero exit status. For `.ts` inputs, the frontend discovers `tsconfig.json` from the source file's directory upward, or uses `--project PATH/tsconfig.json`. It resolves `extends`, `paths`, `moduleResolution`, `lib` and ambient types through TypeScript and checks the file and its imported dependencies with the project's compiler options; diagnostics stop translation. Only emission is disabled. Without a project, checking uses strict mode, ESNext target and module mode, `Bundler` module resolution with `.ts` extensions and JavaScript imports, standard library types and no ambient type packages. The project's module resolution resolves the graph's specifiers, which must name `.ts` or `.js` modules of the program, not declaration files or packages. Project discovery also applies to typed translation, `import_js`, `import_typed_js` and `verify_ts`; both Node entry points accept `--project`. `.js` inputs get syntax and ECMAScript module early-error checks, without type checking; their relative specifiers name the module's file exactly. Both inputs are ECMAScript modules in strict mode, including files with no explicit exports. The translator erases interfaces, type aliases, annotations, generics, assertions, non-null assertions, `satisfies`, TypeScript `this` parameters, access modifiers, `readonly`, `override`, optional and definite-assignment field markers, and `implements` clauses. Ambient `declare` declarations, abstract members, overload signatures, class index signatures and explicit type-only imports and exports erase; abstract classes become ordinary classes. Local export lists omit types and overload signatures do not duplicate exports. An import or export declaration or specifier is in the program exactly when TypeScript emits it as ECMAScript module syntax: with `verbatimModuleSyntax` that is every one not marked `type`, without it TypeScript also erases imports that are used only as types or not at all, and the modules they name are then not evaluated.

`jsrun AST.json EXPORT FUEL` decodes a program, links and evaluates its module graph, calls the named export of the entry module with no arguments and runs the host's event loop (`JS.Host`): the job queue, then the timers of `setTimeout`. A graph with top-level `await` is evaluated before the call, as Node imports it. Its stdout is exactly `Outcome.serializeRun`: one line `log:` plus the serialized string per `console.log` call, then the outcome. When the export returns a promise, the outcome is its fulfillment value, `throw:` and its rejection reason, or `pending` if it never settles; an exception thrown by a timer callback ends the run and is the outcome. Malformed JSON, a malformed AST, or an invalid invocation goes to stderr and exits nonzero. `difftest.mjs DIR` processes the directory's `.js` and `.ts` files in name order using their `main` exports, as entry modules whose imports may live in subdirectories, 10000 fuel and a sixty-second timeout per subprocess. It prints each pass, each difference with Node and Lean outputs, frontend/semantics unsupported cases, out-of-fuel cases, and totals. A difference or subprocess failure exits nonzero. Out-of-fuel and unsupported cases skip execution in Node, so an infinite program can be reported without hanging the harness. Temporary AST files are removed when the harness exits.

The Node runner erases `.ts` types with TypeScript, as the frontend does without a project, before importing the resulting module; `.js` source is imported as an ECMAScript module independently of the surrounding package type, through module hooks that apply to the imported modules too and map a `.js` specifier in a `.ts` module to the `.ts` file of the same stem when there is no `.js` file. It calls `main` with `this = undefined` and no arguments, catches exceptions from module initialization and the call, awaits a promise result, records each `console.log` call's `util.format` output, ignores unhandled rejections, and prints the trace and the outcome when the event loop is empty (`pending` for a promise that never settles), or at the first uncaught exception, with `throw:` followed by the thrown value's serialization. `serialize.mjs` exports `serialize(value)` and `serializeString(value)`. Values use `u`, `null`, booleans, `n:` plus binary64 bits (`n:nan` for NaN), UTF-16 hexadecimal strings, `symbol:` plus the serialization of a symbol's description (`u` when it has none), arrays with empty fields for holes, `function`, `error:` plus the serialization of an error's `name` (the messages of errors an engine throws are implementation-defined), and enumerable own String-keyed object properties in ECMAScript property-key order. Objects at depth zero are `…`; the initial depth is eight, including for functions and errors. Accessor properties serialize as `accessor` without invoking a getter.

`jsrun AST.json --module FUEL` evaluates the program without calling an export, runs the event loop and emits a JSON record. Its `status` is `completed`, `threw`, `pending`, `unsupported`, or `out-of-fuel`; `threw` includes the serialized `value` and the thrown object's constructor name as `errorType` (or `null`), `unsupported` includes a `reason`, and the other statuses include the `output` trace as a list of strings. A graph with top-level `await` completes, throws or stays pending as the entry's evaluation promise settles. The [test262 runner](../semantics/test/test262/README.md) uses this mode for tests whose assertions execute at module initialization.

## JSON encoding

A program is exactly `{"modules": [{"file": Name, "module": Module, "resolved": [[specifier, index], ...]}, ...]}`, entry module first. `file` is the module's path relative to the entry's directory, and `resolved` maps each of the module's requests to the index of its module in `modules`. A module is exactly `{"body": [Stmt, ...], "requests": [specifier, ...], "imports": [ImportEntry, ...], "exports": [[exportedName, localName], ...], "indirectExports": [IndirectExport, ...], "starExports": [specifier, ...]}`, the import and export entries of ParseModule (ECMA-262 §16.2.1.7.1): `requests` lists each specifier once, in source order; an `ImportEntry` is `{"moduleRequest": specifier, "importName": ImportName, "localName": Name}` and an `IndirectExport` is `{"exportName": Name, "moduleRequest": specifier, "importName": ?ImportName}`, with `ImportName` either `{"tag":"name","args":[Name]}` or `{"tag":"namespaceObject","args":[]}`. The local name of a default export that is not a named declaration is `default`. Each inductive constructor is exactly `{"tag": "constructorName", "args": [argument, ...]}`, including zero-argument constructors and operators. Constructor names match Lean, without identifier quotation marks. The surrounding type determines the constructor: `Expr.array` and `Pattern.array`, for example, have different arguments. There are no extra fields.

Lists are JSON arrays, pairs are arrays of exactly two elements, and `Option α` is `null` for `none` or the encoding of `α` for `some`. A Lean `String` is a JSON string. A `JSString` is an array of integers from 0 through 65535, preserving lone surrogates. A `Number` is exactly sixteen lowercase hexadecimal digits, most significant first, encoding its binary64 bits. `DataView.setFloat64` evaluates the JavaScript number before its bits are extracted; numeric separators and bases follow the engine's literal value. A negative literal is a unary negation of its positive literal, so `-0` has the positive zero literal under `Expr.unary neg`.

For example, `export function main() { return true; }` is:

```json
{
  "body": [{"tag":"funDecl","args":["main",{"tag":"mk","args":["main",[],null,[{"tag":"return","args":[{"tag":"bool","args":[true]}]}],{"tag":"normal","args":[]}]}]}],
  "requests": [], "imports": [],
  "exports": [["main","main"]],
  "indirectExports": [], "starExports": []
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

`JS.Program.ofJson` checks that the program has a module and that every request resolves to one; it and `JS.Module.ofJson` validate fields, constructor names, arities, scalar types, pairs, code-unit bounds and number encodings. Errors identify the JSON path, for example `$.body[0].args[1].args[3][0]: return: expected 1 arguments, got 0`. It decodes syntax rather than performing JavaScript's static semantics on hand-authored ASTs.

## Supported source

The translator covers every constructor and operator in `JS.Syntax`: literals; cooked templates; arrays, holes and spread; object properties, methods, shorthand, spread and computed keys; functions and arrows; classes with constructors, public instance and static fields, methods, getters and setters, heritage and class expressions; object accessors; calls, constructors, `this` and `super`; optional chains; unary, binary and short-circuiting operators; conditional and comma expressions; assignment, nested destructuring assignment with defaults and rest, and compound assignment; prefix and postfix updates; all declaration kinds; nested binding patterns with holes, defaults and rest; blocks, conditionals and loops; `for-of` declarations and assignment to binding names/patterns; return, break, continue, throw, labels on loops and other statements, switch, catch with or without a binding, and finally; generator declarations, expressions and methods with `yield` and `yield*`; async function declarations, expressions, arrows and methods with `await`; and `await` at the top level of a module. Arrows with expression bodies become `[return expression]`. Unshadowed `undefined` reads become `Expr.undefined`; shadowed reads and assignment targets remain `Expr.ident`.

Exports include named class, function and variable declarations and local export lists with renaming. `export const {a, b: c} = ...` exports the bound names. The JSON export pair is `[externalName, localName]`. Imports are side-effect, default, named and renamed imports and `import * as ns`; re-exports are `export {x as y} from`, `export * from` and `export * as ns from`; default exports are expressions and anonymous or named function and class declarations.

Async generators, `for await`, `eval`, `delete`, regular expressions, import attributes, `import x = require(...)` and `export =`, `for-in`, logical assignment, property targets in `for-of`, BigInt, tagged templates, `new.target`, JSX, debugger/with statements, enums, runtime namespaces and resource-management declarations are rejected. Classes reject private names (`#x`), static blocks, decorators, `accessor` fields, constructor parameter properties. Enum runtime objects, parameter-property initialization and assignment-style class field initializers or computed field names (`useDefineForClassFields: false`) require runtime lowering and remain rejected. Uninitialized fields erase when the project uses assignment-style fields. TypeScript `private` and `protected` modifiers erase; they do not introduce JavaScript private names. Any remaining unknown statement or expression is rejected at its source position.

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

The path is relative to the Lean source file. The declarations are `<stem>.program`, the file's module graph, and `<stem>.module`, its entry module, in the current Lean namespace; stems containing punctuation can be referenced with Lean's `«quoted identifiers»`. Frontend, decoding and process errors point to the command's string literal. `JS.ToExpr` instances construct closed constructor applications, so the definition unfolds directly in proofs. The frontend's absolute path is embedded when `JS.Import` is compiled; rebuild the Lean package after moving the checkout.

`test/Import.lean` checks imports and definitional equalities. `test/Json.lean` checks valid and malformed JSON. `npm test` checks literal fidelity, source rejection, strict type checking, serialization, exception handling and out-of-fuel reporting; it also translates every root and class corpus module and passes it to `jsrun` with zero fuel to validate the complete frontend/decoder interface independently of evaluation. The corpus in `../semantics/test/programs` contains small modules covering every AST constructor and operator. Its `classes/`, `builtins/`, `builtins-primitive/`, `descriptors/`, `iterators/`, `generators/`, `async/` and `modules/` directories have separate differential suites for classes, accessors, optional chains, destructuring assignment, standard-library operations, property descriptors, symbols, the iterator protocol, Map and Set, generators, and promises, async functions, jobs, timers and `console.log`, and programs of several modules: live bindings, the temporal dead zone, cycles, namespace objects, re-exports with ambiguity, default exports and top-level `await`. Node orders the integer-like keys of a namespace object first, unlike ECMA-262's code-unit order, so the module programs avoid such export names.

## Typed modules

`ts2ast.ts --typed FILE.ts` writes a typed module for the [typing layer](../semantics/JS/Types/Judgment.lean): `{"file": path, "module": Module, "types": [[Path, Ty], ...], "typeArgs": [[Path, [Ty, ...]], ...], "positions": [[Path, [line, column]], ...]}`. A `Path` is an array of naturals locating a node in the module's encoding: the index into `$.body`, then each constructor argument, list element and pair component on the way to the node (`Option` adds no step). The untyped encoding of the module is unchanged. The module is the graph's entry; the typing layer checks modules without imports and re-exports. `types` gives the declared type TypeScript assigns to every function node (`mk`: its signature), every name bound by a declaration, parameter, `for-of` head or `catch` clause (its `Pattern.ident` node), and every array and object literal; `typeArgs` gives the inferred or explicit type arguments of calls to generic functions; `positions` gives the source position of every node, for messages.

Types use the constructor encoding of `JS.Types.Ty`: `never`, `unknown`, `undefined`, `null`, `boolean`, `number`, `string`, `lit` of a `Lit` (`bool`, `num` with a binary64 `Number`, `str` with code units), `union [Ty]`, `array Ty Bool` and `tuple [Ty] Bool` (the flag is readonly), `object [[name, [FieldMode, Ty]]]` with `FieldMode` `mk readonly optional`, `fn [tparam] receiver [param] ?restElement result`, and `var name`. `void` becomes `undefined`; an optional or defaulted parameter's type includes `undefined`; the type of an optional property excludes the `undefined` of its absence. A function without a `this` parameter has receiver `unknown`.

Typed mode rejects, with the source position, TypeScript types outside these: `any`, the `object` type, type assertions, non-null assertions, conditional, mapped, indexed access, `keyof`, `typeof` and template literal types, `infer`, assertion signatures, intersections other than of object types, index signatures, construct and overloaded call signatures, accessor properties, constrained type parameters, the `this` type, optional and rest tuple elements, classes, standard library types other than arrays (such as `Map` or `Date`), and recursive types. A predicate signature `x is T` has result `boolean`; the checker gives no call-site narrowing from a predicate result, so it does not trust the asserted refinement. `satisfies` erases after TypeScript checks it; `any`, `as`, angle-bracket assertions and non-null assertions remain rejected. The initial context includes `Math`, `NaN`, `Infinity`, the numeric call signature of `Number` and `Boolean`. Static `Number` properties remain unsupported: the type encoding has separate function and ordinary-record types and cannot express a callable object with fields. `jstypecheck TYPED.json` (in `../semantics`) checks a typed module and prints each export with its type, or the first type error as `file:line:column: message` with exit status 1. `import_typed_js "FILE.ts"` (in `JS.Types.Import`) defines `<stem>.typedModule`. `test/types/run.mjs` in `../semantics` checks that the programs in `test/types/accept` and the sorting examples are accepted, and that each program in `test/types/reject`, which TypeScript accepts, is rejected with the message on its first line.

## Generating verified shallow models

`node verify.ts FILE.ts` writes a Lean file for the module's shallow models, declaration facts, environment predicate, module evaluation theorem, function link theorems, `_call` corollaries and module `_initial` corollary. Import `JS.Verify` and use `verify_ts "FILE.ts"` to generate and elaborate these commands directly; paths are relative to the Lean file. Lean checks the emitted proofs against the independently imported deep AST. The generator is outside the trusted base. `verify_ts` requires Node and this package's dependencies.

Functions have explicit primitive, primitive-array or flat-record parameters and results. Numeric values use binary64 `JS.Number`; strings use `JS.JSString`, a list of UTF-16 code units that preserves lone surrogates. Lengths, nonnegative integer literals and local counters become `Nat`, with generated proofs of exactness and nonnegativity. Primitive arrays contain numbers, booleans or strings. Interfaces and object type aliases declare mandatory primitive fields; the generator emits Lean structures and exact ordinary-object heap predicates for them. Arrays of records carry a separate array of object references and pointwise shape proofs, allowing repeated references.

Expressions include comparisons, boolean conjunction and disjunction, numeric `+` and `-`, string equality and concatenation, string/number template substitutions, indexing, length, array spread, conditional expressions, array slicing, module calls and `Math.floor(n / 2)`. Strings support UTF-16 indexing, `slice` with one or two numeric arguments, and one-argument `startsWith`, `includes` and `indexOf`. These calls use certified prototype lookup and built-in specifications; search models share the pure UTF-16 search algorithm with the built-ins. String parameters have an explicit length bound of `2^32 - 1`, and indexed reads require an in-bounds proof.

Statements include initialized `const`/`let`, numeric `[head, ...tail]` declarations, early returns, conditionals, scalar assignment and `+=`/`-=`, natural counter updates, and writes to fresh unshared arrays and records. Assignment expressions can occur in declaration initializers and binary operands and preserve JavaScript's evaluation order. Assignment right operands must be pure; effectful short-circuit operands require a branch-state analysis. A record literal has an explicit shape, distinct fixed keys and pure primitive initializers. Its allocation occurs before field evaluation. Creating an identifier alias prevents subsequent writes through the fresh-owner path. Nested record fields, computed object keys, object methods, argument-record writes and declarations inside nested blocks require additional rules.

Recursive models use the sum of array argument sizes as their measure. Strongly connected components become mutual Lean definitions and mutual link theorems; Lean checks every call's decrease. Nondecreasing cycles fail verification. A function can contain one loop with several fresh array accumulators and scalar accumulators. Progress counters are guarded by `i < array.length`, or a conjunction of these bounds. The invariant tracks each live binding, array contents, freshness, pairwise separation, counter bounds, each accumulator size and additional natural counter bounded by the sum of progress counters, and equality with the helper's result at entry. Lean proves termination, invariant initialization and preservation, indexing, capacity and unfolding equations. Other invariants require manual program-logic proofs or an extension of the analysis.

Counter `for` loops use an enclosing counter declaration, a condition and an update; normal completion and `continue` execute the update, while `break` skips it. Unlabelled `break` and `continue` are supported in counter loops. Dense primitive-array `for-of` loops use an enclosing mutable target of the element type and the iterator protocol specifications, with an index-based invariant; their bodies keep the iterable unchanged and support unlabelled `break` and `continue`. A break uses the iterator-close specification. Loop-header declarations, labelled exits and nested loops require further scope/control-flow generation.

For array-returning functions, the generator tries an affine size equation: the sum of input lengths plus the number of elements in an initial literal base case. It proves this equation by functional induction; single-counter loops also get an exit-distance theorem, and accumulator loops get a size-conservation theorem. More complex result sizes require richer size analysis. Capacity preconditions are explicit. Returned input containers retain their identity; other returned containers are fresh. Record-array freshness refers to the container, while the heap representation records its element references and shapes; it does not assert that every reachable record is fresh.

An argument-array effect is supported for a numeric-array `push` followed by return of that argument. Its theorem states the same returned object identity and `Extends (arrayEffect s input modelResult) finalState`: the array has the model's new contents, and every other caller object and environment is preserved. The caller supplies an earlier realm world, its extension to the call state, and the fact that the borrowed cell follows that realm's objects. `Frame.pushEffect` and `Frame.overwrite` provide reusable rules for explicit caller-cell effects. Composing several argument effects, calling effectful module functions and inferring ownership automatically require further effect analysis.

Unsupported syntax and failed obligations carry TypeScript locations. The generator emits complete proofs without `sorry` or `native_decide`; Lean checks them against the independently imported AST.

Functional specifications are contracts: JSDoc tags `@requires`, `@ensures`, `@invariant`, `@decreases` and `@spec` whose expressions are TypeScript ([the tag language and its Lean translation](../examples/README.md#contracts)). [`contracts.ts`](contracts.ts) reads the tags, parses each expression with the TypeScript parser at its position in the module, and type-checks it with `tsc` in a copy of the module, at the start of its function's body or before its loop, against [`spec.d.ts`](spec.d.ts); `node contracts.ts FILE.ts` prints the module and its contracts as JSON. The generator translates each expression with the same shallow translation as the code, extended by the contract vocabulary, and emits per contract the obligations, the generated proofs `ts_auto` tries, and the `_spec` theorems, after the link layer, which then makes the non-`@spec` models irreducible. A loop's reads include the variables its tags mention, so its model takes them as arguments. `@decreases` replaces the measure in the model's `termination_by` and in the link proof's induction or loop rule.

Run `npm run check`, `npm test` and `npm run test:verify` for frontend checks, verification and contract tests. Build `JS.Verify` in `../semantics` first. `lake build` in `../examples` checks the generated examples, both sorts and their contracts.

## Shallow models over explicit state

`node shallow.ts FILE.ts` writes a Lean file with, for every function of the module, a shallow model over an explicit state and a link theorem; `verify_shallow "FILE.ts"` (in `JS.Shallow.Verify`) generates and elaborates it. The library it targets is [`JS.Shallow`](../semantics/JS/Shallow.lean). The models are written for imperative code over numeric arrays: in-place writes, destructuring swaps, nested loops, early returns, `break` and `continue`, and calls between the module's functions, including recursion.

A function's model is one Lean function per TS function. Its state is a structure with a field per variable, named as in the source; a model statement is a function `State → Res State R Unit` whose result is a normal completion, `break`/`continue` with an optional label, `return`, or `stuck`. A model is stuck where it leaves the modelled fragment: an integer outside the safe range, a write outside the array, a read with a key outside `0 ≤ k < 2^32 - 1`, a loop iteration that does not decrease the loop's measure, a recursive call that does not decrease the function's measure. Variables are integers (`Int`, with checked arithmetic) when they are used as array indices, shift operands or loop measures or are only assigned integers; other numbers are `JS.Number`. An array read is a `JS.Number` or `undefined`. `«f» args : Option (R × arrays)` gives the returned value and the final contents of the array parameters the function writes.

Loops are recursive functions over the whole state with a measure, from a `@decreases` JSDoc tag on the loop or derived from a comparison in its condition. A recursive function needs a `@decreases` tag over its integer parameters; its model takes the recursive call as an argument and the wrapper makes the call only when the measure decreases.

The proofs are one term per function body built from simulation lemmas proved once per construct, with explicit scopes and side conditions closed by `decide` or `rfl`. Array parameters are owned by the call: a function writes only arrays that are parameters it writes (directly or by passing them to a function that writes them) and the arrays passed to two parameters must be distinct variables. The link theorem `«f_link»` turns `«f» args = some r` into `«f».Spec`: from a world whose closure environment has the module's functions (`«stem_Env»`), the call returns the encoding of the result and leaves the written arrays with the model's contents, keeping every other cell of the caller.

Supported source: named function declarations with `number`, `boolean` and `number[]` parameters and results `number`, `boolean`, `number | null`, `void` or an array parameter; `let`/`const` declarations of scalars, also several per statement; assignments, compound assignments and `++`/`--` of scalars; indexed writes and two-element destructuring swaps of one array; `if`, blocks, `while` and `for` with a declaration or none; `return`; calls of module functions as statements, declaration initializers, assignment right sides and returned values, also under a conditional; `Math.floor`, `Math.round`, `Math.sqrt` and `Math.max`; arithmetic, comparisons, `===`, `!==`, and `==`/`!=` of array reads and numbers; `>> 1`. Unsupported constructs fail with their source position.
