# Frontend project support: measured first blockers

Baseline: `c7fbf1e13933c1b5c496464a35240eaf9fa9216b`. After: the pipeline and project-configuration hashes in [run.json](run.json). Both runs contain the same 1107 exported callables from the same three pinned corpora. Counts use each callable's dependency probe and its first failure in frontend → typedFrontend → typechecker → generator → verify order. A moved blocker exposes a later unsupported feature; it does not imply verification succeeded.

The after run discovers project tsconfigs and installs scure-base's locked configuration dependency. The baseline used standalone compiler settings without corpus packages. The inputs and installed configurations are recorded by the after run; compiler errors are not suppressed.

| First-blocker category | Before | After |
| --- | --- | --- |
| Strict TypeScript/compiler environment | 538 | 23 |
| Type features and typing restrictions | 115 | 333 |
| Classes and object invariants | 83 | 144 |
| Rejected source syntax | 83 | 267 |
| Built-ins and method contracts | 80 | 135 |
| Imports and re-exports | 75 | 99 |
| Declaration forms and explicit signatures | 69 | 1 |
| Map and Set | 26 | 35 |
| Bounds, narrowing and safe typing | 24 | 27 |
| Generics and constraints | 9 | 5 |
| Numeric operators and binary64 obligations | 4 | 2 |
| Typed arrays and byte codecs | 1 | 3 |
| All stages accepted | 0 | 4 |
| Mutation, ownership and effects | 0 | 25 |
| Generated Lean proof obligations | 0 | 4 |

## Most frequent first diagnostics

| Stage | First diagnostic | Before | After |
| --- | --- | --- | --- |
| frontend | An import path can only end with a '.ts' extension when 'allowImportingTsExtensions' is enabled. | 512 | 0 |
| frontend | unsupported expression RegularExpressionLiteral | 10 | 214 |
| typedFrontend | 'any' is unsupported in typed code | 50 | 181 |
| typechecker | an import or re-export | 0 | 99 |
| frontend | unsupported statement ImportDeclaration | 75 | 0 |
| typedFrontend | classes are unsupported in typed code | 17 | 72 |
| frontend | unsupported modifier declare | 60 | 0 |
| frontend | unsupported modifier abstract | 58 | 0 |
| typedFrontend | type assertions ('as') are unsupported in typed code | 18 | 53 |
| frontend | a function must have a body | 48 | 0 |
| frontend | assignment-style class field initialization is unsupported | 0 | 47 |
| typedFrontend | conditional types are unsupported in typed code | 0 | 42 |
| frontend | unsupported modifier public | 8 | 25 |
| generator | verification requires named function declarations, imports, interfaces and type aliases | 0 | 25 |
| typedFrontend | type 'Iterator<T, any, any>' from the standard library is unsupported in typed code | 12 | 25 |
| typedFrontend | type predicates are unsupported in typed code | 24 | 0 |
| generator | verification requires named, typed function declarations | 21 | 0 |
| typedFrontend | type 'ArrayLike<T>' from the standard library is unsupported in typed code | 2 | 20 |
| frontend | private names are unsupported | 5 | 17 |
| typechecker | cannot find name 'Number' | 16 | 0 |
| typechecker | type '(this: unknown, number) => number' has no method 'isInteger' | 0 | 16 |
| frontend | unsupported statement ForInStatement | 0 | 15 |
| generator | verification supports numbers, Booleans, strings, records and arrays of these | 0 | 15 |
| frontend | Cannot find module './map' or its corresponding type declarations. | 0 | 14 |
| frontend | Cannot find module './map'. Did you mean to set the 'moduleResolution' option to 'nodenext', or to add aliases to the 'paths' option? | 14 | 0 |

`Number` and `Boolean` have sound callable types in the initial context. Static `Number` properties remain rejected because callable objects with fields are outside the type encoding. Classes, runtime imports, unchecked assertions and the remaining type features continue to block later stages. The positive-control test separately checks a real `verify_ts` link.
