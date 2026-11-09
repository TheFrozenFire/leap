# Survey summary

The pinned corpora contain 1107 exported callables. Counts below measure callable dependency probes; typing and generation run independently. [Coverage](coverage.md) explains the inventory and [run.json](run.json) records provenance.

| Stage | Accepted callables |
| --- | --- |
| frontend | 745 |
| typedFrontend | 227 |
| typechecker | 58 |
| generator | 11 |
| verify | 7 |

## Ranked first blockers per stage

The five most frequent first diagnostics are ranked per stage. Each callable contributes its first diagnostic at that stage, including independent generator failures after a typing rejection. Unreached stages contribute no diagnostic.

### frontend

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 214 | unsupported expression RegularExpressionLiteral |
| 2 | 47 | assignment-style class field initialization is unsupported |
| 3 | 25 | unsupported modifier public |
| 4 | 17 | private names are unsupported |
| 5 | 15 | unsupported statement ForInStatement |

### typedFrontend

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 202 | 'any' is unsupported in typed code |
| 2 | 72 | classes are unsupported in typed code |
| 3 | 53 | type assertions ('as') are unsupported in typed code |
| 4 | 42 | conditional types are unsupported in typed code |
| 5 | 25 | type 'Iterator<T, any, any>' from the standard library is unsupported in typed code |

### typechecker

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 28 | type 'string' has no method 'replaceAll' |
| 2 | 19 | type '(this: unknown, number) => number' has no method 'isInteger' |
| 3 | 13 | 'new' is unsupported in typed code |
| 4 | 12 | loose equality is unsupported in typed code; use === or !== |
| 5 | 6 | type 'readonly T[]' has no method 'filter' |

### generator

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 306 | verification supports numbers, Booleans, strings, records, pairs of primitives, arrays of these and arrays of arrays |
| 2 | 188 | verification requires named function declarations, classes, imports, interfaces and type aliases |
| 3 | 64 | generic classes are unsupported |
| 4 | 42 | records have fixed fields |
| 5 | 37 | unsupported expression CallExpression |

### verify

| Rank | Callables | First diagnostic |
| --- | --- | --- |
| 1 | 4 | expected '[', '{', '\|', '⦃' or term |
