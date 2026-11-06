# test262 results

Suite: tc39/test262 at `d11543772591a5c24b3229e6195a74c73e56032e`. Semantics: `b181eeebd576386f16e9688b8859160d505437f1`, leanprover/lean4:v4.35.0. Node v26.12.1; Lean fuel 10000; 12 workers; 20s wall time per test; 4 GiB address-space limit per worker and inherited by its children; 256 MiB Node old space.

Each selected positive/runtime-negative test is the official harness and body concatenated as one strict ECMAScript module. These counts describe the subset under module execution; they are not an official test262 conformance score. Frontend rejections and unsupported aborts are separate from JavaScript failures. Node checks every candidate failure using the identical module; an incompatible Node outcome is reported separately.

Early negatives: correctly-rejected: 1780; unsupported-or-module-only: 10; resolution-not-modelled: 22. Only syntax rejections confirmed by Node count as correctly rejected; resolution is not modelled.

| Directory (recursive) | pass | fail | unsupported | frontend-rejected | out-of-fuel | resource-limit | module-incompatible | early-negative | skipped |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| TOTAL | 5627 | 18 | 4000 | 4525 | 3 | 9 | 43 | 1812 | 17231 |
| test | 5627 | 18 | 4000 | 4525 | 3 | 9 | 43 | 1812 | 17231 |
| test/built-ins | 2810 | 16 | 2984 | 2323 | 3 | 9 | 21 | 0 | 1270 |
| test/built-ins/Array | 1434 | 14 | 782 | 386 | 0 | 9 | 5 | 0 | 453 |
| test/built-ins/Array/from | 10 | 0 | 4 | 8 | 0 | 0 | 2 | 0 | 23 |
| test/built-ins/Array/fromAsync | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 95 |
| test/built-ins/Array/isArray | 19 | 0 | 4 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/length | 15 | 0 | 8 | 0 | 0 | 3 | 0 | 0 | 4 |
| test/built-ins/Array/of | 1 | 0 | 8 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/prototype | 1352 | 14 | 755 | 368 | 0 | 3 | 3 | 0 | 317 |
| test/built-ins/Array/prototype/at | 6 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/concat | 10 | 0 | 4 | 6 | 0 | 0 | 0 | 0 | 49 |
| test/built-ins/Array/prototype/copyWithin | 0 | 0 | 28 | 3 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/entries | 0 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/every | 122 | 2 | 60 | 25 | 0 | 0 | 1 | 0 | 8 |
| test/built-ins/Array/prototype/fill | 10 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/filter | 127 | 2 | 63 | 27 | 0 | 0 | 1 | 0 | 22 |
| test/built-ins/Array/prototype/find | 6 | 0 | 3 | 5 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/findIndex | 6 | 0 | 3 | 5 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/findLast | 7 | 0 | 3 | 5 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/findLastIndex | 7 | 0 | 3 | 5 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/flat | 6 | 0 | 5 | 4 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/flatMap | 4 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 13 |
| test/built-ins/Array/prototype/forEach | 103 | 2 | 53 | 23 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/includes | 14 | 0 | 4 | 3 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/indexOf | 124 | 0 | 52 | 17 | 0 | 1 | 0 | 0 | 7 |
| test/built-ins/Array/prototype/join | 14 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/keys | 0 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/lastIndexOf | 121 | 0 | 52 | 18 | 0 | 1 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/map | 108 | 2 | 58 | 26 | 0 | 0 | 0 | 0 | 22 |
| test/built-ins/Array/prototype/pop | 8 | 0 | 9 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/push | 8 | 0 | 10 | 4 | 0 | 1 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/reduce | 123 | 2 | 92 | 35 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/reduceRight | 123 | 2 | 93 | 34 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/reverse | 5 | 0 | 4 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/shift | 6 | 0 | 8 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/slice | 41 | 0 | 8 | 3 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Array/prototype/some | 123 | 2 | 60 | 24 | 0 | 0 | 1 | 0 | 9 |
| test/built-ins/Array/prototype/sort | 24 | 0 | 14 | 8 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/splice | 45 | 0 | 11 | 7 | 0 | 0 | 0 | 0 | 18 |
| test/built-ins/Array/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/Symbol.unscopables | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Array/prototype/toLocaleString | 0 | 0 | 5 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/toReversed | 6 | 0 | 4 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toSorted | 8 | 0 | 4 | 8 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toSpliced | 16 | 0 | 6 | 7 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toString | 5 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/unshift | 6 | 0 | 8 | 7 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/values | 0 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/with | 8 | 0 | 7 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/Symbol.species | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Boolean | 22 | 0 | 13 | 11 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Boolean/prototype | 8 | 0 | 8 | 8 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Boolean/prototype/constructor | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Boolean/prototype/toString | 3 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Boolean/prototype/valueOf | 3 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Error | 22 | 0 | 6 | 18 | 0 | 0 | 0 | 0 | 47 |
| test/built-ins/Error/isError | 0 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Error/prototype | 15 | 0 | 2 | 10 | 0 | 0 | 0 | 0 | 38 |
| test/built-ins/Error/prototype/constructor | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/message | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/name | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/stack | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 35 |
| test/built-ins/Error/prototype/toString | 9 | 0 | 2 | 4 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Function | 54 | 0 | 169 | 121 | 0 | 0 | 2 | 0 | 163 |
| test/built-ins/Function/internals | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Function/internals/Call | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Function/internals/Construct | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Function/length | 0 | 0 | 4 | 9 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype | 49 | 0 | 83 | 106 | 0 | 0 | 0 | 0 | 71 |
| test/built-ins/Function/prototype/apply | 8 | 0 | 18 | 13 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Function/prototype/arguments | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/bind | 14 | 0 | 44 | 32 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/Function/prototype/call | 12 | 0 | 18 | 13 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Function/prototype/caller | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/caller-arguments | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/constructor | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/Symbol.hasInstance | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Function/prototype/toString | 6 | 0 | 0 | 39 | 0 | 0 | 0 | 0 | 35 |
| test/built-ins/isFinite | 5 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/isNaN | 5 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/JSON | 67 | 1 | 19 | 40 | 0 | 0 | 0 | 0 | 39 |
| test/built-ins/JSON/isRawJSON | 0 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/JSON/parse | 37 | 1 | 5 | 21 | 0 | 0 | 0 | 0 | 13 |
| test/built-ins/JSON/rawJSON | 0 | 0 | 5 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/JSON/stringify | 27 | 0 | 7 | 11 | 0 | 0 | 0 | 0 | 22 |
| test/built-ins/Math | 145 | 0 | 21 | 118 | 0 | 0 | 0 | 0 | 43 |
| test/built-ins/Math/abs | 4 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/acos | 4 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/acosh | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/asin | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/asinh | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/atan | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/atan2 | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/atanh | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/cbrt | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/ceil | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/clz32 | 0 | 0 | 6 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/cos | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/cosh | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/E | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/exp | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/expm1 | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/f16round | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Math/floor | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/fround | 0 | 0 | 5 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/hypot | 7 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/imul | 0 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/LN10 | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/LN2 | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/log | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/log10 | 0 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/LOG10E | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/log1p | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/log2 | 0 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/LOG2E | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/max | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/min | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/PI | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/pow | 23 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/random | 0 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/round | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sign | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sin | 4 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sinh | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/sqrt | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/SQRT1_2 | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/SQRT2 | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math/sumPrecise | 0 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Math/tan | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/tanh | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/trunc | 8 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/NativeErrors | 24 | 0 | 13 | 44 | 0 | 0 | 0 | 0 | 13 |
| test/built-ins/NativeErrors/EvalError | 0 | 0 | 6 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/EvalError/prototype | 0 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/RangeError | 6 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/RangeError/prototype | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/ReferenceError | 6 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/ReferenceError/prototype | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/SyntaxError | 6 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/SyntaxError/prototype | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/TypeError | 6 | 0 | 0 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/TypeError/prototype | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/NativeErrors/URIError | 0 | 0 | 6 | 7 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/NativeErrors/URIError/prototype | 0 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number | 175 | 0 | 86 | 52 | 0 | 0 | 0 | 0 | 27 |
| test/built-ins/Number/isFinite | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Number/isInteger | 4 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Number/isNaN | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Number/isSafeInteger | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Number/MAX_VALUE | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/MIN_VALUE | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/NEGATIVE_INFINITY | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/parseFloat | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/parseInt | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/POSITIVE_INFINITY | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/prototype | 61 | 0 | 72 | 22 | 0 | 0 | 0 | 0 | 13 |
| test/built-ins/Number/prototype/toExponential | 0 | 0 | 9 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Number/prototype/toFixed | 7 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Number/prototype/toLocaleString | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/toPrecision | 0 | 0 | 10 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Number/prototype/toString | 43 | 0 | 43 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/valueOf | 3 | 0 | 4 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object | 183 | 0 | 1651 | 1306 | 0 | 0 | 13 | 0 | 258 |
| test/built-ins/Object/assign | 10 | 0 | 10 | 5 | 0 | 0 | 0 | 0 | 13 |
| test/built-ins/Object/create | 11 | 0 | 170 | 132 | 0 | 0 | 4 | 0 | 3 |
| test/built-ins/Object/defineProperties | 0 | 0 | 257 | 368 | 0 | 0 | 2 | 0 | 5 |
| test/built-ins/Object/defineProperty | 0 | 0 | 516 | 594 | 0 | 0 | 4 | 0 | 17 |
| test/built-ins/Object/entries | 4 | 0 | 5 | 7 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/freeze | 9 | 0 | 12 | 25 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Object/fromEntries | 6 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 14 |
| test/built-ins/Object/getOwnPropertyDescriptor | 0 | 0 | 293 | 15 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Object/getOwnPropertyDescriptors | 0 | 0 | 8 | 3 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Object/getOwnPropertyNames | 0 | 0 | 23 | 15 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Object/getOwnPropertySymbols | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/Object/getPrototypeOf | 25 | 0 | 10 | 2 | 0 | 0 | 1 | 0 | 1 |
| test/built-ins/Object/groupBy | 0 | 0 | 10 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/hasOwn | 0 | 0 | 47 | 9 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Object/internals | 1 | 0 | 4 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/internals/DefineOwnProperty | 1 | 0 | 4 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/is | 0 | 0 | 14 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Object/isExtensible | 0 | 0 | 36 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/isFrozen | 29 | 0 | 25 | 2 | 0 | 0 | 1 | 0 | 2 |
| test/built-ins/Object/isSealed | 0 | 0 | 30 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Object/keys | 14 | 0 | 17 | 21 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Object/preventExtensions | 0 | 0 | 14 | 22 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Object/prototype | 44 | 0 | 57 | 32 | 0 | 0 | 0 | 0 | 115 |
| test/built-ins/Object/prototype/__defineGetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Object/prototype/__defineSetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Object/prototype/__lookupGetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/__lookupSetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/__proto__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 15 |
| test/built-ins/Object/prototype/constructor | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/prototype/hasOwnProperty | 9 | 0 | 40 | 8 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Object/prototype/isPrototypeOf | 3 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/prototype/propertyIsEnumerable | 6 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/prototype/toLocaleString | 0 | 0 | 7 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/prototype/toString | 8 | 0 | 4 | 5 | 0 | 0 | 0 | 0 | 24 |
| test/built-ins/Object/prototype/valueOf | 11 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/seal | 0 | 0 | 55 | 29 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/Object/setPrototypeOf | 0 | 0 | 4 | 3 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/values | 4 | 0 | 4 | 7 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/parseFloat | 48 | 0 | 2 | 2 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/parseInt | 47 | 0 | 4 | 2 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/String | 579 | 1 | 216 | 221 | 1 | 0 | 1 | 0 | 204 |
| test/built-ins/String/fromCharCode | 10 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/fromCodePoint | 5 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/prototype | 489 | 1 | 192 | 199 | 1 | 0 | 0 | 0 | 191 |
| test/built-ins/String/prototype/at | 6 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String/prototype/charAt | 22 | 0 | 2 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/charCodeAt | 17 | 0 | 2 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/codePointAt | 10 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/concat | 14 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/constructor | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String/prototype/endsWith | 18 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/String/prototype/includes | 18 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/String/prototype/indexOf | 29 | 0 | 4 | 5 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/String/prototype/isWellFormed | 0 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/lastIndexOf | 16 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/localeCompare | 4 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/match | 0 | 0 | 16 | 23 | 0 | 0 | 0 | 0 | 12 |
| test/built-ins/String/prototype/matchAll | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 25 |
| test/built-ins/String/prototype/normalize | 0 | 0 | 8 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/padEnd | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/padStart | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/repeat | 9 | 0 | 0 | 3 | 1 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/replace | 0 | 0 | 19 | 25 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/String/prototype/replaceAll | 0 | 0 | 15 | 3 | 0 | 0 | 0 | 0 | 27 |
| test/built-ins/String/prototype/search | 0 | 0 | 21 | 10 | 0 | 0 | 0 | 0 | 12 |
| test/built-ins/String/prototype/slice | 29 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/prototype/split | 54 | 1 | 30 | 25 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/String/prototype/startsWith | 12 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/String/prototype/substring | 35 | 0 | 5 | 4 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/String/prototype/toLocaleLowerCase | 6 | 0 | 16 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLocaleUpperCase | 6 | 0 | 14 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLowerCase | 16 | 0 | 7 | 5 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/prototype/toString | 2 | 0 | 1 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/prototype/toUpperCase | 15 | 0 | 5 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toWellFormed | 0 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trim | 122 | 0 | 2 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trimEnd | 5 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 14 |
| test/built-ins/String/prototype/trimStart | 5 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 14 |
| test/built-ins/String/prototype/valueOf | 2 | 0 | 1 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/raw | 0 | 0 | 18 | 8 | 0 | 0 | 0 | 0 | 4 |
| test/language | 2817 | 2 | 1016 | 2202 | 0 | 0 | 22 | 1812 | 15961 |
| test/language/arguments-object | 0 | 0 | 0 | 70 | 0 | 0 | 0 | 1 | 192 |
| test/language/arguments-object/mapped | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 43 |
| test/language/arguments-object/unmapped | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/language/asi | 66 | 0 | 1 | 0 | 0 | 0 | 0 | 35 | 0 |
| test/language/block-scope | 37 | 0 | 0 | 6 | 0 | 0 | 0 | 51 | 51 |
| test/language/block-scope/leave | 14 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/return-from | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/shadowing | 15 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/syntax | 6 | 0 | 0 | 5 | 0 | 0 | 0 | 51 | 51 |
| test/language/block-scope/syntax/for-in | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 5 | 0 |
| test/language/block-scope/syntax/function-declarations | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 0 |
| test/language/block-scope/syntax/redeclaration | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 41 | 51 |
| test/language/block-scope/syntax/redeclaration-global | 1 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/comments | 12 | 0 | 0 | 7 | 0 | 0 | 2 | 8 | 23 |
| test/language/comments/hashbang | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 2 | 23 |
| test/language/computed-property-names | 1 | 0 | 6 | 36 | 0 | 0 | 0 | 0 | 5 |
| test/language/computed-property-names/basics | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/computed-property-names/class | 0 | 0 | 0 | 26 | 0 | 0 | 0 | 0 | 3 |
| test/language/computed-property-names/class/accessor | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class/method | 0 | 0 | 0 | 10 | 0 | 0 | 0 | 0 | 1 |
| test/language/computed-property-names/class/static | 0 | 0 | 0 | 12 | 0 | 0 | 0 | 0 | 2 |
| test/language/computed-property-names/object | 1 | 0 | 2 | 8 | 0 | 0 | 0 | 0 | 1 |
| test/language/computed-property-names/object/accessor | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object/method | 0 | 0 | 2 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/computed-property-names/object/property | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/to-name-side-effects | 0 | 0 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/destructuring | 14 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/language/destructuring/binding | 14 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/language/destructuring/binding/syntax | 11 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/directive-prologue | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 62 |
| test/language/eval-code | 0 | 0 | 0 | 105 | 0 | 0 | 0 | 0 | 242 |
| test/language/eval-code/direct | 0 | 0 | 0 | 52 | 0 | 0 | 0 | 0 | 234 |
| test/language/eval-code/indirect | 0 | 0 | 0 | 53 | 0 | 0 | 0 | 0 | 8 |
| test/language/export | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| test/language/expressions | 1312 | 2 | 666 | 873 | 0 | 0 | 7 | 648 | 7648 |
| test/language/expressions/addition | 18 | 0 | 15 | 1 | 0 | 0 | 0 | 0 | 14 |
| test/language/expressions/array | 15 | 0 | 7 | 13 | 0 | 0 | 0 | 0 | 17 |
| test/language/expressions/arrow-function | 124 | 0 | 36 | 18 | 0 | 0 | 0 | 45 | 120 |
| test/language/expressions/arrow-function/arrow | 2 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/arrow-function/dstr | 88 | 0 | 32 | 10 | 0 | 0 | 0 | 12 | 89 |
| test/language/expressions/arrow-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/arrow-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/arrow-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/arrow-function/syntax | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 6 |
| test/language/expressions/arrow-function/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 0 |
| test/language/expressions/assignment | 66 | 0 | 7 | 157 | 0 | 0 | 0 | 37 | 218 |
| test/language/expressions/assignment/destructuring | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/assignment/dstr | 0 | 0 | 0 | 140 | 0 | 0 | 0 | 28 | 200 |
| test/language/expressions/assignmenttargettype | 4 | 0 | 0 | 1 | 0 | 0 | 0 | 310 | 9 |
| test/language/expressions/async-arrow-function | 0 | 0 | 1 | 2 | 0 | 0 | 0 | 17 | 40 |
| test/language/expressions/async-arrow-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/async-arrow-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/async-arrow-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/async-function | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 10 | 80 |
| test/language/expressions/async-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/language/expressions/async-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/async-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/async-generator | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 622 |
| test/language/expressions/async-generator/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 372 |
| test/language/expressions/async-generator/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/language/expressions/async-generator/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/async-generator/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/await | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 3 | 15 |
| test/language/expressions/bitwise-and | 9 | 0 | 12 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/bitwise-not | 9 | 0 | 4 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/bitwise-or | 9 | 0 | 12 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/bitwise-xor | 9 | 0 | 12 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/call | 23 | 0 | 12 | 23 | 0 | 0 | 0 | 1 | 33 |
| test/language/expressions/class | 0 | 0 | 0 | 371 | 0 | 0 | 0 | 57 | 3681 |
| test/language/expressions/class/accessor-name-inst | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 |
| test/language/expressions/class/accessor-name-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 |
| test/language/expressions/class/async-gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/expressions/class/async-gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 26 |
| test/language/expressions/class/async-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 26 |
| test/language/expressions/class/async-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/decorator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/class/decorator/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/class/decorator/syntax/class-valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/class/decorator/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/class/dstr | 0 | 0 | 0 | 260 | 0 | 0 | 0 | 24 | 1636 |
| test/language/expressions/class/elements | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1478 |
| test/language/expressions/class/elements/async-gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/expressions/class/elements/async-gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/expressions/class/elements/async-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/class/elements/async-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/class/elements/evaluation-error | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/class/elements/gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/expressions/class/elements/gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/expressions/class/elements/private-accessor-name | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/expressions/class/elements/private-methods | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/elements/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 250 |
| test/language/expressions/class/elements/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 222 |
| test/language/expressions/class/elements/syntax/early-errors/delete | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 96 |
| test/language/expressions/class/elements/syntax/early-errors/invalid-names | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/expressions/class/elements/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/expressions/class/gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 31 |
| test/language/expressions/class/gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 31 |
| test/language/expressions/class/gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/method | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 6 | 5 |
| test/language/expressions/class/method-static | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 6 | 5 |
| test/language/expressions/class/method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/subclass-builtins | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 21 |
| test/language/expressions/coalesce | 17 | 0 | 1 | 0 | 0 | 0 | 0 | 4 | 2 |
| test/language/expressions/comma | 2 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/compound-assignment | 143 | 0 | 155 | 9 | 0 | 0 | 0 | 34 | 114 |
| test/language/expressions/concatenation | 3 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/conditional | 7 | 0 | 9 | 1 | 0 | 0 | 0 | 2 | 3 |
| test/language/expressions/delete | 0 | 0 | 0 | 39 | 0 | 0 | 0 | 2 | 28 |
| test/language/expressions/division | 22 | 0 | 13 | 2 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/does-not-equals | 15 | 0 | 12 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/dynamic-import | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1005 |
| test/language/expressions/dynamic-import/assignment-expression | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/expressions/dynamic-import/catch | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 176 |
| test/language/expressions/dynamic-import/import-attributes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 23 |
| test/language/expressions/dynamic-import/import-defer | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/dynamic-import/import-defer/import-defer-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/dynamic-import/import-defer/import-defer-transitive-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/dynamic-import/import-defer/sync | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/dynamic-import/import-defer/sync-dependency-of-deferred-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/dynamic-import/namespace | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 67 |
| test/language/expressions/dynamic-import/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 566 |
| test/language/expressions/dynamic-import/syntax/invalid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 374 |
| test/language/expressions/dynamic-import/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 192 |
| test/language/expressions/dynamic-import/usage | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 108 |
| test/language/expressions/equals | 18 | 0 | 10 | 2 | 0 | 0 | 0 | 0 | 17 |
| test/language/expressions/exponentiation | 23 | 0 | 5 | 1 | 0 | 0 | 0 | 7 | 8 |
| test/language/expressions/function | 104 | 0 | 32 | 15 | 0 | 0 | 0 | 28 | 85 |
| test/language/expressions/function/dstr | 88 | 0 | 32 | 10 | 0 | 0 | 0 | 12 | 44 |
| test/language/expressions/function/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/generators | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 290 |
| test/language/expressions/generators/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 186 |
| test/language/expressions/generators/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/generators/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/generators/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/greater-than | 26 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/greater-than-or-equal | 22 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/grouping | 1 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/import.meta | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 22 |
| test/language/expressions/import.meta/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 18 |
| test/language/expressions/in | 9 | 0 | 3 | 2 | 0 | 0 | 0 | 1 | 21 |
| test/language/expressions/instanceof | 15 | 0 | 22 | 1 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/left-shift | 21 | 0 | 15 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/less-than | 22 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/less-than-or-equal | 26 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/logical-and | 9 | 0 | 5 | 1 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/logical-assignment | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 81 |
| test/language/expressions/logical-not | 11 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/logical-or | 7 | 0 | 7 | 1 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/member-expression | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/modulus | 18 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/multiplication | 19 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/new | 18 | 0 | 8 | 15 | 0 | 0 | 0 | 0 | 18 |
| test/language/expressions/new.target | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 12 |
| test/language/expressions/object | 270 | 2 | 49 | 65 | 0 | 0 | 0 | 48 | 736 |
| test/language/expressions/object/dstr | 88 | 0 | 32 | 10 | 0 | 0 | 0 | 12 | 419 |
| test/language/expressions/object/method-definition | 12 | 2 | 0 | 6 | 0 | 0 | 0 | 24 | 259 |
| test/language/expressions/object/method-definition/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/expressions/object/method-definition/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/object/method-definition/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/optional-chaining | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 38 |
| test/language/expressions/postfix-decrement | 9 | 0 | 8 | 1 | 0 | 0 | 1 | 7 | 11 |
| test/language/expressions/postfix-increment | 9 | 0 | 8 | 1 | 0 | 0 | 1 | 8 | 11 |
| test/language/expressions/prefix-decrement | 9 | 0 | 8 | 1 | 0 | 0 | 1 | 4 | 11 |
| test/language/expressions/prefix-increment | 9 | 0 | 8 | 1 | 0 | 0 | 1 | 3 | 11 |
| test/language/expressions/property-accessors | 13 | 0 | 4 | 2 | 0 | 0 | 1 | 1 | 0 |
| test/language/expressions/relational | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/right-shift | 15 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/strict-does-not-equals | 12 | 0 | 7 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/strict-equals | 12 | 0 | 7 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/subtraction | 17 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/super | 0 | 0 | 0 | 50 | 0 | 0 | 0 | 0 | 44 |
| test/language/expressions/tagged-template | 0 | 0 | 0 | 22 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/template-literal | 26 | 0 | 0 | 15 | 0 | 0 | 0 | 16 | 0 |
| test/language/expressions/this | 0 | 0 | 2 | 1 | 0 | 0 | 1 | 1 | 1 |
| test/language/expressions/typeof | 4 | 0 | 7 | 1 | 0 | 0 | 1 | 0 | 3 |
| test/language/expressions/unary-minus | 7 | 0 | 4 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/unary-plus | 8 | 0 | 6 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/unsigned-right-shift | 21 | 0 | 15 | 1 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/void | 5 | 0 | 3 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/yield | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 63 |
| test/language/function-code | 61 | 0 | 32 | 13 | 0 | 0 | 2 | 0 | 109 |
| test/language/future-reserved-words | 22 | 0 | 0 | 0 | 0 | 0 | 0 | 26 | 7 |
| test/language/global-code | 0 | 0 | 10 | 10 | 0 | 0 | 2 | 4 | 16 |
| test/language/identifier-resolution | 4 | 0 | 1 | 0 | 0 | 0 | 2 | 0 | 7 |
| test/language/identifiers | 84 | 0 | 0 | 8 | 0 | 0 | 0 | 116 | 60 |
| test/language/import | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 125 |
| test/language/import/import-attributes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 17 |
| test/language/import/import-bytes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/import/import-defer | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 103 |
| test/language/import/import-defer/deferred-namespace-object | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/import/import-defer/errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/import/import-defer/errors/get-other-while-dep-evaluating | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-other-while-dep-evaluating-async | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-other-while-evaluating | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-other-while-evaluating-async | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-self-while-defer-evaluating | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/get-self-while-evaluating-async | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/module-throws | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/import/import-defer/errors/resolution-error | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/errors/syntax-error | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-sync | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/import/import-defer/evaluation-top-level-await | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/import/import-defer/evaluation-top-level-await/async-cycle-dependency-of-deferred-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/flattening-order | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/import-defer-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/import-defer-transitive-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-top-level-await/sync-dependency-of-deferred-async-module | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/import/import-defer/evaluation-triggers | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 70 |
| test/language/import/import-defer/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |
| test/language/keywords | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 0 |
| test/language/line-terminators | 15 | 0 | 0 | 9 | 0 | 0 | 0 | 17 | 0 |
| test/language/literals | 126 | 0 | 10 | 52 | 0 | 0 | 0 | 136 | 212 |
| test/language/literals/bigint | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 59 |
| test/language/literals/bigint/numeric-separators | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 46 |
| test/language/literals/boolean | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/literals/null | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/literals/numeric | 90 | 0 | 8 | 1 | 0 | 0 | 0 | 56 | 2 |
| test/language/literals/numeric/numeric-separators | 30 | 0 | 0 | 0 | 0 | 0 | 0 | 33 | 0 |
| test/language/literals/regexp | 1 | 0 | 1 | 48 | 0 | 0 | 0 | 51 | 139 |
| test/language/literals/regexp/named-groups | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 56 |
| test/language/literals/string | 32 | 0 | 0 | 3 | 0 | 0 | 0 | 26 | 12 |
| test/language/module-code | 9 | 0 | 9 | 88 | 0 | 0 | 0 | 137 | 356 |
| test/language/module-code/ambiguous-export-bindings | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 4 | 1 |
| test/language/module-code/import-attributes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 13 |
| test/language/module-code/namespace | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 20 |
| test/language/module-code/namespace/internals | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 18 |
| test/language/module-code/source-phase-import | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/module-code/top-level-await | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 251 |
| test/language/module-code/top-level-await/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 211 |
| test/language/punctuators | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 10 | 0 |
| test/language/reserved-words | 9 | 0 | 0 | 5 | 0 | 0 | 0 | 13 | 0 |
| test/language/rest-parameters | 8 | 0 | 0 | 2 | 0 | 0 | 0 | 1 | 0 |
| test/language/source-text | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statementList | 24 | 0 | 0 | 36 | 0 | 0 | 0 | 0 | 20 |
| test/language/statements | 930 | 0 | 270 | 827 | 0 | 0 | 1 | 560 | 6811 |
| test/language/statements/async-function | 0 | 0 | 1 | 4 | 0 | 0 | 0 | 14 | 55 |
| test/language/statements/async-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/async-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/async-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/async-generator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 301 |
| test/language/statements/async-generator/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 186 |
| test/language/statements/async-generator/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/async-generator/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/async-generator/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/await-using | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 98 |
| test/language/statements/await-using/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 36 |
| test/language/statements/block | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 10 | 6 |
| test/language/statements/block/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/statements/break | 8 | 0 | 0 | 1 | 0 | 0 | 0 | 10 | 1 |
| test/language/statements/class | 0 | 0 | 0 | 516 | 0 | 0 | 0 | 71 | 3832 |
| test/language/statements/class/accessor-name-inst | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 |
| test/language/statements/class/accessor-name-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 21 |
| test/language/statements/class/arguments | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/async-gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/statements/class/async-gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/statements/class/async-gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 26 |
| test/language/statements/class/async-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 26 |
| test/language/statements/class/async-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/decorator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/decorator/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/decorator/syntax/class-valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/statements/class/decorator/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/definition | 0 | 0 | 0 | 25 | 0 | 0 | 0 | 10 | 30 |
| test/language/statements/class/dstr | 0 | 0 | 0 | 260 | 0 | 0 | 0 | 24 | 1636 |
| test/language/statements/class/elements | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1585 |
| test/language/statements/class/elements/async-gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/statements/class/elements/async-gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/statements/class/elements/async-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/elements/async-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/elements/evaluation-error | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/statements/class/elements/gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/elements/gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/elements/private-accessor-name | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/statements/class/elements/private-methods | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/elements/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 252 |
| test/language/statements/class/elements/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 222 |
| test/language/statements/class/elements/syntax/early-errors/delete | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 96 |
| test/language/statements/class/elements/syntax/early-errors/invalid-names | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/statements/class/elements/syntax/valid | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 30 |
| test/language/statements/class/gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 31 |
| test/language/statements/class/gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 31 |
| test/language/statements/class/gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/method | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 6 | 5 |
| test/language/statements/class/method-static | 0 | 0 | 0 | 9 | 0 | 0 | 0 | 6 | 5 |
| test/language/statements/class/method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/name-binding | 0 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/strict-mode | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/class/subclass | 0 | 0 | 0 | 93 | 0 | 0 | 0 | 0 | 16 |
| test/language/statements/class/subclass-builtins | 0 | 0 | 0 | 15 | 0 | 0 | 0 | 0 | 21 |
| test/language/statements/class/subclass/builtin-objects | 0 | 0 | 0 | 62 | 0 | 0 | 0 | 0 | 8 |
| test/language/statements/class/subclass/builtin-objects/Array | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/ArrayBuffer | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Boolean | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/DataView | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Date | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Error | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Function | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/GeneratorFunction | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Map | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/NativeError | 0 | 0 | 0 | 18 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Number | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Object | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Promise | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Proxy | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/RegExp | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Set | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/String | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Symbol | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/subclass/builtin-objects/TypedArray | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/subclass/builtin-objects/WeakMap | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/subclass/builtin-objects/WeakSet | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/super | 0 | 0 | 0 | 8 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/syntax | 0 | 0 | 0 | 10 | 0 | 0 | 0 | 3 | 0 |
| test/language/statements/class/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/statements/const | 59 | 0 | 16 | 10 | 0 | 0 | 0 | 24 | 27 |
| test/language/statements/const/dstr | 44 | 0 | 16 | 5 | 0 | 0 | 0 | 6 | 22 |
| test/language/statements/const/syntax | 6 | 0 | 0 | 1 | 0 | 0 | 0 | 18 | 0 |
| test/language/statements/continue | 11 | 0 | 0 | 1 | 0 | 0 | 0 | 10 | 2 |
| test/language/statements/debugger | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/do-while | 9 | 0 | 3 | 6 | 0 | 0 | 0 | 13 | 5 |
| test/language/statements/empty | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/expression | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/for | 176 | 0 | 54 | 23 | 0 | 0 | 0 | 45 | 87 |
| test/language/statements/for-await-of | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1234 |
| test/language/statements/for-in | 1 | 0 | 0 | 45 | 0 | 0 | 0 | 51 | 22 |
| test/language/statements/for-in/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 | 5 |
| test/language/statements/for-of | 251 | 0 | 58 | 64 | 0 | 0 | 0 | 77 | 301 |
| test/language/statements/for-of/dstr | 228 | 0 | 53 | 54 | 0 | 0 | 0 | 52 | 182 |
| test/language/statements/for/dstr | 132 | 0 | 48 | 15 | 0 | 0 | 0 | 18 | 72 |
| test/language/statements/function | 151 | 0 | 62 | 52 | 0 | 0 | 0 | 45 | 141 |
| test/language/statements/function/dstr | 88 | 0 | 32 | 10 | 0 | 0 | 0 | 12 | 44 |
| test/language/statements/function/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/statements/function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/generators | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 266 |
| test/language/statements/generators/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 186 |
| test/language/statements/generators/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/generators/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/generators/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/if | 13 | 0 | 3 | 9 | 0 | 0 | 0 | 27 | 17 |
| test/language/statements/labeled | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 9 | 10 |
| test/language/statements/let | 67 | 0 | 16 | 9 | 0 | 0 | 0 | 24 | 29 |
| test/language/statements/let/dstr | 44 | 0 | 16 | 5 | 0 | 0 | 0 | 6 | 22 |
| test/language/statements/let/syntax | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 18 | 2 |
| test/language/statements/return | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 10 | 1 |
| test/language/statements/switch | 8 | 0 | 4 | 25 | 0 | 0 | 0 | 30 | 44 |
| test/language/statements/switch/syntax | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 24 | 39 |
| test/language/statements/switch/syntax/redeclaration | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 24 | 39 |
| test/language/statements/throw | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/try | 92 | 0 | 26 | 23 | 0 | 0 | 0 | 26 | 34 |
| test/language/statements/try/dstr | 44 | 0 | 16 | 5 | 0 | 0 | 0 | 6 | 22 |
| test/language/statements/using | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 80 |
| test/language/statements/using/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 37 |
| test/language/statements/variable | 52 | 0 | 21 | 22 | 0 | 0 | 1 | 45 | 37 |
| test/language/statements/variable/dstr | 44 | 0 | 16 | 5 | 0 | 0 | 0 | 6 | 26 |
| test/language/statements/while | 9 | 0 | 3 | 7 | 0 | 0 | 0 | 12 | 7 |
| test/language/statements/with | 0 | 0 | 1 | 1 | 0 | 0 | 0 | 5 | 174 |
| test/language/types | 62 | 0 | 11 | 11 | 0 | 0 | 5 | 11 | 13 |
| test/language/types/boolean | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/types/list | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/types/null | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/types/number | 15 | 0 | 3 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/types/object | 9 | 0 | 2 | 2 | 0 | 0 | 4 | 0 | 2 |
| test/language/types/reference | 11 | 0 | 6 | 2 | 0 | 0 | 1 | 2 | 7 |
| test/language/types/string | 14 | 0 | 0 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/types/undefined | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/white-space | 20 | 0 | 0 | 41 | 0 | 0 | 0 | 6 | 0 |

## Failures and exclusions requiring inspection

| Path | Category | Actual | Expected | Node module |
| --- | --- | --- | --- | --- |
| test/built-ins/Array/from/elements-deleted-after.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/from/source-array-boundary.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/length/15.4.5.1-3.d-3.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/length/S15.4.2.2_A2.1_T1.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/length/S15.4.5.2_A3_T4.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/prototype/every/15.4.4.16-1-10.js | fail | throw:{"message":"Array.prototype.every.call(Math, callbackfn) Expected SameValue(«true», «false») to be true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/every/15.4.4.16-1-13.js | fail | throw:{"message":"Array.prototype.every.call(JSON, callbackfn) Expected SameValue(«true», «false») to be true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/every/15.4.4.16-7-c-iii-27.js | module-incompatible | throw:{"message":"[11].every(callbackfn) !== true"} (Test262Error) | normal completion | throw:{"message":"[11].every(callbackfn) !== true"} (Test262Error) |
| test/built-ins/Array/prototype/filter/15.4.4.20-1-10.js | fail | throw:{"message":"newArr[0] Expected SameValue(«undefined», «1») to be true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/filter/15.4.4.20-1-13.js | fail | throw:{"message":"newArr[0] Expected SameValue(«undefined», «1») to be true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/filter/15.4.4.20-9-c-iii-28.js | module-incompatible | throw:{"message":"newArr.length Expected SameValue(«0», «1») to be true"} (Test262Error) | normal completion | throw:{"message":"newArr.length Expected SameValue(«0», «1») to be true"} (Test262Error) |
| test/built-ins/Array/prototype/forEach/15.4.4.18-1-10.js | fail | throw:{"message":"result !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/forEach/15.4.4.18-1-13.js | fail | throw:{"message":"result !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/indexOf/15.4.4.14-9-9.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/prototype/lastIndexOf/15.4.4.15-8-9.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/prototype/map/15.4.4.19-1-10.js | fail | throw:{"message":"testResult[0] Expected SameValue(«false», «true») to be true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/map/15.4.4.19-1-13.js | fail | throw:{"message":"testResult[0] Expected SameValue(«false», «true») to be true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/push/S15.4.4.7_A3.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/prototype/reduce/15.4.4.21-1-10.js | fail | throw:{"message":"Array.prototype.reduce.call(Math, callbackfn, 1) !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/reduce/15.4.4.21-1-13.js | fail | throw:{"message":"Array.prototype.reduce.call(JSON, callbackfn, 1) !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/reduceRight/15.4.4.22-1-10.js | fail | throw:{"message":"Array.prototype.reduceRight.call(Math, callbackfn, 1) !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/reduceRight/15.4.4.22-1-13.js | fail | throw:{"message":"Array.prototype.reduceRight.call(JSON, callbackfn, 1) !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/some/15.4.4.17-1-10.js | fail | throw:{"message":"Array.prototype.some.call(Math, callbackfn) !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/some/15.4.4.17-1-13.js | fail | throw:{"message":"Array.prototype.some.call(JSON, callbackfn) !== true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/Array/prototype/some/15.4.4.17-7-c-iii-26.js | module-incompatible | throw:{"message":"[11].some(callbackfn) !== true"} (Test262Error) | normal completion | throw:{"message":"[11].some(callbackfn) !== true"} (Test262Error) |
| test/built-ins/Array/S15.4_A1.1_T10.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/S15.4.5.2_A1_T1.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Array/S15.4.5.2_A3_T3.js | resource-limit | /home/agent/.t3/worktrees/leap/t3-f5c55160/typescript/semantics/.lake/build/bin/jsrun: exit 1: INTERNAL PANIC: out of memory  |  |  |
| test/built-ins/Function/S15.3_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Function/S15.3_A3_T2.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/JSON/parse/reviver-call-args-after-forward-modification.js | fail | throw:error:"TypeError" (TypeError) | normal completion | normal completion |
| test/built-ins/Object/create/15.2.3.5-4-177.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-203.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-256.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-291.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-137.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-216.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-151.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-177.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-230.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-260.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getPrototypeOf/15.2.3.2-2-30.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/isFrozen/15.2.3.12-3-1.js | module-incompatible | throw:{"message":"Expected true but got false"} (Test262Error) | normal completion | throw:{"message":"Expected true but got false"} (Test262Error) |
| test/built-ins/Object/S15.2_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/String/prototype/split/instance-is-math.js | fail | throw:{"message":"The value of __split[0] is \"[object Math]\" Expected SameValue(«\"[object Object]\"», «\"[object Math]\"») to be true"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/S15.5.1.1_A1_T9.js | module-incompatible | throw:{"message":"#2: toString=function(){return \"__THIS__\";}; __str = String(this); __str === \"__THIS__\". Actual: __str ===undefined"} (Test262Error) | normal completion | throw:{"message":"#2: toString=function(){return \"__THIS__\";}; __str = String(this); __str === \"__THIS__\". Actual: __str ===undefined"} (Test262Error) |
| test/language/comments/S7.4_A1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/comments/S7.4_A2_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/object/method-definition/name-invoke-ctor.js | fail | throw:{"message":"Expected a TypeError to be thrown but no exception was thrown at all"} (Test262Error) | normal completion | normal completion |
| test/language/expressions/object/method-definition/name-prototype-prop.js | fail | throw:{"message":"Functions declared as methods do not define a 'prototype' property"} (Test262Error) | normal completion | normal completion |
| test/language/expressions/postfix-decrement/S11.3.2_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/postfix-increment/S11.3.1_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/prefix-decrement/S11.4.5_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/prefix-increment/S11.4.4_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/property-accessors/S11.2.1_A4_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/this/11.1.1-1.js | module-incompatible | throw:{"message":"Expected SameValue(«undefined», «undefined») to be false"} (Test262Error) | normal completion | throw:{"message":"Expected SameValue(«undefined», «undefined») to be false"} (Test262Error) |
| test/language/expressions/typeof/built-in-exotic-objects-no-call.js | module-incompatible | throw:{"message":"typeof this === \"object\" Expected SameValue(«\"undefined\"», «\"object\"») to be true"} (Test262Error) | normal completion | throw:{"message":"typeof this === \"object\" Expected SameValue(«\"undefined\"», «\"object\"») to be true"} (Test262Error) |
| test/language/function-code/10.4.3-1-64-s.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/function-code/10.4.3-1-65-s.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/decl-lex-configurable-global.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/decl-lex-restricted-global.js | module-incompatible | normal completion | throw SyntaxError | normal completion |
| test/language/identifier-resolution/assign-to-global-undefined.js | module-incompatible | throw:error:"TypeError" (TypeError) | throw ReferenceError | throw:error:"TypeError" (TypeError) |
| test/language/identifier-resolution/S11.1.2_A1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/punctuators/S7.7_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/statements/variable/S12.2_A11.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T2.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T3.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T4.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/reference/S8.7.2_A3.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
