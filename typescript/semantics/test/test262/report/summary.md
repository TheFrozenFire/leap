# test262 results

Suite: tc39/test262 at `d11543772591a5c24b3229e6195a74c73e56032e`. Semantics: `f7d075d2d7ca0c5062072ab4b4acef241017e420`, leanprover/lean4:v4.35.0. Node v26.12.1; Lean fuel 10000; 12 workers; 20s wall time per test; 4 GiB address-space limit per worker and inherited by its children; 256 MiB Node old space.

Each selected positive/runtime-negative test is the official harness and body concatenated as one strict ECMAScript module. These counts describe the subset under module execution; they are not an official test262 conformance score. Frontend rejections and unsupported aborts are separate from JavaScript failures. Node checks every candidate failure using the identical module; an incompatible Node outcome is reported separately.

Early negatives: correctly-rejected: 2494; unsupported-or-module-only: 10; resolution-not-modelled: 22. Only syntax rejections confirmed by Node count as correctly rejected; resolution is not modelled.

| Directory (recursive) | pass | fail | unsupported | frontend-rejected | out-of-fuel | resource-limit | module-incompatible | early-negative | skipped |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| TOTAL | 12979 | 3 | 2675 | 4010 | 3 | 0 | 73 | 2526 | 13283 |
| test | 12979 | 3 | 2675 | 4010 | 3 | 0 | 73 | 2526 | 13283 |
| test/built-ins | 6159 | 3 | 1283 | 2426 | 3 | 0 | 45 | 0 | 1801 |
| test/built-ins/AggregateError | 11 | 0 | 1 | 10 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/AggregateError/prototype | 2 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Array | 2191 | 0 | 278 | 301 | 0 | 0 | 6 | 0 | 307 |
| test/built-ins/Array/from | 25 | 0 | 10 | 6 | 0 | 0 | 2 | 0 | 4 |
| test/built-ins/Array/fromAsync | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 95 |
| test/built-ins/Array/isArray | 20 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/length | 22 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/of | 1 | 0 | 8 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/prototype | 2082 | 0 | 249 | 283 | 0 | 0 | 4 | 0 | 194 |
| test/built-ins/Array/prototype/at | 7 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/concat | 36 | 0 | 9 | 13 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Array/prototype/copyWithin | 0 | 0 | 32 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/entries | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/every | 178 | 0 | 17 | 14 | 0 | 0 | 1 | 0 | 8 |
| test/built-ins/Array/prototype/fill | 15 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/prototype/filter | 188 | 0 | 22 | 17 | 0 | 0 | 1 | 0 | 14 |
| test/built-ins/Array/prototype/find | 12 | 0 | 1 | 4 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/findIndex | 12 | 0 | 1 | 4 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/findLast | 13 | 0 | 1 | 4 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/findLastIndex | 13 | 0 | 1 | 4 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/flat | 9 | 0 | 5 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/flatMap | 10 | 0 | 5 | 6 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Array/prototype/forEach | 156 | 0 | 12 | 13 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Array/prototype/includes | 21 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Array/prototype/indexOf | 172 | 0 | 10 | 12 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Array/prototype/join | 14 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/keys | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/lastIndexOf | 168 | 0 | 11 | 13 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Array/prototype/map | 168 | 0 | 17 | 17 | 0 | 0 | 0 | 0 | 14 |
| test/built-ins/Array/prototype/pop | 12 | 0 | 5 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/push | 14 | 0 | 5 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/reduce | 216 | 0 | 12 | 24 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/reduceRight | 218 | 0 | 12 | 22 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/reverse | 7 | 0 | 4 | 5 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/shift | 11 | 0 | 3 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/slice | 48 | 0 | 9 | 4 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/Array/prototype/some | 178 | 0 | 18 | 13 | 0 | 0 | 1 | 0 | 9 |
| test/built-ins/Array/prototype/sort | 38 | 0 | 0 | 9 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Array/prototype/splice | 54 | 0 | 13 | 6 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Array/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/Symbol.unscopables | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Array/prototype/toLocaleString | 0 | 0 | 5 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/toReversed | 11 | 0 | 1 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toSorted | 14 | 0 | 1 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toSpliced | 23 | 0 | 2 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/toString | 5 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Array/prototype/unshift | 11 | 0 | 5 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/prototype/values | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Array/prototype/with | 13 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Array/Symbol.species | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/ArrayIteratorPrototype | 5 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 18 |
| test/built-ins/ArrayIteratorPrototype/next | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 18 |
| test/built-ins/ArrayIteratorPrototype/Symbol.toStringTag | 2 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/AsyncFunction | 7 | 0 | 3 | 6 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Boolean | 23 | 0 | 13 | 11 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Boolean/prototype | 8 | 0 | 8 | 8 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Boolean/prototype/constructor | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Boolean/prototype/toString | 3 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Boolean/prototype/valueOf | 3 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Error | 28 | 0 | 7 | 15 | 0 | 0 | 1 | 0 | 42 |
| test/built-ins/Error/isError | 0 | 0 | 6 | 2 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Error/prototype | 19 | 0 | 0 | 9 | 0 | 0 | 1 | 0 | 36 |
| test/built-ins/Error/prototype/constructor | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/message | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/name | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Error/prototype/stack | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 35 |
| test/built-ins/Error/prototype/toString | 12 | 0 | 0 | 3 | 0 | 0 | 1 | 0 | 1 |
| test/built-ins/Function | 69 | 0 | 208 | 92 | 0 | 0 | 2 | 0 | 138 |
| test/built-ins/Function/internals | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Function/internals/Call | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Function/internals/Construct | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Function/length | 1 | 0 | 3 | 9 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype | 59 | 0 | 122 | 79 | 0 | 0 | 0 | 0 | 49 |
| test/built-ins/Function/prototype/apply | 11 | 0 | 24 | 4 | 0 | 0 | 0 | 0 | 9 |
| test/built-ins/Function/prototype/arguments | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/bind | 14 | 0 | 70 | 8 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Function/prototype/call | 12 | 0 | 25 | 6 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Function/prototype/caller | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/caller-arguments | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/constructor | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Function/prototype/Symbol.hasInstance | 6 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Function/prototype/toString | 6 | 0 | 0 | 49 | 0 | 0 | 0 | 0 | 25 |
| test/built-ins/GeneratorFunction | 3 | 0 | 8 | 9 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/GeneratorFunction/prototype | 2 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/GeneratorPrototype | 47 | 0 | 0 | 11 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/GeneratorPrototype/next | 10 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/GeneratorPrototype/return | 19 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/GeneratorPrototype/throw | 18 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/isFinite | 12 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/isNaN | 12 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Iterator | 1 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 679 |
| test/built-ins/Iterator/concat | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 40 |
| test/built-ins/Iterator/from | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Iterator/prototype | 1 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 530 |
| test/built-ins/Iterator/prototype/chunks | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 40 |
| test/built-ins/Iterator/prototype/constructor | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Iterator/prototype/drop | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 36 |
| test/built-ins/Iterator/prototype/every | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 34 |
| test/built-ins/Iterator/prototype/filter | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 39 |
| test/built-ins/Iterator/prototype/find | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 33 |
| test/built-ins/Iterator/prototype/flatMap | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 47 |
| test/built-ins/Iterator/prototype/forEach | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/built-ins/Iterator/prototype/includes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 44 |
| test/built-ins/Iterator/prototype/join | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 18 |
| test/built-ins/Iterator/prototype/map | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 38 |
| test/built-ins/Iterator/prototype/reduce | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 32 |
| test/built-ins/Iterator/prototype/some | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 34 |
| test/built-ins/Iterator/prototype/Symbol.dispose | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Iterator/prototype/Symbol.iterator | 1 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Iterator/prototype/Symbol.toStringTag | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Iterator/prototype/take | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 35 |
| test/built-ins/Iterator/prototype/toArray | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Iterator/prototype/windows | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 42 |
| test/built-ins/Iterator/zip | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 38 |
| test/built-ins/Iterator/zipKeyed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 44 |
| test/built-ins/JSON | 79 | 0 | 9 | 26 | 0 | 0 | 0 | 0 | 52 |
| test/built-ins/JSON/isRawJSON | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/JSON/parse | 44 | 0 | 0 | 16 | 0 | 0 | 0 | 0 | 17 |
| test/built-ins/JSON/rawJSON | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/built-ins/JSON/stringify | 32 | 0 | 9 | 7 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Map | 105 | 0 | 0 | 41 | 0 | 0 | 0 | 0 | 58 |
| test/built-ins/Map/groupBy | 12 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Map/prototype | 68 | 0 | 0 | 34 | 0 | 0 | 0 | 0 | 54 |
| test/built-ins/Map/prototype/clear | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/delete | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/entries | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/forEach | 13 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Map/prototype/get | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/getOrInsert | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 |
| test/built-ins/Map/prototype/getOrInsertComputed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 19 |
| test/built-ins/Map/prototype/has | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/keys | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/set | 9 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/prototype/size | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Map/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Map/prototype/values | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Map/Symbol.species | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/MapIteratorPrototype | 8 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/MapIteratorPrototype/next | 8 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Math | 145 | 0 | 22 | 119 | 0 | 0 | 0 | 0 | 41 |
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
| test/built-ins/Math/sumPrecise | 0 | 0 | 5 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/tan | 5 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/tanh | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Math/trunc | 8 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/NativeErrors | 24 | 0 | 14 | 44 | 0 | 0 | 0 | 0 | 12 |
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
| test/built-ins/Number | 178 | 0 | 94 | 52 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Number/isFinite | 3 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/isInteger | 4 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/isNaN | 2 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/isSafeInteger | 5 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/MAX_VALUE | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/MIN_VALUE | 1 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/NEGATIVE_INFINITY | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/parseFloat | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/parseInt | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/POSITIVE_INFINITY | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Number/prototype | 62 | 0 | 77 | 22 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Number/prototype/toExponential | 0 | 0 | 11 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/toFixed | 8 | 0 | 3 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Number/prototype/toLocaleString | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/toPrecision | 0 | 0 | 13 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/toString | 43 | 0 | 43 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Number/prototype/valueOf | 3 | 0 | 4 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object | 1622 | 0 | 330 | 1243 | 0 | 0 | 33 | 0 | 183 |
| test/built-ins/Object/assign | 22 | 0 | 6 | 3 | 0 | 0 | 0 | 0 | 7 |
| test/built-ins/Object/create | 154 | 0 | 33 | 125 | 0 | 0 | 6 | 0 | 2 |
| test/built-ins/Object/defineProperties | 242 | 0 | 27 | 356 | 0 | 0 | 3 | 0 | 4 |
| test/built-ins/Object/defineProperty | 482 | 0 | 55 | 575 | 0 | 0 | 6 | 0 | 13 |
| test/built-ins/Object/entries | 11 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/freeze | 17 | 0 | 6 | 24 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Object/fromEntries | 21 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/getOwnPropertyDescriptor | 210 | 0 | 74 | 14 | 0 | 0 | 11 | 0 | 1 |
| test/built-ins/Object/getOwnPropertyDescriptors | 7 | 0 | 2 | 3 | 0 | 0 | 1 | 0 | 5 |
| test/built-ins/Object/getOwnPropertyNames | 22 | 0 | 3 | 15 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/getOwnPropertySymbols | 4 | 0 | 1 | 2 | 0 | 0 | 0 | 0 | 5 |
| test/built-ins/Object/getPrototypeOf | 26 | 0 | 10 | 1 | 0 | 0 | 1 | 0 | 1 |
| test/built-ins/Object/groupBy | 12 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/hasOwn | 58 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/internals | 2 | 0 | 3 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/internals/DefineOwnProperty | 2 | 0 | 3 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/is | 15 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/isExtensible | 30 | 0 | 4 | 1 | 0 | 0 | 2 | 0 | 1 |
| test/built-ins/Object/isFrozen | 49 | 0 | 6 | 1 | 0 | 0 | 1 | 0 | 2 |
| test/built-ins/Object/isSealed | 23 | 0 | 6 | 1 | 0 | 0 | 1 | 0 | 2 |
| test/built-ins/Object/keys | 30 | 0 | 3 | 20 | 0 | 0 | 0 | 0 | 6 |
| test/built-ins/Object/preventExtensions | 13 | 0 | 1 | 23 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/prototype | 108 | 0 | 15 | 29 | 0 | 0 | 0 | 0 | 96 |
| test/built-ins/Object/prototype/__defineGetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Object/prototype/__defineSetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/built-ins/Object/prototype/__lookupGetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/__lookupSetter__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/__proto__ | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 15 |
| test/built-ins/Object/prototype/constructor | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Object/prototype/hasOwnProperty | 60 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/prototype/isPrototypeOf | 5 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/prototype/propertyIsEnumerable | 10 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/prototype/toLocaleString | 0 | 0 | 7 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/prototype/toString | 13 | 0 | 4 | 8 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/Object/prototype/valueOf | 11 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Object/seal | 21 | 0 | 39 | 26 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Object/setPrototypeOf | 6 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Object/values | 9 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/parseFloat | 48 | 0 | 2 | 2 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/parseInt | 47 | 0 | 4 | 2 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise | 524 | 0 | 24 | 70 | 0 | 0 | 2 | 0 | 112 |
| test/built-ins/Promise/all | 85 | 0 | 3 | 9 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/allKeyed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 45 |
| test/built-ins/Promise/allSettled | 89 | 0 | 3 | 11 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/allSettledKeyed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 44 |
| test/built-ins/Promise/any | 77 | 0 | 9 | 7 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/prototype | 103 | 0 | 1 | 12 | 0 | 0 | 0 | 0 | 8 |
| test/built-ins/Promise/prototype/catch | 10 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/prototype/finally | 21 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/Promise/prototype/then | 68 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Promise/race | 84 | 0 | 4 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/reject | 10 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/resolve | 25 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Promise/Symbol.species | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Promise/try | 4 | 0 | 4 | 4 | 0 | 0 | 2 | 0 | 1 |
| test/built-ins/Promise/withResolvers | 4 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set | 281 | 0 | 0 | 75 | 0 | 0 | 0 | 0 | 27 |
| test/built-ins/Set/prototype | 264 | 0 | 0 | 70 | 0 | 0 | 0 | 0 | 23 |
| test/built-ins/Set/prototype/add | 16 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/clear | 14 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/constructor | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/delete | 15 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/difference | 21 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/entries | 12 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/forEach | 27 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Set/prototype/has | 25 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/prototype/intersection | 21 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/isDisjointFrom | 18 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/isSubsetOf | 16 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/isSupersetOf | 18 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/keys | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/size | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/Symbol.iterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/Symbol.toStringTag | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Set/prototype/symmetricDifference | 21 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/union | 22 | 0 | 0 | 6 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Set/prototype/values | 13 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Set/Symbol.species | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/SetIteratorPrototype | 8 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/SetIteratorPrototype/next | 8 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String | 645 | 3 | 261 | 244 | 1 | 0 | 1 | 0 | 68 |
| test/built-ins/String/fromCharCode | 10 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/fromCodePoint | 7 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype | 551 | 3 | 235 | 222 | 1 | 0 | 0 | 0 | 61 |
| test/built-ins/String/prototype/at | 7 | 0 | 1 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String/prototype/charAt | 22 | 0 | 2 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/charCodeAt | 17 | 0 | 2 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/codePointAt | 12 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/concat | 14 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/constructor | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/String/prototype/endsWith | 21 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/includes | 21 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/indexOf | 31 | 0 | 8 | 5 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/isWellFormed | 0 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/lastIndexOf | 16 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/localeCompare | 4 | 0 | 4 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/match | 0 | 0 | 23 | 24 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/String/prototype/matchAll | 0 | 0 | 3 | 6 | 0 | 0 | 0 | 0 | 16 |
| test/built-ins/String/prototype/normalize | 0 | 0 | 10 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/padEnd | 9 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/padStart | 9 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/repeat | 11 | 0 | 0 | 3 | 1 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/replace | 0 | 0 | 25 | 26 | 0 | 0 | 0 | 0 | 4 |
| test/built-ins/String/prototype/replaceAll | 0 | 0 | 32 | 12 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/search | 0 | 0 | 29 | 11 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/String/prototype/slice | 30 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/split | 60 | 3 | 30 | 26 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/startsWith | 15 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/substring | 36 | 0 | 5 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/Symbol.iterator | 2 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLocaleLowerCase | 6 | 0 | 16 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLocaleUpperCase | 6 | 0 | 14 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toLowerCase | 17 | 0 | 7 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toString | 3 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/prototype/toUpperCase | 15 | 0 | 5 | 5 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/toWellFormed | 0 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trim | 123 | 0 | 3 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trimEnd | 19 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/trimStart | 19 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/String/prototype/valueOf | 3 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/String/raw | 0 | 0 | 21 | 8 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/StringIteratorPrototype | 4 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/StringIteratorPrototype/next | 3 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Symbol | 32 | 0 | 3 | 34 | 0 | 0 | 0 | 0 | 29 |
| test/built-ins/Symbol/asyncDispose | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Symbol/asyncIterator | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/dispose | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Symbol/for | 4 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/hasInstance | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/isConcatSpreadable | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/iterator | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/keyFor | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/match | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/matchAll | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/prototype | 18 | 0 | 1 | 13 | 0 | 0 | 0 | 0 | 3 |
| test/built-ins/Symbol/prototype/description | 5 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Symbol/prototype/Symbol.toPrimitive | 5 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 |
| test/built-ins/Symbol/prototype/toString | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/built-ins/Symbol/prototype/valueOf | 4 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/replace | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/search | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/species | 0 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/split | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/toPrimitive | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/toStringTag | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/built-ins/Symbol/unscopables | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/language | 6820 | 0 | 1392 | 1584 | 0 | 0 | 28 | 2526 | 11482 |
| test/language/arguments-object | 94 | 0 | 0 | 11 | 0 | 0 | 0 | 1 | 157 |
| test/language/arguments-object/mapped | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 43 |
| test/language/arguments-object/unmapped | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/asi | 66 | 0 | 1 | 0 | 0 | 0 | 0 | 35 | 0 |
| test/language/block-scope | 37 | 0 | 0 | 6 | 0 | 0 | 0 | 83 | 19 |
| test/language/block-scope/leave | 14 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/return-from | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/shadowing | 15 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/block-scope/syntax | 6 | 0 | 0 | 5 | 0 | 0 | 0 | 83 | 19 |
| test/language/block-scope/syntax/for-in | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 5 | 0 |
| test/language/block-scope/syntax/function-declarations | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 0 |
| test/language/block-scope/syntax/redeclaration | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 73 | 19 |
| test/language/block-scope/syntax/redeclaration-global | 1 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/comments | 12 | 0 | 0 | 7 | 0 | 0 | 2 | 8 | 23 |
| test/language/comments/hashbang | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 2 | 23 |
| test/language/computed-property-names | 48 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/basics | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class | 29 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class/accessor | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class/method | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/class/static | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object/accessor | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object/method | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/object/property | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/computed-property-names/to-name-side-effects | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/destructuring | 14 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/language/destructuring/binding | 14 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| test/language/destructuring/binding/syntax | 11 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/directive-prologue | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 62 |
| test/language/eval-code | 0 | 0 | 0 | 122 | 0 | 0 | 0 | 0 | 225 |
| test/language/eval-code/direct | 0 | 0 | 0 | 64 | 0 | 0 | 0 | 0 | 222 |
| test/language/eval-code/indirect | 0 | 0 | 0 | 58 | 0 | 0 | 0 | 0 | 3 |
| test/language/export | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| test/language/expressions | 3323 | 0 | 855 | 524 | 0 | 0 | 8 | 1044 | 5402 |
| test/language/expressions/addition | 25 | 0 | 15 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/array | 43 | 0 | 4 | 5 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/arrow-function | 182 | 0 | 29 | 11 | 0 | 0 | 0 | 91 | 30 |
| test/language/expressions/arrow-function/arrow | 2 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/arrow-function/dstr | 140 | 0 | 26 | 8 | 0 | 0 | 0 | 57 | 0 |
| test/language/expressions/arrow-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/arrow-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/arrow-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/arrow-function/syntax | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 6 |
| test/language/expressions/arrow-function/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 25 | 0 |
| test/language/expressions/assignment | 245 | 0 | 31 | 40 | 0 | 0 | 0 | 87 | 82 |
| test/language/expressions/assignment/destructuring | 5 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/assignment/dstr | 167 | 0 | 28 | 28 | 0 | 0 | 0 | 77 | 68 |
| test/language/expressions/assignmenttargettype | 4 | 0 | 0 | 1 | 0 | 0 | 0 | 312 | 7 |
| test/language/expressions/async-arrow-function | 19 | 0 | 3 | 1 | 0 | 0 | 0 | 29 | 8 |
| test/language/expressions/async-arrow-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/async-arrow-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/async-arrow-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/async-function | 33 | 0 | 2 | 4 | 0 | 0 | 0 | 35 | 19 |
| test/language/expressions/async-function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/language/expressions/async-function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/async-function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/async-generator | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 622 |
| test/language/expressions/async-generator/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 372 |
| test/language/expressions/async-generator/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 |
| test/language/expressions/async-generator/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/async-generator/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/await | 4 | 0 | 7 | 6 | 0 | 0 | 0 | 3 | 2 |
| test/language/expressions/bitwise-and | 10 | 0 | 12 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/bitwise-not | 9 | 0 | 4 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/bitwise-or | 10 | 0 | 12 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/bitwise-xor | 10 | 0 | 12 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/call | 56 | 0 | 8 | 15 | 0 | 0 | 0 | 1 | 12 |
| test/language/expressions/class | 888 | 0 | 149 | 210 | 0 | 0 | 0 | 210 | 2652 |
| test/language/expressions/class/accessor-name-inst | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/class/accessor-name-static | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/class/async-gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/expressions/class/async-gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/async-gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/async-gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/async-method | 9 | 0 | 4 | 2 | 0 | 0 | 0 | 12 | 5 |
| test/language/expressions/class/async-method-static | 13 | 0 | 0 | 2 | 0 | 0 | 0 | 12 | 5 |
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
| test/language/expressions/class/dstr | 560 | 0 | 104 | 32 | 0 | 0 | 0 | 48 | 1176 |
| test/language/expressions/class/elements | 55 | 0 | 1 | 167 | 0 | 0 | 0 | 85 | 1170 |
| test/language/expressions/class/elements/async-gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/expressions/class/elements/async-gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/expressions/class/elements/async-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/class/elements/async-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/class/elements/evaluation-error | 5 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/class/elements/gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/expressions/class/elements/gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/expressions/class/elements/private-accessor-name | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/expressions/class/elements/private-methods | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/elements/syntax | 9 | 0 | 0 | 5 | 0 | 0 | 0 | 27 | 209 |
| test/language/expressions/class/elements/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 27 | 195 |
| test/language/expressions/class/elements/syntax/early-errors/delete | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 96 |
| test/language/expressions/class/elements/syntax/early-errors/invalid-names | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/expressions/class/elements/syntax/valid | 9 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 14 |
| test/language/expressions/class/gen-method | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/expressions/class/gen-method-static | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/expressions/class/gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/method | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/expressions/class/method-static | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/expressions/class/method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/class/method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/class/method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/class/subclass-builtins | 12 | 0 | 7 | 0 | 0 | 0 | 0 | 0 | 17 |
| test/language/expressions/coalesce | 18 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 2 |
| test/language/expressions/comma | 2 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/compound-assignment | 176 | 0 | 122 | 9 | 0 | 0 | 0 | 34 | 114 |
| test/language/expressions/concatenation | 3 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/conditional | 9 | 0 | 8 | 1 | 0 | 0 | 0 | 2 | 2 |
| test/language/expressions/delete | 0 | 0 | 0 | 42 | 0 | 0 | 0 | 2 | 25 |
| test/language/expressions/division | 23 | 0 | 13 | 2 | 0 | 0 | 0 | 0 | 7 |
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
| test/language/expressions/equals | 25 | 0 | 11 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/exponentiation | 24 | 0 | 5 | 1 | 0 | 0 | 0 | 7 | 7 |
| test/language/expressions/function | 158 | 0 | 26 | 11 | 0 | 0 | 0 | 29 | 40 |
| test/language/expressions/function/dstr | 140 | 0 | 26 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/expressions/function/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/generators | 182 | 0 | 26 | 13 | 0 | 0 | 0 | 40 | 29 |
| test/language/expressions/generators/dstr | 140 | 0 | 26 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/expressions/generators/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/generators/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/generators/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/expressions/greater-than | 26 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/greater-than-or-equal | 22 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/grouping | 1 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/import.meta | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 22 |
| test/language/expressions/import.meta/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 18 |
| test/language/expressions/in | 10 | 0 | 3 | 1 | 0 | 0 | 0 | 1 | 21 |
| test/language/expressions/instanceof | 22 | 0 | 19 | 1 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/left-shift | 22 | 0 | 15 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/less-than | 22 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/less-than-or-equal | 26 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/logical-and | 10 | 0 | 5 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/logical-assignment | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 81 |
| test/language/expressions/logical-not | 12 | 0 | 4 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/logical-or | 8 | 0 | 7 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/member-expression | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/modulus | 19 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/multiplication | 20 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/new | 44 | 0 | 7 | 7 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/new.target | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 12 |
| test/language/expressions/object | 558 | 0 | 71 | 50 | 0 | 0 | 0 | 96 | 395 |
| test/language/expressions/object/dstr | 280 | 0 | 52 | 16 | 0 | 0 | 0 | 24 | 189 |
| test/language/expressions/object/method-definition | 66 | 0 | 0 | 15 | 0 | 0 | 0 | 60 | 162 |
| test/language/expressions/object/method-definition/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/expressions/object/method-definition/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| test/language/expressions/object/method-definition/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/expressions/optional-chaining | 16 | 0 | 4 | 6 | 0 | 0 | 0 | 12 | 0 |
| test/language/expressions/postfix-decrement | 10 | 0 | 8 | 0 | 0 | 0 | 1 | 8 | 10 |
| test/language/expressions/postfix-increment | 10 | 0 | 8 | 0 | 0 | 0 | 1 | 9 | 10 |
| test/language/expressions/prefix-decrement | 10 | 0 | 8 | 0 | 0 | 0 | 1 | 5 | 10 |
| test/language/expressions/prefix-increment | 10 | 0 | 8 | 0 | 0 | 0 | 1 | 4 | 10 |
| test/language/expressions/property-accessors | 13 | 0 | 4 | 2 | 0 | 0 | 1 | 1 | 0 |
| test/language/expressions/relational | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/right-shift | 16 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/strict-does-not-equals | 12 | 0 | 7 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/strict-equals | 12 | 0 | 7 | 2 | 0 | 0 | 0 | 0 | 9 |
| test/language/expressions/subtraction | 18 | 0 | 13 | 1 | 0 | 0 | 0 | 0 | 6 |
| test/language/expressions/super | 71 | 0 | 10 | 9 | 0 | 0 | 0 | 0 | 4 |
| test/language/expressions/tagged-template | 0 | 0 | 0 | 22 | 0 | 0 | 0 | 0 | 5 |
| test/language/expressions/template-literal | 26 | 0 | 0 | 15 | 0 | 0 | 0 | 16 | 0 |
| test/language/expressions/this | 0 | 0 | 2 | 1 | 0 | 0 | 1 | 1 | 1 |
| test/language/expressions/typeof | 5 | 0 | 6 | 1 | 0 | 0 | 2 | 0 | 2 |
| test/language/expressions/unary-minus | 7 | 0 | 4 | 1 | 0 | 0 | 0 | 0 | 2 |
| test/language/expressions/unary-plus | 8 | 0 | 6 | 2 | 0 | 0 | 0 | 0 | 1 |
| test/language/expressions/unsigned-right-shift | 22 | 0 | 15 | 1 | 0 | 0 | 0 | 0 | 7 |
| test/language/expressions/void | 5 | 0 | 3 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/expressions/yield | 55 | 0 | 2 | 1 | 0 | 0 | 0 | 3 | 2 |
| test/language/function-code | 79 | 0 | 21 | 6 | 0 | 0 | 2 | 0 | 109 |
| test/language/future-reserved-words | 22 | 0 | 0 | 0 | 0 | 0 | 0 | 26 | 7 |
| test/language/global-code | 0 | 0 | 10 | 7 | 0 | 0 | 6 | 8 | 11 |
| test/language/identifier-resolution | 4 | 0 | 1 | 0 | 0 | 0 | 3 | 0 | 6 |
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
| test/language/module-code | 145 | 0 | 35 | 163 | 0 | 0 | 0 | 160 | 96 |
| test/language/module-code/ambiguous-export-bindings | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 4 | 1 |
| test/language/module-code/import-attributes | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 13 |
| test/language/module-code/namespace | 0 | 0 | 0 | 23 | 0 | 0 | 0 | 0 | 15 |
| test/language/module-code/namespace/internals | 0 | 0 | 0 | 21 | 0 | 0 | 0 | 0 | 15 |
| test/language/module-code/source-phase-import | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/module-code/top-level-await | 133 | 0 | 22 | 67 | 0 | 0 | 0 | 8 | 21 |
| test/language/module-code/top-level-await/syntax | 119 | 0 | 21 | 52 | 0 | 0 | 0 | 5 | 14 |
| test/language/punctuators | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 10 | 0 |
| test/language/reserved-words | 12 | 0 | 0 | 2 | 0 | 0 | 0 | 13 | 0 |
| test/language/rest-parameters | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/source-text | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statementList | 32 | 0 | 0 | 48 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements | 2604 | 0 | 454 | 567 | 0 | 0 | 1 | 819 | 4954 |
| test/language/statements/async-function | 33 | 0 | 1 | 3 | 0 | 0 | 0 | 27 | 10 |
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
| test/language/statements/class | 1015 | 0 | 183 | 236 | 0 | 0 | 0 | 231 | 2754 |
| test/language/statements/class/accessor-name-inst | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/accessor-name-static | 20 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/arguments | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/async-gen-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/statements/class/async-gen-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 99 |
| test/language/statements/class/async-gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/async-gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/async-gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/async-method | 9 | 0 | 4 | 2 | 0 | 0 | 0 | 12 | 5 |
| test/language/statements/class/async-method-static | 13 | 0 | 0 | 2 | 0 | 0 | 0 | 12 | 5 |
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
| test/language/statements/class/definition | 37 | 0 | 5 | 7 | 0 | 0 | 0 | 16 | 0 |
| test/language/statements/class/dstr | 560 | 0 | 104 | 32 | 0 | 0 | 0 | 48 | 1176 |
| test/language/statements/class/elements | 62 | 0 | 2 | 171 | 0 | 0 | 0 | 85 | 1265 |
| test/language/statements/class/elements/async-gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/statements/class/elements/async-gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 79 |
| test/language/statements/class/elements/async-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/elements/async-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| test/language/statements/class/elements/evaluation-error | 5 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/elements/gen-private-method | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/elements/gen-private-method-static | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/elements/private-accessor-name | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 20 |
| test/language/statements/class/elements/private-methods | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/elements/syntax | 11 | 0 | 0 | 5 | 0 | 0 | 0 | 27 | 209 |
| test/language/statements/class/elements/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 27 | 195 |
| test/language/statements/class/elements/syntax/early-errors/delete | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 96 |
| test/language/statements/class/elements/syntax/early-errors/invalid-names | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 28 |
| test/language/statements/class/elements/syntax/valid | 11 | 0 | 0 | 5 | 0 | 0 | 0 | 0 | 14 |
| test/language/statements/class/gen-method | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/statements/class/gen-method-static | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 5 |
| test/language/statements/class/gen-method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/gen-method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/gen-method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/gen-method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/gen-method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/gen-method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/method | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/statements/class/method-static | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 6 | 5 |
| test/language/statements/class/method-static/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/method-static/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/method-static/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/method/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/class/method/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/method/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/class/name-binding | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/strict-mode | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/class/subclass | 58 | 0 | 26 | 14 | 0 | 0 | 0 | 0 | 11 |
| test/language/statements/class/subclass-builtins | 12 | 0 | 7 | 0 | 0 | 0 | 0 | 0 | 17 |
| test/language/statements/class/subclass/builtin-objects | 29 | 0 | 21 | 14 | 0 | 0 | 0 | 0 | 6 |
| test/language/statements/class/subclass/builtin-objects/Array | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/ArrayBuffer | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Boolean | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/DataView | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Date | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Error | 2 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Function | 0 | 0 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/GeneratorFunction | 0 | 0 | 2 | 3 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Map | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/NativeError | 8 | 0 | 4 | 6 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Number | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Object | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Promise | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Proxy | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/RegExp | 0 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Set | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/String | 2 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/Symbol | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/subclass/builtin-objects/TypedArray | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/subclass/builtin-objects/WeakMap | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/subclass/builtin-objects/WeakSet | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/class/super | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/class/syntax | 9 | 0 | 1 | 0 | 0 | 0 | 0 | 3 | 0 |
| test/language/statements/class/syntax/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/statements/const | 85 | 0 | 13 | 11 | 0 | 0 | 0 | 24 | 3 |
| test/language/statements/const/dstr | 70 | 0 | 13 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/statements/const/syntax | 6 | 0 | 0 | 1 | 0 | 0 | 0 | 18 | 0 |
| test/language/statements/continue | 11 | 0 | 0 | 1 | 0 | 0 | 0 | 10 | 2 |
| test/language/statements/debugger | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/do-while | 9 | 0 | 3 | 6 | 0 | 0 | 0 | 15 | 3 |
| test/language/statements/empty | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/expression | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 1 | 0 |
| test/language/statements/for | 261 | 0 | 45 | 19 | 0 | 0 | 0 | 47 | 13 |
| test/language/statements/for-await-of | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1234 |
| test/language/statements/for-in | 1 | 0 | 0 | 45 | 0 | 0 | 0 | 57 | 16 |
| test/language/statements/for-in/dstr | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 32 | 1 |
| test/language/statements/for-of | 447 | 0 | 56 | 94 | 0 | 0 | 0 | 83 | 71 |
| test/language/statements/for-of/dstr | 354 | 0 | 55 | 81 | 0 | 0 | 0 | 56 | 23 |
| test/language/statements/for/dstr | 216 | 0 | 39 | 12 | 0 | 0 | 0 | 18 | 0 |
| test/language/statements/function | 218 | 0 | 56 | 35 | 0 | 0 | 0 | 46 | 96 |
| test/language/statements/function/dstr | 140 | 0 | 26 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/statements/function/early-errors | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |
| test/language/statements/function/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/function/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/function/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/generators | 174 | 0 | 27 | 13 | 0 | 0 | 0 | 32 | 20 |
| test/language/statements/generators/dstr | 140 | 0 | 26 | 8 | 0 | 0 | 0 | 12 | 0 |
| test/language/statements/generators/forbidden-ext | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| test/language/statements/generators/forbidden-ext/b1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 |
| test/language/statements/generators/forbidden-ext/b2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/statements/if | 13 | 0 | 3 | 9 | 0 | 0 | 0 | 35 | 9 |
| test/language/statements/labeled | 0 | 0 | 0 | 5 | 0 | 0 | 0 | 11 | 8 |
| test/language/statements/let | 93 | 0 | 13 | 10 | 0 | 0 | 0 | 25 | 4 |
| test/language/statements/let/dstr | 70 | 0 | 13 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/statements/let/syntax | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 19 | 1 |
| test/language/statements/return | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 10 | 1 |
| test/language/statements/switch | 8 | 0 | 7 | 22 | 0 | 0 | 0 | 54 | 20 |
| test/language/statements/switch/syntax | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 48 | 15 |
| test/language/statements/switch/syntax/redeclaration | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 48 | 15 |
| test/language/statements/throw | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/statements/try | 118 | 0 | 23 | 22 | 0 | 0 | 0 | 26 | 12 |
| test/language/statements/try/dstr | 70 | 0 | 13 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/statements/using | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 80 |
| test/language/statements/using/syntax | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 37 |
| test/language/statements/variable | 78 | 0 | 18 | 23 | 0 | 0 | 1 | 45 | 13 |
| test/language/statements/variable/dstr | 70 | 0 | 13 | 4 | 0 | 0 | 0 | 6 | 4 |
| test/language/statements/while | 9 | 0 | 3 | 7 | 0 | 0 | 0 | 14 | 5 |
| test/language/statements/with | 0 | 0 | 1 | 1 | 0 | 0 | 0 | 5 | 174 |
| test/language/types | 72 | 0 | 5 | 8 | 0 | 0 | 5 | 11 | 12 |
| test/language/types/boolean | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| test/language/types/list | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| test/language/types/null | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| test/language/types/number | 15 | 0 | 3 | 0 | 0 | 0 | 0 | 0 | 3 |
| test/language/types/object | 10 | 0 | 1 | 2 | 0 | 0 | 4 | 0 | 2 |
| test/language/types/reference | 17 | 0 | 1 | 2 | 0 | 0 | 1 | 2 | 6 |
| test/language/types/string | 14 | 0 | 0 | 4 | 0 | 0 | 0 | 6 | 0 |
| test/language/types/undefined | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |
| test/language/white-space | 20 | 0 | 0 | 41 | 0 | 0 | 0 | 6 | 0 |

## Failures and exclusions requiring inspection

| Path | Category | Actual | Expected | Node module |
| --- | --- | --- | --- | --- |
| test/built-ins/Array/from/elements-deleted-after.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/from/source-array-boundary.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/prototype/every/15.4.4.16-7-c-iii-27.js | module-incompatible | throw:{"message":"[11].every(callbackfn) !== true"} (Test262Error) | normal completion | throw:{"message":"[11].every(callbackfn) !== true"} (Test262Error) |
| test/built-ins/Array/prototype/filter/15.4.4.20-9-c-iii-28.js | module-incompatible | throw:{"message":"newArr.length Expected SameValue(«0», «1») to be true"} (Test262Error) | normal completion | throw:{"message":"newArr.length Expected SameValue(«0», «1») to be true"} (Test262Error) |
| test/built-ins/Array/prototype/methods-called-as-functions.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Array/prototype/some/15.4.4.17-7-c-iii-26.js | module-incompatible | throw:{"message":"[11].some(callbackfn) !== true"} (Test262Error) | normal completion | throw:{"message":"[11].some(callbackfn) !== true"} (Test262Error) |
| test/built-ins/Error/prototype/toString/called-as-function.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Function/S15.3_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Function/S15.3_A3_T2.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-177.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-203.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-228.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-256.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-291.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/create/15.2.3.5-4-300.js | module-incompatible | throw:{"message":"Expected a TypeError to be thrown but no exception was thrown at all"} (Test262Error) | normal completion | throw:{"message":"Expected a TypeError to be thrown but no exception was thrown at all"} (Test262Error) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-137.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-188.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperties/15.2.3.7-5-b-216.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-151.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-177.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-202.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-230.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-3-260.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/defineProperty/15.2.3.6-4-625gs.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-10.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-11.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-178.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-179.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-180.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-4.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-5.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-6.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-7.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-8.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptor/15.2.3.3-4-9.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getOwnPropertyDescriptors/tamper-with-global-object.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/getPrototypeOf/15.2.3.2-2-30.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Object/isExtensible/15.2.3.13-2-1.js | module-incompatible | throw:{"message":"Expected true but got false"} (Test262Error) | normal completion | throw:{"message":"Expected true but got false"} (Test262Error) |
| test/built-ins/Object/isExtensible/15.2.3.13-2-29.js | module-incompatible | throw:{"message":"Object.isExtensible(this) !== true"} (Test262Error) | normal completion | throw:{"message":"Object.isExtensible(this) !== true"} (Test262Error) |
| test/built-ins/Object/isFrozen/15.2.3.12-3-1.js | module-incompatible | throw:{"message":"Expected true but got false"} (Test262Error) | normal completion | throw:{"message":"Expected true but got false"} (Test262Error) |
| test/built-ins/Object/isSealed/15.2.3.11-4-1.js | module-incompatible | throw:{"message":"Expected true but got false"} (Test262Error) | normal completion | throw:{"message":"Expected true but got false"} (Test262Error) |
| test/built-ins/Object/S15.2_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/built-ins/Promise/try/avoids-wrap-for-subclass.js | module-incompatible | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) | normal completion | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) |
| test/built-ins/Promise/try/avoids-wrap.js | module-incompatible | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) | normal completion | throw:{"message":"Expected SameValue(«[object Promise]», «[object Promise]») to be true"} (Test262Error) |
| test/built-ins/String/prototype/split/cstm-split-on-boolean-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/split/cstm-split-on-number-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/prototype/split/cstm-split-on-string-primitive.js | fail | throw:{"message":"should not be called"} (Test262Error) | normal completion | normal completion |
| test/built-ins/String/S15.5.1.1_A1_T9.js | module-incompatible | throw:{"message":"#2: toString=function(){return \"__THIS__\";}; __str = String(this); __str === \"__THIS__\". Actual: __str ===undefined"} (Test262Error) | normal completion | throw:{"message":"#2: toString=function(){return \"__THIS__\";}; __str = String(this); __str === \"__THIS__\". Actual: __str ===undefined"} (Test262Error) |
| test/language/comments/S7.4_A1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/comments/S7.4_A2_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/postfix-decrement/S11.3.2_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/postfix-increment/S11.3.1_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/prefix-decrement/S11.4.5_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/prefix-increment/S11.4.4_A2.1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/property-accessors/S11.2.1_A4_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/expressions/this/11.1.1-1.js | module-incompatible | throw:{"message":"Expected SameValue(«undefined», «undefined») to be false"} (Test262Error) | normal completion | throw:{"message":"Expected SameValue(«undefined», «undefined») to be false"} (Test262Error) |
| test/language/expressions/typeof/built-in-exotic-objects-no-call.js | module-incompatible | throw:{"message":"typeof this === \"object\" Expected SameValue(«\"undefined\"», «\"object\"») to be true"} (Test262Error) | normal completion | throw:{"message":"typeof this === \"object\" Expected SameValue(«\"undefined\"», «\"object\"») to be true"} (Test262Error) |
| test/language/expressions/typeof/get-value.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/function-code/10.4.3-1-64-s.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/function-code/10.4.3-1-65-s.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/decl-lex-configurable-global.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/decl-lex-restricted-global.js | module-incompatible | normal completion | throw SyntaxError | normal completion |
| test/language/global-code/decl-lex.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/script-decl-func-err-non-configurable.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/script-decl-lex-restricted-global.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/global-code/unscopables-ignored.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/identifier-resolution/assign-to-global-undefined.js | module-incompatible | throw:error:"TypeError" (TypeError) | throw ReferenceError | throw:error:"TypeError" (TypeError) |
| test/language/identifier-resolution/S11.1.2_A1_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/identifier-resolution/unscopables.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/punctuators/S7.7_A1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/statements/variable/S12.2_A11.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T1.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T2.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T3.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/object/S8.6.2_A5_T4.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
| test/language/types/reference/S8.7.2_A3.js | module-incompatible | throw:error:"TypeError" (TypeError) | normal completion | throw:error:"TypeError" (TypeError) |
