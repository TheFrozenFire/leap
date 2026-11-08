# es-toolkit contracts

The sources are pinned to [toss/es-toolkit at `c70e15eab45a4b6e34a3c29041ded945266a20d7`](https://github.com/toss/es-toolkit/tree/c70e15eab45a4b6e34a3c29041ded945266a20d7). [LICENSE](LICENSE) preserves the MIT notice. The semantic links and contracts apply to the adapted sources in this directory.

| Upstream source | Local source | Source patches | Proved property |
| --- | --- | --- | --- |
| `src/math/sum.ts` | [sum.ts](sum.ts) | Contract tags. | An empty input sums to `0`. |
| `src/math/mean.ts` | [mean.ts](mean.ts) | Contract tags. | An empty input has mean `NaN`, using the verified imported `sum`. |
| `src/compat/array/sortedIndex.ts` | [sortedIndex.ts](sortedIndex.ts) | Extract the numeric fast path; specialize the overloads and `ArrayLike` argument to dense `number[]`; remove imports, the null-input return and the general `sortedIndexBy` branch; replace the fast-path guards with preconditions; remove the redundant null/symbol tests and `as any` assertion on a numeric element; add contract tags. The loop, midpoint `(low + high) >>> 1`, comparisons and updates are preserved. | For a sorted NaN-free array of at most `2147483647` elements and a non-NaN value, return an index in `0..length` with every earlier element strictly smaller and every subsequent element at least the value. This is the least insertion index, including duplicate values, infinities and either signed zero. |

[`EsToolkit/SortedIndex.lean`](../EsToolkit/SortedIndex.lean) invokes `verify_ts` and proves the residual preservation obligation by transitivity of the input's order. Initialization, termination, all three postconditions and the contract theorem are generated. The theorem concerns the numeric fast path; it makes no claim about the general ordering of null, undefined, symbols or NaN in the upstream overloads.

Run `lake build EsToolkit` from `typescript/examples` to check the proofs. With an unmodified upstream checkout at the pin, `node estoolkit/check.mjs /path/to/es-toolkit` compares the adapted function with the complete upstream implementation on 5,544 input/value pairs and checks the insertion-order property. These execution checks support the source adaptation; the Lean contract is universally quantified over the stated domain.
