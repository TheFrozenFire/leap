# Verification friction

| Source feature | Effect on verification | Supported treatment or remaining requirement |
| --- | --- | --- |
| `sortedIndex` uses `(low + high) >>> 1`. | The midpoint requires the unsigned shift's actual Number semantics and a bound preventing wraparound. | `JS.Shallow.iushr1` and its semantic link cover integral operands in `0..2^32-1`; the input length bound establishes the guard at every iteration. |
| `sortedIndex` branches on the midpoint's comparison. | Preservation needs order transitivity between an arbitrary index, the midpoint and the searched value. | One hand proof of the generated preservation obligation uses `sorted_le` and Number comparison lemmas; the other obligations are automatic. |
| `chunk` and `unzip` return arrays containing arrays. | The shallow type universe represents primitive arrays and record arrays, with primitive record fields. It cannot represent these results or their nested mutable allocations. | Nested-array representations, ownership and allocation links are required for reconstruction contracts. |
| `partition` and `difference` use predicate callbacks or array membership/filtering. | Arbitrary callbacks and these array methods have no shallow semantic links. Specializing the callback or replacing the algorithm would change the source under verification. | Callback contracts and verified array-method links are required for stable complementary-subsequence or membership contracts. |

The `for-of` contract ghost `iteration` counts consumed elements, which makes a prefix-copy specification expressible. Its preservation proof uses the standard array extraction/push identity; symbolic execution still leaves this obligation residual. The iterator frontend assigns an enclosing mutable scalar and pins the traversed array; declarations in iterator heads and nested iterators need additional semantic links.
