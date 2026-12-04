# Macro-scope parity

Leap's native elaboration allocates a different number of macro scopes than Lean's inside a declaration's quotation context, so hygienic names made later in the same declaration get other `_hyg.N` numbers than stock's. Macro-scope counters are not a compatibility goal: names that differ only here pair up under the auxiliary renaming.

## Goals

Compatibility: byte-equal hygienic names, so that stock `.olean` files mentioning them mix and features that need equal names across stock and leap work.

## Sketch

Match Lean's `withFreshMacroScope`, `mkFreshIdent` and `mkFreshBinderName` allocation in leap's native structure and do-notation elaboration. Where the counts differ today:

- Structure elaboration allocates about one scope more per field, plus one.
- Elaborating a derived `FromJson` instance (a `do` with `←`) allocates 8 scopes against Lean's 19.

Repro:

```lean
import Lean
open Lean
macro "mk2" : command => `(structure P2 where a : Nat deriving FromJson, ToJson)
mk2
```

Stock names the instance `instToJsonP2._@.M.<ctx>._hygCtx._hyg.29`, leap `_hyg.20`. With one field and only `ToJson`: stock 10, leap 12; with two fields: stock 12, leap 15.

Cost today: `ProofWidgets.Component.Basic`'s and `ImportGraph.Widget.Collapsible`'s `RpcEncodable` `enc` mention `instToJsonRpcEncodablePacket._@…_hyg.N`, where leap and stock disagree on N; that is 3 of Mathlib's stock-olean refusals under the mixing rule.

## Builds on

The mixing rule for stock `.olean` files ([`leap build`](leap-build.md)).

## Open questions

- Which other native elaborators allocate scopes differently? Diffing full constant names (macro scopes included) between stock `lean` and `leap lean` over macro-generated declarations finds them.
