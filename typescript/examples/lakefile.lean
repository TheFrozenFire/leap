import Lake
open Lake DSL

package «ts-examples»

require «js-semantics» from "../semantics"

input_dir sortingSources where
  path := "sorting"
  text := true

input_dir generatedSources where
  path := "generated"
  text := true

input_dir theAlgorithmsSources where
  path := "thealgorithms"
  text := true

input_file generator where
  path := "../parse/verify.ts"
  text := true

input_file parser where
  path := "../parse/ts2ast.ts"
  text := true

input_file serializer where
  path := "../parse/serialize.mjs"
  text := true

@[default_target]
lean_lib Sorting where
  extraDepTargets := #[`sortingSources, `generator, `parser, `serializer]

lean_lib Generated where
  extraDepTargets := #[`generatedSources, `generator, `parser, `serializer]

@[default_target]
lean_lib GeneratedProperties

lean_lib Lib where
  weakLeanArgs := #["-j1"]

@[default_target]
lean_lib TheAlgorithms where
  weakLeanArgs := #["-j1"]
  extraDepTargets := #[`theAlgorithmsSources, `generator, `parser, `serializer]

input_dir shallowSources where
  path := "thealgorithms/shallow"
  text := true

input_file shallowGenerator where
  path := "../parse/shallow.ts"
  text := true

lean_lib TheAlgorithmsShallow where
  weakLeanArgs := #["-j1"]
  extraDepTargets := #[`shallowSources, `shallowGenerator, `parser, `serializer]

lean_lib TheAlgorithmsShallowProofs where
  weakLeanArgs := #["-j1"]
