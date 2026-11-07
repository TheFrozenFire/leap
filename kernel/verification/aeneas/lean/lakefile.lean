import Lake
open Lake DSL

require aeneas from git "https://github.com/zksecurity/aeneas-pp" @ "6ada8662aa87925b2ef5306aac1a862c5369f736" / "backends/lean"
require «con-leche» from git "https://github.com/leanprover/con-leche" @ "e3fd221f1e43826653e210ff725fb2cc3e0d93f0"

package «kernel» {}

@[default_target] lean_lib Kernel

/-- The correctness proof of the translated kernel: every module under `Proof/`. -/
@[default_target] lean_lib Proof where
  globs := #[.andSubmodules `Proof]
