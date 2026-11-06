import Lake
open Lake DSL

require aeneas from git "https://github.com/zksecurity/aeneas-pp" @ "4680c1d27c1180f99ac81504cce42bf464a7ffe0" / "backends/lean"

package «kernel» {}

@[default_target] lean_lib Kernel
