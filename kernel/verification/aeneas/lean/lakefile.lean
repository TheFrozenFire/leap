import Lake
open Lake DSL

require aeneas from git "https://github.com/zksecurity/aeneas-pp" @ "96df62c69908a858dea189cd05dfe8b3d83caaf3" / "backends/lean"

package «kernel» {}

@[default_target] lean_lib Kernel
