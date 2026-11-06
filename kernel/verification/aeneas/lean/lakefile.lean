import Lake
open Lake DSL

require aeneas from git "https://github.com/zksecurity/aeneas-pp" @ "dbe2d8bd7bcaf15f04caa3f50df514dea33f4cc0" / "backends/lean"

package «kernel» {}

@[default_target] lean_lib Kernel
