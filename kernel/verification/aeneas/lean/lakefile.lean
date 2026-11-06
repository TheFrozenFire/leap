import Lake
open Lake DSL

require aeneas from git "https://github.com/zksecurity/aeneas-pp" @ "474a5269c242686d7f46517753182291bd38dfc6" / "backends/lean"

package «kernel» {}

@[default_target] lean_lib Kernel
