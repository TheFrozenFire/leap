import Lake
open Lake DSL

require aeneas from git "https://github.com/zksecurity/aeneas-pp" @ "6ada8662aa87925b2ef5306aac1a862c5369f736" / "backends/lean"

package «kernel» {}

@[default_target] lean_lib Kernel
