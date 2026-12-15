#!/usr/bin/env bash
# End-to-end verification of `leap build`'s warm build daemon and `module` early cutoff:
# - Subcase 2a (proof-body + comment/range shift): downstream `module` files repack inline (`cutoff: true`) without elaborating or kernel checking.
# - Subcase 2b (private helper added, changing `Section::Kernel` while keeping `publicHash`): downstream `module` files recheck in kernel without elaborating.
# - Soundness: `import all`, `sorry` (public axioms), `@[expose]` def edits, and non-`module` files rebuild downstream importers from source.
# - Revert cleanly returns to exact cached state without stale artifacts.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/elab/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/remote/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
export HOME=$work/home
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -s "$scratch/deps/leap/$name" "$base.$$" && mv -T "$base.$$" "$base"

proj=$work/proj
mkdir -p "$proj/Proj"
cp "$here/root/lean-toolchain" "$proj/lean-toolchain"
cat > "$proj/lakefile.lean" <<'EOF'
import Lake
open Lake DSL

package proj

@[default_target]
lean_lib Proj where
  globs := #[.submodules `Proj]
EOF

python3 - "$leap" "$proj" <<'PY'
import json, os, subprocess, sys

leap, proj = sys.argv[1], sys.argv[2]

def write(rel, text):
    with open(os.path.join(proj, rel), "w") as f:
        f.write(text)

write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by
  rfl
""")

for i in range(1, 11):
    prev = f"public import Proj.Mod{i-1}\n" if i > 1 and i % 5 != 1 else ""
    write(f"Proj/Mod{i}.lean", f"""module
public import Proj.Hub
{prev}
public theorem mod{i}_thm (n : Nat) : n + 0 = n := mainThm n
public theorem mod{i}_check : transparentVal = 42 := rfl
""")

write("Proj/AllUser.lean", """module
import all Proj.Hub

theorem all_uses_unexposed : exposedVal = 10 := rfl
""")

write("Proj/Plain.lean", "theorem plainThm : 1 + 1 = 2 := rfl\n")
write("Proj/PlainUser.lean", "import Proj.Plain\ntheorem plainUserThm : 1 + 1 = 2 := plainThm\n")

def build(label, expect_ok=True):
    p = subprocess.run(["leap", "build"], executable=leap, cwd=proj, capture_output=True, text=True)
    if expect_ok and p.returncode != 0:
        sys.stderr.write(f"early-cutoff: {label} failed ({p.returncode})\n{p.stdout}\n{p.stderr}\n")
        sys.exit(1)
    if not expect_ok and p.returncode == 0:
        sys.stderr.write(f"early-cutoff: {label} unexpectedly succeeded\n{p.stdout}\n")
        sys.exit(1)
    rows = {}
    with open(os.path.join(proj, ".lake/leap/build/status.jsonl")) as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                rows[r["module"]] = r
    return rows

# 1. Cold build
r1 = build("initial build")
hub_pub = r1["Proj.Hub"]["publicHash"]
hub_kern = r1["Proj.Hub"]["kernelHash"]

# 2. No-op build must be 100% cached
r_noop = build("no-op build")
assert all(r.get("cached") is True for r in r_noop.values()), "no-op build should be fully cached"

# 3. Subcase 2a: proof-body edit + comment shifting DeclRanges
write("Proj/Hub.lean", """module

-- Shift all declaration ranges down by two lines.
-- Second comment line.

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by
  rfl
""")
r2a = build("Subcase 2a proof-body edit")
assert r2a["Proj.Hub"]["publicHash"] == hub_pub
assert r2a["Proj.Hub"]["kernelHash"] == hub_kern
assert not r2a["Proj.Hub"].get("cached")
assert not r2a["Proj.AllUser"].get("cached"), "import all must rebuild from source"
for i in range(1, 11):
    assert r2a[f"Proj.Mod{i}"].get("cutoff") is True, f"Proj.Mod{i} should repack inline"

# 4. Subcase 2b: private theorem added (changes kernel section, keeps publicHash)
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42

private theorem privHelper : 3 + 3 = 6 := rfl
def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := by
  have h : n + 0 = n := Nat.add_zero n
  exact h

public theorem secondThm : 2 + 2 = 4 := by
  rfl
""")
r2b = build("Subcase 2b private theorem edit")
assert r2b["Proj.Hub"]["publicHash"] == hub_pub
assert r2b["Proj.Hub"]["kernelHash"] != hub_kern
assert not r2b["Proj.AllUser"].get("cached"), "import all must rebuild from source"
for i in range(1, 11):
    assert r2b[f"Proj.Mod{i}"].get("cached") is True, f"Proj.Mod{i} should kernel-recheck without elaborating"

# 5. Soundness: introducing sorry changes exportedAxiomsExt -> invalidates downstream modules
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := by sorry

public theorem secondThm : 2 + 2 = 4 := by rfl
""")
r_sorry = build("sorry invalidation")
assert r_sorry["Proj.Hub"]["publicHash"] != hub_pub
for i in range(1, 11):
    assert not r_sorry[f"Proj.Mod{i}"].get("cached"), f"Proj.Mod{i} must rebuild after sorry"

# 6. Soundness: changing @[expose] def invalidates and fails downstream modules
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 99

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by rfl
""")
r_exp = build("@[expose] invalidation", expect_ok=False)
assert r_exp["Proj.Mod1"]["status"] == "failed"

# 7. Revert cleanly returns to valid state
write("Proj/Hub.lean", """module

public def exposedVal : Nat := 10
@[expose] public def transparentVal : Nat := 42

def secretHelper (n : Nat) : Nat := n + 1

public theorem mainThm (n : Nat) : n + 0 = n := Nat.add_zero n

public theorem secondThm : 2 + 2 = 4 := by rfl
""")
build("revert Hub.lean")

# 8. Soundness: non-module file edit must rebuild downstream importer
write("Proj/Plain.lean", "theorem plainThm : 1 + 1 = 2 := by have h : 1 + 1 = 2 := rfl; exact h\n")
r_plain = build("non-module rebuild")
assert not r_plain["Proj.PlainUser"].get("cached"), "non-module importer must rebuild"

print("leap-build early-cutoff: pass")
PY
