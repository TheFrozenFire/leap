module

public import LeapRefinement.Image.Hash
public import LeapRefinement.Image.Projection

/-!
# Index integrity

`image-interface.md`: the stored indices of an image agree with the source lookups in its
decoded projection at every key, absent keys included. The name and level tables resolve a key to
its unique handle; the display table resolves a string to the least handle with that display (the
writer's table inserts every name in order, so on a repeated display the probe meets the earliest
first); the dense declaration index resolves a declaration key to its row. Hint candidates may
miss but each refers to a node of the image; each cached free-variable node is that variable.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

/-- The first index satisfying `p`, as a lookup result. -/
def firstIndex {α : Type} (xs : Array α) (p : α → Bool) : Readback Nat :=
  match xs.findIdx? p with
  | some j => .present j
  | none => .absent

/-- `hint_index::key`: the bucket of a node in an index over `nodes` nodes and `names` names. -/
def hintKey (nodes names : Nat) : NodeView Nat → Option Nat
  | .app f _ | .lam f _ | .pi f _ | .letE f _ _ | .proj _ _ f => if f < nodes then some f else none
  | .const c _ => if c < names ∧ nodes + c < 2 ^ 32 then some (nodes + c) else none
  | _ => if nodes + names < 2 ^ 32 then some (nodes + names) else none

/-- `bucket_start`: the first record of `bucket` whose low word is not below `low`. -/
def bucketStart (low : Nat) (bucket : List (Nat × Nat)) : Nat :=
  (bucket.takeWhile fun r => r.1 < low).length

/-- `HintIndex::candidates`: the ids of the bucket's records with the fingerprint's low word, in
order. Out-of-range directory entries give no candidates. -/
def hintCandidates (b : ByteArray) (d : Directory) (node : NodeView Nat) (hash : Nat) :
    Option (List Nat) := do
  let records ← u32Slice b d HINTS 0 (2 * d.countOf HINTS)
  let pairs := (List.range (d.countOf HINTS)).filterMap fun j =>
    (records[2 * j]?).bind fun lo => (records[2 * j + 1]?).map fun id => (lo, id)
  let low := hash % 2 ^ 32
  match hintKey (d.countOf NODES) (d.countOf NAMES) node with
  | none => pure []
  | some k =>
    match u32At b d HINT_TABLE k, u32At b d HINT_TABLE (k + 1) with
    | some lo, some hi =>
      if lo ≤ hi ∧ hi ≤ d.countOf HINTS then
        let bucket := (pairs.drop lo).take (hi - lo)
        pure (((bucket.drop (bucketStart low bucket)).takeWhile fun r => r.1 = low).map (·.2))
      else pure []
    | _, _ => pure []

/-- The free-variable cache: `(variable, node)` pairs in order. -/
def freeNames (b : ByteArray) (d : Directory) : Option (List (Nat × Nat)) := do
  let ws ← u32Slice b d FREE_NAMES 0 (2 * d.countOf FREE_NAMES)
  (List.range (d.countOf FREE_NAMES)).mapM fun j => do pure ((← ws[2 * j]?), (← ws[2 * j + 1]?))

/-- The source row of declaration key `k`. -/
def sourceDecl (V : ImageProjection) (k : Nat) : Readback (RowView Nat) :=
  match V.decls.find? (·.name = k) with
  | some row => .present row
  | none => .absent

/-- `IndexIntegrity f bytes V`: every stored index resolves every key as the projection does, and
every forced index and range decodes. -/
def IndexIntegrity (f : ImageFormat) (b : ByteArray) (V : ImageProjection) : Prop :=
  ∃ d, loadDirectory f b = .ok d ∧
    (∀ k, lookupName b d k = firstIndex V.keys (· = k)) ∧
    (∀ s, lookupDisplay b d s = firstIndex V.display (· = s)) ∧
    (∀ u, lookupLevel b d u = firstIndex V.levels (· = u)) ∧
    (∀ k, baseDecl b d k = sourceDecl V k) ∧
    (∀ node hash, ∃ ids, hintCandidates b d node hash = some ids ∧ ∀ id ∈ ids, id < V.nodes.size) ∧
    (∃ pairs, freeNames b d = some pairs ∧
      ∀ p ∈ pairs, V.nodes[p.2]? = some (.free p.1))

end Leap.Image
