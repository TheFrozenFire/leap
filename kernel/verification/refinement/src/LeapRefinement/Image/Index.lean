module

public import LeapRefinement.Image.Hash
public import LeapRefinement.Image.Projection

/-!
# Index integrity

`image-interface.md`, `IndexIntegrity f bytes V`: the derived sections of an image agree with the projection they
index, at every key, absent keys included.

* `NAME_TABLE` resolves a name key to the handle of the `NAMES` record holding it and `LEVEL_TABLE` a level view to
  the `LEVELS` record holding it; the keys of those records are pairwise distinct (the format is hash-consed; the
  reader does not check this).
* `DISPLAY_TABLE` resolves a display string to the least `NAMES` handle with that display; displays repeat.
* `DECL_INDEX` resolves a declaration key to the `DECLS` record of that key; the records' keys are strictly
  increasing.
* `HINT_TABLE` and `HINTS` are the hint index of the hinted nodes `V.hinted`: each is a node of the image with a
  bucket key, and the candidates of every probe are exactly the hinted nodes of the probe's bucket whose
  fingerprint has the probe's low word, ordered by fingerprint and then newest node first.
* `FREE_NAMES` is `V.freeNames`: free-variable nodes of distinct variables, in increasing node order.

The probe of each hash table, its bound and its absent outcome are those of `Image/Hash.lean`.

This file defines part of the format that the end statement's external-bytes premise reads (`decode` of
`ideas/kernel-end-statement.md` §4.1 for this format). It is statement text: a change to it is an interface change
and needs both reviewers' signatures.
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

/-- The candidates the format gives a probe of `node` with fingerprint `hash` over a projection's hinted nodes:
those whose bucket key is the probe's and whose fingerprint has the probe's low word, by fingerprint, then newest
node first. -/
def hintSpec (V : ImageProjection) (node : NodeView Nat) (hash : Nat) : List Nat :=
  match hintKey V.nodes.size V.keys.size node with
  | none => []
  | some k =>
    let matching := V.hinted.filterMap fun id =>
      match V.nodes[id]? with
      | some n =>
        if hintKey V.nodes.size V.keys.size n = some k ∧ (nodeFingerprint n).toNat % 2 ^ 32 = hash % 2 ^ 32 then
          some ((nodeFingerprint n).toNat, id)
        else none
      | none => none
    (matching.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2))).map (·.2)

/-- The source row of declaration key `k`. -/
def sourceDecl (V : ImageProjection) (k : Nat) : Readback (RowView Nat) :=
  match V.decls.find? (·.name = k) with
  | some row => .present row
  | none => .absent

/-- `IndexIntegrity f bytes V`: every derived section of the image agrees with the projection `V`. -/
def IndexIntegrity (f : ImageFormat) (b : ByteArray) (V : ImageProjection) : Prop :=
  ∃ d, loadDirectory f b = .ok d ∧
    V.keys.toList.Nodup ∧ V.levels.toList.Nodup ∧ V.decls.toList.Pairwise (fun r s => r.name < s.name) ∧
    (∀ k, lookupName b d k = firstIndex V.keys (· = k)) ∧
    (∀ s, lookupDisplay b d s = firstIndex V.display (· = s)) ∧
    (∀ u, lookupLevel b d u = firstIndex V.levels (· = u)) ∧
    (∀ k, baseDecl b d k = sourceDecl V k) ∧
    (∀ id ∈ V.hinted, ∃ n, V.nodes[id]? = some n ∧ (hintKey V.nodes.size V.keys.size n).isSome) ∧
    (∀ node hash, hintCandidates b d node hash = some (hintSpec V node hash)) ∧
    V.freeNames.Pairwise (fun p q => p.2 < q.2 ∧ p.1 ≠ q.1) ∧
    (∀ p ∈ V.freeNames, V.nodes[p.2]? = some (.free p.1))

end Leap.Image
