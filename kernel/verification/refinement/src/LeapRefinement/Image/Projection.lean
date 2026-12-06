module

public import LeapRefinement.Image.Bootstrap

/-!
# The decoded projection of an image

`image-interface.md`, "Image representation and observations": the independent traversal of a
whole image. After the directory checks it decodes every record of the name, level, node,
metadata and declaration sections in order, the hinted node ids of `HINTS` and the
`(variable, node)` pairs of `FREE_NAMES` in record order, and the bootstrap registry with its own
cursor (an export base has an empty bootstrap section).

The hinted set and the free-variable cache are data of the projection: the encoder chooses which
nodes are hinted and which node is a variable's canonical one, so the records do not determine
them. The hash tables, the dense declaration index and the bucket layout of the hint index are
functions of the projection; `Image/Decode.lean` requires the bytes to agree with them. Padding,
alignment bytes and pool bytes no record references are not part of the projection and are
unconstrained.
-/

@[expose] public section

namespace Leap.Image

open Leap.SessionTheory

structure ImageProjection where
  keys : Array (KeyView Nat)
  display : Array String
  levels : Array (LevelView Nat)
  nodes : Array (NodeView Nat)
  metadata : Array WireMeta
  decls : Array (RowView Nat)
  count : Nat
  registry : Option RegistryProjection
  hinted : List Nat
  freeNames : List (Nat × Nat)

/-- Decode records `0 … n - 1`. -/
def decodeAll {α : Type} (decode : Nat → Option α) (n : Nat) : Option (Array α) :=
  ((List.range n).mapM decode).map List.toArray

/-- The bytes of section `id`. -/
def sectionBytes (b : ByteArray) (d : Directory) (id : Nat) : Option (List UInt8) :=
  bytesAt b (d.lo id) (d.hi id - d.lo id)

/-- The node ids of the `HINTS` records `(low word, id)`, in record order. -/
def hintIds (b : ByteArray) (d : Directory) : Option (List Nat) :=
  (List.range (d.countOf HINTS)).mapM fun j => u32At b d HINTS (2 * j + 1)

/-- The `(variable, node)` pairs of the `FREE_NAMES` records, in record order. -/
def freeNamePairs (b : ByteArray) (d : Directory) : Option (List (Nat × Nat)) :=
  (List.range (d.countOf FREE_NAMES)).mapM fun j => do
    pure ((← u32At b d FREE_NAMES (2 * j)), (← u32At b d FREE_NAMES (2 * j + 1)))

/-- `decodeProjection`: the directory, then every record of every decoded section. -/
def decodeProjection (f : ImageFormat) (b : ByteArray) : Option ImageProjection := do
  let d ← (loadDirectory f b).toOption
  let keys ← decodeAll (decodeName b d) (d.countOf NAMES)
  let display ← decodeAll (decodeDisplay b d) (d.countOf NAMES)
  let levels ← decodeAll (decodeLevel b d) (d.countOf LEVELS)
  let nodes ← decodeAll (decodeNode b d) (d.countOf NODES)
  let metadata ← decodeAll (decodeMeta b d) (d.countOf META)
  let decls ← decodeAll (decodeDecl b d) (d.countOf DECLS)
  let hinted ← hintIds b d
  let freeNames ← freeNamePairs b d
  let boot ← sectionBytes b d BOOTSTRAP
  let registry ← if f.bootstrap then
      (decodeRegistry boot (d.countOf DECLS) (d.countOf NAMES)).map some
    else if boot = [] then some none else none
  pure ⟨keys, display, levels, nodes, metadata, decls.map (·.2), d.count, registry, hinted, freeNames⟩

end Leap.Image
