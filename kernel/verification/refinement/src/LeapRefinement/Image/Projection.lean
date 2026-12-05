module

public import LeapRefinement.Image.Bootstrap

/-!
# The decoded projection of an image

`image-interface.md`, "Image representation and observations": the independent traversal of a
whole image. After the directory checks it decodes every record of the name, level, node,
metadata and declaration sections in order, and the bootstrap registry with its own cursor (an
export base has an empty bootstrap section). Raw bytes, padding, the hash and hint tables and the
free-name cache are not part of the projection; the indexed observers check them.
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

/-- Decode records `0 … n - 1`. -/
def decodeAll {α : Type} (decode : Nat → Option α) (n : Nat) : Option (Array α) :=
  ((List.range n).mapM decode).map List.toArray

/-- The bytes of section `id`. -/
def sectionBytes (b : ByteArray) (d : Directory) (id : Nat) : Option (List UInt8) :=
  bytesAt b (d.lo id) (d.hi id - d.lo id)

/-- `decodeProjection`: the directory, then every record of every decoded section. -/
def decodeProjection (f : ImageFormat) (b : ByteArray) : Option ImageProjection := do
  let d ← (loadDirectory f b).toOption
  let keys ← decodeAll (decodeName b d) (d.countOf NAMES)
  let display ← decodeAll (decodeDisplay b d) (d.countOf NAMES)
  let levels ← decodeAll (decodeLevel b d) (d.countOf LEVELS)
  let nodes ← decodeAll (decodeNode b d) (d.countOf NODES)
  let metadata ← decodeAll (decodeMeta b d) (d.countOf META)
  let decls ← decodeAll (decodeDecl b d) (d.countOf DECLS)
  let boot ← sectionBytes b d BOOTSTRAP
  let registry ← if f.bootstrap then
      (decodeRegistry boot (d.countOf DECLS) (d.countOf NAMES)).map some
    else if boot = [] then some none else none
  pure ⟨keys, display, levels, nodes, metadata, decls.map (·.2), d.count, registry⟩

end Leap.Image
