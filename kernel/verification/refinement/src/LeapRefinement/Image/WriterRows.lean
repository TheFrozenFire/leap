module

public import LeapRefinement.Image.Decode
public import LeapRefinement.Image.Catalogue
public import LeapRefinement.Decode
public import LeapRefinement.Image.WriterSource
public import LeapRefinement.Image.LoaderAgrees

/-!
# The rows a fresh image writer encodes

The rows of an input as the fresh branch of the encoder writes them, read off the input's arenas: the name keys
and display strings of its name arenas, the levels of its universe arena and the nodes of its term store, each in
handle order; its declarations, whose lookups the image's records reproduce at every key; its group count; and no
registry. `WriterRows input r` says that decoded rows `r` are these.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Leap.EndStatement Leap.SessionTheory

/-- The cells of an arena in handle order. -/
noncomputable def arenaList {α : Type} (a : Kernel.verified_arena.Arena α) : List (Option α) :=
  (List.range (arenaLen a)).map (arenaCell a)

/-- A name key as its view: the text of a string component as UTF-8, a numeric component as its value. -/
def keyView : Kernel.env.NameKey → Option (KeyView Nat)
  | .Root => some .root
  | .Str p s => (String.fromUTF8? ⟨(s.val.map (·.val.toUInt8)).toArray⟩).map (.str p.val ·)
  | .Num p n => some (.num p.val n.val)

/-- A level as its view. -/
def levelView : Kernel.level_ast.Univ → LevelView Nat
  | .Zero => .zero
  | .Param n => .param n.val
  | .Succ a => .succ a.val
  | .Max a b => .max a.val b.val
  | .IMax a b => .imax a.val b.val

/-- The universe arguments of a constant node. -/
def universeArgs (us : Kernel.expr_ast.universe_args.UniverseArgs) : List Nat :=
  match us with
  | none => []
  | some v => v.val.map (·.val)

/-- A node as its view. -/
def nodeView : Kernel.expr_ast.Node → Option (NodeView Nat)
  | .Bound i => some (.bound i.val)
  | .Free i => some (.free i.val)
  | .«Sort» l => some (.sort l.val)
  | .Const c us => some (.const c.val (universeArgs us))
  | .App f a => some (.app f.val a.val)
  | .Lam t b => some (.lam t.val b.val)
  | .Pi t b => some (.pi t.val b.val)
  | .Let t v b => some (.letE t.val v.val b.val)
  | .Proj s i a => some (.proj s.val i.val a.val)
  | .Nat n => some (.natLit n.val)
  | .Str s => some (.strLit s)

/-- A display string as text. -/
def displayView (s : Str) : Option String := String.fromUTF8? ⟨(s.val.map (·.val.toUInt8)).toArray⟩

/-- The decoded rows `r` are the rows the fresh writer encodes from `input`. -/
structure WriterRows (input : Kernel.parse.Input) (r : ImageRows) : Prop where
  keys : (arenaList input.env.name_keys).map (·.bind keyView) = r.keys.toList.map some
  display : (arenaList input.env.names).map (·.bind displayView) = r.display.toList.map some
  levels : (arenaList input.t.u.levels).map (·.map levelView) = r.levels.toList.map some
  nodes : (arenaList input.t.scope.nodes).map (·.bind nodeView) = r.nodes.toList.map some
  decls : ∀ k : U32, observe (lookupDeclInMap input.env.decls k) =
    match r.decls.find? (·.name = k.val) with
    | some row => match declK row with
      | some d => .present d
      | none => .nonreturn
    | none => .absent
  count : r.count = input.count.val
  registry : r.registry = none

/-- The fresh branch of `encode`, under the premises of `FreshWriter`, writes a stream that `decode` reads as the
rows it encoded from its input. This is the writer's half of the flat external-bytes premise (`discharge.md`,
"image `decode` on a written stream"). -/
def WriterDecodes : Prop :=
  ∀ {W : Type} (wi : Kernel.core.io.write.Write W) (si : Kernel.core.io.seek.Seek W) (abs : W → FileSink)
    (input : Kernel.parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    SinkFollows wi si abs → UncachedReadLaw → DeclVisitLaw →
    _root_.flat.fingerprint = Result.ok fp → WriterInputOK input → ArenaFamilies input →
    Kernel.snapshot.encode.shared_base_image input = Result.ok none →
    Kernel.snapshot.encode.encode wi si input (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    ∃ r, decode (formatOf source fp) (bytesOfL (abs w).bytes) = some r ∧ WriterRows input r

end Leap.Image
