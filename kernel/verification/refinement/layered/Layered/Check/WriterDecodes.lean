import Layered.Check.WriterInputs
import Layered.Check.InternName
import Layered.Terms.Store
import LeapRefinement.Image.WriterRows

/-!
# The fresh writer's stream decodes to its rows

`WriterDecodes`: the fresh branch of `encode` with an empty bootstrap registry, over an input whose tables hold the
checker's invariants (`WriterTablesOK`), writes a stream that `decode` reads as the rows it encoded from its input
(`WriterRows`). Its input is the one `snapshot::create` writes (`snapshot.rs:85–97`), whose tables are in memory.

Each premise is what one part of `DerivedAgree` reads from the input:
- the term store's invariant (`TermStoreOK`) gives `MetadataAgrees`: every node unfolds, its level handles are in
  range, its metadata is exact and a monomorphic node mentions closed levels;
- `FreeNamesOK` gives the free-variable section, which `write_nodes` fills from `free_names`
  (`snapshot/encode.rs:308–311`), and the distinct variables of the node cells;
- `NameTablesOK` gives distinct name keys and parallel name and key arenas;
- every declaration's key is a name handle, so the dense declaration index covers it;
- `NamesUTF8` gives the texts of the decoded names.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

/-- The writer's input tables as the checker keeps them: the term store over the level arena and its free-variable
table, the name tables with UTF-8 texts, and the declarations in memory, each at the handle of a name. -/
structure WriterTablesOK (input : parse.Input) : Prop where
  terms : Layered.Terms.TermStoreOK input.t.u.levels input.t.scope
  freeNames : Layered.Terms.FreeNamesOK input.t.scope
  names : NameTablesOK input.env
  utf8 : Leap.Image.NamesUTF8 input
  declsMem : input.env.decls.flat = none
  declNames : ∀ k d, lookupDeclInMap input.env.decls k = Result.ok (some d) → k.val < arenaLen input.env.names

/-- The fresh branch of `encode` with an empty bootstrap registry, under the host laws of `FreshWriter`, over a writer
input whose tables hold the checker's invariants, writes a stream that `decode` reads as the rows it encoded. -/
def WriterDecodes : Prop :=
  ∀ {W : Type} (wi : core.io.write.Write W) (si : core.io.seek.Seek W) (abs : W → Leap.Image.FileSink)
    (input : parse.Input) (source : U64 × U64) (w0 w : W) {fp : U64},
    Leap.Image.SinkFollows wi si abs → Leap.Image.UncachedReadLaw → Leap.Image.DeclVisitLaw →
    _root_.flat.fingerprint = Result.ok fp → Leap.Image.WriterInputOK input → WriterTablesOK input →
    snapshot.encode.shared_base_image input = Result.ok none →
    snapshot.encode.encode wi si input (Slice.from [] (by simp)) source w0 = Result.ok (.Ok w) →
    ∃ r, Leap.Image.decode (Leap.Image.formatOf source fp) (Leap.Image.bytesOfL (abs w).bytes) = some r ∧
      Leap.Image.WriterRows input r

end Layered.Check
