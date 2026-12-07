module

public import LeapRefinement.EndStatement.ModuleJournal
public import LeapRefinement.Decode
public import ModuleTheory.Cuts

/-!
# The module journal's histories as module cuts

The journal's captured arenas, submitted records and histories as the module theory's cells, record views and
module histories over numeric handles: each handle is its word value, a name key's text is its UTF-8 reading, a row
is the view of its kernel declaration. This is the reading `ModuleWorldFamily` and the exact clauses use; the
session translation of the refinement (`Layered.Session.v`) is the same reading at `U32` handles.
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.SessionTheory Leap.ModuleTheory

/-! ### Cells -/

def keyN : env.NameKey → Option (KeyView Nat)
  | .Root => some .root
  | .Str p s => (strToUTF8? s).map (KeyView.str p.val)
  | .Num p n => some (.num p.val n.val)

def levelN : level_ast.Univ → LevelView Nat
  | .Zero => .zero
  | .Param n => .param n.val
  | .Succ u => .succ u.val
  | .Max a b => .max a.val b.val
  | .IMax a b => .imax a.val b.val

def nodeN : expr_ast.Node → NodeView Nat
  | .Bound i => .bound i.val
  | .Free f => .free f.val
  | .«Sort» l => .sort l.val
  | .Const n us => .const n.val ((UniverseArgs.toList us).map (·.val))
  | .App a b => .app a.val b.val
  | .Lam a b => .lam a.val b.val
  | .Pi a b => .pi a.val b.val
  | .Let a b c => .letE a.val b.val c.val
  | .Proj n i a => .proj n.val i.val a.val
  | .Nat k => .natLit k.val
  | .Str s => .strLit s

/-- Captured arenas as cells over numeric handles. -/
def cellsN (a : CapturedArenas) : Cells Nat where
  nameCount := a.nameCount
  levelCount := a.levelCount
  nodeCount := a.nodeCount
  key i := (a.keys i).bind keyN
  level i := (a.levels i).map levelN
  node i := (a.nodes i).map nodeN

/-! ### Rows and declarations -/

def hintsN : env.Hints → Metalean.Export.Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

def safetyN : declaration.Safety → Metalean.Export.Safety
  | .Safe => .safe
  | .Unsafe => .unsafe
  | .Partial => .partial

def quotKindN : declaration.QuotientKind → Metalean.Export.QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

def kindN : env.Kind → KindView Nat
  | .Axiom => .axiomRow
  | .Definition v h => .definition v.val (hintsN h)
  | .Opaque => .opaqueRow
  | .Inductive np ni ctors rec refl nst all res idx =>
    .former np.val ni.val (ctors.val.map (·.val)) rec refl nst.val (all.val.map (·.val)) res.val idx.val
  | .Constructor p np nf => .ctor p.val np.val nf.val
  | .Recursor np ni nm nmin rules k parent =>
    .recursor np.val ni.val nm.val nmin.val (rules.val.map fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩) k
      parent.val
  | .Quot s => .quotient s

def identityN : env.Identity → IdentityView Nat
  | .Body v th => .body v.val th
  | .Theorem h => .theoremHash h.val
  | .Inductive np ni ctors all nst rec refl uns =>
    .former np.val ni.val (ctors.val.map (·.val)) (all.val.map (·.val)) nst.val rec refl uns
  | .Constructor p np nf uns => .ctor p.val np.val nf.val uns

/-- A kernel declaration as its row. -/
def rowN (d : env.Decl) : RowView Nat where
  «name» := d.«name».val
  params := d.params.val.map (·.val)
  ty := d.ty.val
  kind := kindN d.kind
  unsafeFlag := d.unsafe_
  partialFlag := d.«partial»
  identity := d.identity.map identityN

def sigN (s : declaration.Signature) : SignatureView Nat := ⟨s.«name».val, s.params.val.map (·.val), s.ty.val⟩

def ctorN (c : declaration.Constructor) : SubmittedCtor Nat := ⟨sigN c.signature, c.fields.val, c.unsafe_⟩

def formerN (t : declaration.Inductive) : SubmittedFormer Nat :=
  ⟨sigN t.signature, t.indices.val, t.constructors.val.map ctorN, t.unsafe_⟩

def defN (d : declaration.MutualDefinition) : SubmittedDef Nat := ⟨sigN d.signature, d.value.val, hintsN d.hints⟩

/-- A submitted declaration as its view. -/
def declN : declaration.Declaration → DeclView Nat
  | .Axiom sig u => .axiomRow (sigN sig) u
  | .Definition sig v h s => .definition ⟨sigN sig, v.val, hintsN h⟩ (safetyN s)
  | .Theorem sig v => .theoremRow (sigN sig) v.val
  | .Opaque sig v u => .opaqueRow (sigN sig) v.val u
  | .Inductive blk => .block blk.params.val (blk.types.val.map formerN)
  | .Quotient sig k => .quotient (sigN sig) (quotKindN k)
  | .MutualDefinitions defs s => .mutualDefs (defs.val.map defN) (safetyN s)

/-- A submitted record as its view. -/
def recordN (q : SubmittedRecord) : RecordView Nat where
  epoch := q.epoch
  eventIdx := q.captured.eventIdx
  submitted := declN q.captured.decl
  before := cellsN q.captured.preArenas
  expectedNames := q.captured.expectedNames.map (·.val)
  submittedSafe := q.captured.submittedSafe
  rows := q.rows.rows.map fun x => (x.1.val, rowN x.2)
  removed := q.rows.removed.map (·.val)
  after := cellsN q.rows.postArenas

/-! ### Histories -/

/-- A session history as a module history: its records pushed in order above its fresh root. -/
def historyN : HistoryCut → Leap.ModuleTheory.ModuleHistory Nat
  | .fresh e => .fresh e
  | .snoc h q => .submitted (historyN h) (recordN q)

end Leap.EndStatement
