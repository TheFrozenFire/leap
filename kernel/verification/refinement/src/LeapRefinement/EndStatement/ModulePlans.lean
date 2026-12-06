module

public import LeapRefinement.EndStatement.ModuleGraph

/-! # Eligible writers and installation sources

`ideas/kernel-soundness/module-interface.md`, "Dependency byte binding in a selection" (the Lean block
defining `Eligible`, `InstallSource`, `recordedBytes`, `Residual`) and the sentence on `Eligible` in
"Evidence plans, external sources and replay": "`Eligible w a` compares exact byte buffers, the pinned format
and checking identity, and corresponding qualified dependency addresses. … The index `w.event < a.event` is
part of eligibility."

The paper projects `bytes`, `format`, `checkingIdentity` and `depAddresses` of products and acquisitions; they
are defined here from the returned values of W2's `Product` and `Acq`.
-/

set_option autoImplicit false

@[expose] public section

namespace Leap.EndStatement

open ModuleWire (Digest WireBytes SectionId SectionRecords decodeSection)

/-- The byte formats a product or acquisition can have. At the module restriction every product and acquisition
is a sparse section. -/
inductive ArtifactFormat where
  | section
  deriving DecidableEq

/-- The qualified identities of a section's direct and sparse dependencies, read from its independently decoded
manifest in order, each qualified by the manifest's toolchain: "the structural list of qualified dependency
identities and references required by the plan test. Keep repeated direct references in order." -/
def manifestDependencies (bytes : WireBytes) : Option (List SectionId × List SectionId) :=
  (decodeSection bytes).map fun r =>
    (r.manifest.direct.map fun d => ⟨d.1, r.manifest.toolchain, d.2⟩,
      r.manifest.sparse.map fun d => ⟨d.1, r.manifest.toolchain, d.2⟩)

variable {LaterOp : Type → Type} {p : EndPrefix LaterOp}

def Product.bytes (w : Product p) : WireBytes := w.value.bytes
def Acq.bytes (a : Acq p) : WireBytes := a.value.bytes

def Product.format (_ : Product p) : ArtifactFormat := .section
def Acq.format (_ : Acq p) : ArtifactFormat := .section

/-- The checking identity of a product: the toolchain digest of the module argument of its commit. -/
def Product.checkingIdentity (w : Product p) : Digest := w.value.arg.toolchain
/-- The checking identity of an acquisition: the toolchain digest of the module argument of its import. -/
def Acq.checkingIdentity (a : Acq p) : Digest := a.value.arg.toolchain

def Product.depAddresses (w : Product p) : Option (List SectionId × List SectionId) :=
  manifestDependencies w.bytes
def Acq.depAddresses (a : Acq p) : Option (List SectionId × List SectionId) :=
  manifestDependencies a.bytes

def Eligible (w : Product p) (a : Acq p) : Prop :=
  w.event.val < a.event.val ∧ w.bytes = a.bytes ∧
  w.format = a.format ∧ w.checkingIdentity = a.checkingIdentity ∧
  w.depAddresses = a.depAddresses

inductive InstallSource (p : EndPrefix LaterOp) where
  | committed (w : Product p)
  | acquired (a : Acq p)
  | outside (leaf : Acq p) (path : List Nat)

def recordedBytes : InstallSource p → Option WireBytes
  | .committed w => some w.bytes
  | .acquired a => some a.bytes
  | .outside .. => none

def Residual (l r : InstallSource p) : Prop :=
  ¬ ∃ bs, recordedBytes l = some bs ∧ recordedBytes r = some bs

end Leap.EndStatement
