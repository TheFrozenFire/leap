module

public import ConLeche.Model.Inductives.BlockRep

@[expose] public section

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native

universe v
variable {V : Type v} [SetTheory V]

/-- A block representation keyed by its stored declarations. Member order,
mutual package, parameter count, constructor order, constructor signatures and
field counts come from the actual image. The former's telescope and result
sort, and each constructor's field readings, belong to those declarations. -/
structure BlockDeclarationKey {image : Env} (model : Model.EnvModel V image)
    (data : Model.BlockData V) : Prop where
  members : data.k = data.memberNames.length
  formers : ∀ i, i < data.k → ∃ cv caps,
    image.find? (data.memberName i) = some (.indInfo cv caps) ∧
    caps.all = data.memberNames ∧ caps.nparams = data.nP ∧
    (data.ctorsM i).map (fun ctor => ctor.1.name) = caps.ctors ∧
    (∃ domains, cv.type.stripPis (data.nP + data.nIdxAt i) = some (domains, .sort data.resSort)) ∧
    ∀ φ, Verify.denote model.acval image φ 0 cv.type =
      some (Semantics.mkPisAV (data.ppsM i φ) (.sort (data.w φ)))
  constructors : ∀ i, i < data.N → ∀ j ctor,
    (data.ctorsM i)[j]? = some ctor →
    Model.BlockCtorFacts model data ctor.1.levelParams i j ctor

/-- The installed inductive part of an accepted-history interpretation.
The list records least-fixed-point blocks, and coverage supplies the checked
`BlockModelAt` for every stored inductive declaration, keyed by its full
mutual block and constructor declarations. The valuation is exactly the
constructed `cval`, so these laws constrain the interpretation used by the
semantic theorem. It imposes no membership obligation on unclean axioms. -/
structure InstalledInductiveModel (image : Env)
    (cval : Name → (Name → Nat) → V) where
  model : Model.EnvModel V image
  frame : Nat → V
  lfpBlocks : List (Model.LfpDatum V)
  agrees : ∀ n φ, cval n φ = Semantics.interp V frame (model.acval n φ)
  /-- Every inductive block installed in the accepted history is recorded.
  Complete environment/history reading identifies the stored declarations
  with that history; the key retains the actual signatures and constructor
  arities. The model-construction package establishes this at every inductive
  installation and preserves it through subsequent installations. Its laws
  support iota for every block, including the blocks checked by native
  authorization. -/
  coverage : ∀ n cv caps, image.find? n = some (.indInfo cv caps) →
    ∃ data : Model.BlockData V, data.toLfp ∈ lfpBlocks ∧
      n ∈ data.memberNames ∧ data.memberNames = caps.all ∧
      BlockDeclarationKey model data ∧ Model.BlockModelAt model data.memberNames data

end Kernel.Proof.Native
