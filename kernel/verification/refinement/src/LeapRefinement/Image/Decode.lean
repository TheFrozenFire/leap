module

public import LeapRefinement.Image.Index
public import LeapRefinement.Image.Metadata
public import LeapRefinement.Image.Registry

/-!
# The flat image decoder

`decode` of `ideas/kernel-end-statement.md` §4.1 for a flat image: the partial structural format equations on the
exact bytes under the format `f`. It returns the projection of `decodeProjection` when every derived section agrees
with it, and nothing otherwise: the indices (`IndexIntegrity`), the node metadata (`MetadataAgrees`) and, for a
bootstrap image, the owner table of the registry (`RegistryOwnership`). Only success or failure is exposed.

The projection holds every record of the record sections, the hinted node set, the free-variable cache, the group
count of the envelope and the bootstrap registry. The group count is the number of declaration groups admitted into
the image's source (a block counts once), not the number of `DECLS` records; the format relates it to nothing else.
Padding, alignment bytes and pool bytes no record references are unconstrained.

This file is statement text: a change to it is an interface change and needs both reviewers' signatures.
-/

@[expose] public section

namespace Leap.Image

/-- The derived sections of the image `b` agree with its projection `V`. -/
def DerivedAgree (f : ImageFormat) (b : ByteArray) (V : ImageProjection) : Prop :=
  IndexIntegrity f b V ∧ MetadataAgrees V ∧ ∀ R, V.registry = some R → RegistryOwnership V R

/-- The flat image decoder. -/
noncomputable def decode (f : ImageFormat) (b : ByteArray) : Option ImageProjection := by
  classical
  exact (decodeProjection f b).filter fun V => decide (DerivedAgree f b V)

theorem decode_eq_some {f : ImageFormat} {b : ByteArray} {V : ImageProjection} :
    decode f b = some V ↔ decodeProjection f b = some V ∧ DerivedAgree f b V := by
  classical
  unfold decode
  cases h : decodeProjection f b with
  | none => simp
  | some W =>
    simp only [Option.filter_some, decide_eq_true_eq]
    by_cases hA : DerivedAgree f b W
    · simp only [hA, ite_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hA⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [hA, ite_false, reduceCtorEq, false_iff, not_and, Option.some.injEq]
      rintro rfl; exact hA

/-- The decoder is a partial function of the bytes. -/
theorem decode_functional {f : ImageFormat} {b : ByteArray} {r r' : ImageProjection}
    (h : decode f b = some r) (h' : decode f b = some r') : r = r' :=
  Option.some.inj (h.symm.trans h')

end Leap.Image
