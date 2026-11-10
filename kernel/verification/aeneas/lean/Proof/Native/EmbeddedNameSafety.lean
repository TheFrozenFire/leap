import Proof.Native.EmbeddedImages
import Proof.Native.FixedNameSafety.V4_29_1
import Proof.Native.FixedNameSafety.V4_34_1
import Proof.Native.FixedNameSafety.V4_35_0
import Proof.Native.ReferenceLookup

open Aeneas Aeneas.Std Result ConLeche
namespace Kernel.Proof.Native

/-- Every declaration head in each of the three embedded images has an
escape-free display, including every head the matcher can visit through its
reference declarations and dependencies. -/
theorem embeddedImage_names_escapeFree (version : ReferenceVersion) :
    ∀ ci ∈ (embeddedImage version).consts, NameEscapeFree ci.name := by
  cases version
  · exact FixedNameSafety.V4_29_1.image_escapeFree
  · exact FixedNameSafety.V4_34_1.image_escapeFree
  · exact FixedNameSafety.V4_35_0.image_escapeFree

/-- A declaration handle in a completely read embedded reference resolves to
itself through the display map used for the matcher's root and dependencies.
The complete image reading and the release's checked escape-free names rule
out a distinct structural owner shadowing this display. -/
theorem embeddedReference_lookup_self {version : ReferenceVersion} {reference : native.Reference}
    (reads : ReferenceReads reference (embeddedImage version))
    (coherent : Reader.NamesCoherent reference.input.env)
    (rendered : Reader.NamesRendered reference.input.env) {id decl text}
    (declared : reference.declarations.contents.lookup id = some decl)
    (slot : (Spec.arenaData reference.input.env.names)[id.val]? = some text) :
    Reader.displayLookup reference.input.env text = ok (some id) := by
  obtain ⟨ci, member, ⟨nm, nameRead, nameEq⟩, _⟩ := reads.entry declared
  obtain ⟨owner, display, ownerRead, shown, equation⟩ := rendered id text slot
  have same := ownerRead.functional nameRead
  subst owner
  have safe := embeddedImage_names_escapeFree version ci member
  unfold NameEscapeFree at safe
  rw [nameEq, leanName_ofLeanName] at safe
  exact Reader.NamesRendered.lookup_escapeFree coherent rendered slot shown (by rw [equation]; exact safe)

end Kernel.Proof.Native
