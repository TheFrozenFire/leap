import Proof.Inductive.IssuedCheckingSequence
import Proof.Inductive.CheckingCertificates
import Proof.Inductive.ConstructorTypeChecking

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Constructor-type rechecking retains its actual source certificates and all three reused-store initialization bounds in the same final invariant. -/
theorem ctor_types_bounded_checkedBodies {names}
    (issuedCalls : Needs.IssuedCheckCalls names)
    {before after constructors W G frame context parameters}
    (call : inductive.ctor_types before constructors = ok (.Ok (), after))
    (invariant : Inv W G frame names before.en) (closed : W.Closed)
    (bounds : CheckerPhaseBounds G before.en.s)
    (ambient : AmbientLocals context)
    (wellformed : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT (.mk id []))
    (universes : frame.params = parameters)
    (inputScopes : ∀ ctor ∈ constructors.val, Needs.TermScoping W frame ctor.d.ty)
    (readings : ∀ ctor ∈ constructors.val, ∃ expression,
      ExprReads before.en.t before.en.env noLocals ctor.d.ty expression) :
    CheckerPost W names G frame before.en (.Ok (), after.en) ambient.assignment
      (fun world _ ghost reader _ => CheckerPhaseBounds ghost reader.s ∧
        ∀ ctor ∈ constructors.val, Nonempty (CheckedConstructorType world parameters ctor.d.ty)) := by
  have checks := (ctor_types_spec call).refines_bounded issuedCalls invariant closed bounds ambient wellformed
    telescope root (by trivial)
    (by intro entry member; obtain ⟨ctor, present, rfl⟩ := List.mem_map.mp member; exact inputScopes ctor present)
  intro result success
  obtain ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, store, retained, bodies⟩ := checks result success
  refine ⟨world, extension, environment, locals, nodes, levels, carry, wf,
    ghost, frame, hg, hf, valid, store, retained, ?_⟩
  rw [List.forall_iff_forall_mem] at bodies
  intro ctor member
  obtain ⟨expression, sourceRead⟩ := readings ctor member
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
    ⟨arenaExtends_of_prefix nodes, arenaExtends_of_prefix levels, by rw [environment]; exact .refl _⟩
  exact (bodies (.sort, ctor.d.ty) (List.mem_map.mpr ⟨ctor, member, rfl⟩)).checkedConstructorType valid
    (sourceRead.mono growth) (hf.extends_.params.trans universes)

end Kernel.Proof.Inductive
