import Proof.Inductive.LocalTelescopeClosed
import Proof.Inductive.StoredSyntax
import Proof.Nbe.InferSoundCases

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- Frame construction's syntax certificate supplies the closed annotations required for completeness of evaluated local types. The evaluator invariant supplies storage agreement with the semantic world. -/
theorem FrameAnnotationsClosed.localTypes_complete {W G Δ names engine environment locals}
    (annotations : FrameAnnotationsClosed engine.t environment locals engine.locals.val)
    (invariant : Inv W G Δ names engine)
    (worldComplete : WorldComplete W) (frameComplete : FrameComplete W Δ) :
    ∀ i l, Δ.locals i = some l → ValComplete W l.ty := by
  have stored : FrameAnnotationsClosed W.terms environment locals engine.locals.val := by
    simpa only [invariant.world.storage] using annotations
  exact invariant.frame.localTypes_complete worldComplete frameComplete
    (stored.termClosed invariant.syntaxStored)

/-- A successful local-opening telescope over a closed declared type establishes completeness of its frame's evaluated local types. Annotation closedness follows from the engine's substitutions and allocations, with no separate closure premise on the resulting frame. -/
theorem LocalOpeningCallback.frame_localTypes_complete
    {T callback before next body out rest after source locals W G Δ names}
    (opening : @LocalOpeningCallback T callback)
    (nameKeys : Levels.NamesInjective before.en.env.name_keys)
    (total : ∀ index, ∃ type, locals index = some type)
    (store : Terms.StoreInvariant before.en.t before.en.env locals)
    (reading : ExprReads before.en.t before.en.env locals body source)
    (empty : before.en.locals.val = []) (closed : source.bvarBound = 0)
    (run : check.Checker.telescope callback before body next = ok (.Ok (out, rest), after))
    (invariant : Inv W G Δ names after.en)
    (worldComplete : WorldComplete W) (frameComplete : FrameComplete W Δ) :
    ∀ i l, Δ.locals i = some l → ValComplete W l.ty :=
  (opening.empty_frame_annotations_closed nameKeys total store reading empty closed run).localTypes_complete
    invariant worldComplete frameComplete

end Kernel.Proof.Inductive
