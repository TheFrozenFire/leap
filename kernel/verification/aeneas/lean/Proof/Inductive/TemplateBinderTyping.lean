import Proof.Inductive.TemplateInterfaces

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A checked binder's exact annotation, full sort check and recorded evaluation persist through world and frame extension. -/
theorem CheckedTemplateBinder.transport {source target before after assignment binder}
    (certificate : CheckedTemplateBinder source before assignment binder)
    (world : WorldExtends source target) (closed : source.Closed)
    (growth : ReadingExtends source.terms target.terms source.environment target.environment)
    (frame : FrameExtends before after) : CheckedTemplateBinder target after assignment binder := by
  obtain ⟨declaration, present, value, annotation, type, level, reading, checked, sorted, evaluated⟩ := certificate
  exact ⟨declaration, frame.locals _ _ present, value, annotation, type, level, reading.mono growth,
    world.derives closed (checked.locals_mono frame), world.derives closed (sorted.locals_mono frame),
    world.derives closed (evaluated.locals_mono frame)⟩

/-- A fully checked raw binder annotation and an evaluated local entry supply the abstraction certificate. The exact type evaluation comes from the evaluator invariant's frame correspondence. -/
theorem checkedTemplateBinder_of_recorded {W G Δ names engine assignment binder annotation type level}
    (invariant : Inv W G Δ names engine)
    (raw : engine.locals.val[binder.id]? = some (annotation, none))
    (recorded : (Δ.locals binder.id).isSome)
    (reading : ExprReads W.terms W.environment assignment annotation binder.type)
    (checked : InferD W Δ .full (.mk id []) annotation type)
    (sorted : WhnfD W Δ type (.sort level)) : CheckedTemplateBinder W Δ assignment binder := by
  obtain ⟨declaration, present⟩ := Option.isSome_iff_exists.mp recorded
  obtain ⟨info, term, entry, stored, index, value, code, evaluated⟩ := invariant.frame.locals _ _ present
  have equal := Option.some.inj (raw.symm.trans entry)
  have annotationEq : annotation = term := congrArg Prod.fst equal
  have valueEq : declaration.value = none := (congrArg Prod.snd equal).symm
  exact ⟨declaration, present, valueEq, annotation, type, level, reading, checked, sorted,
    annotationEq.symm ▸ evaluated⟩

/-- A checked explicit binder supplies full inference and evaluation of its local argument at the recorded semantic type. -/
theorem CheckedTemplateBinder.argument_checked {W Δ assignment binder handle index captured}
    (certificate : CheckedTemplateBinder W Δ assignment binder)
    (identity : index.val = binder.id)
    (node : W.node handle = some (.Free index)) :
    ∃ declaration, Δ.locals binder.id = some declaration ∧
      InferD W Δ .full captured handle declaration.ty ∧
      EvalD W Δ captured handle (declaration.code index.val) := by
  obtain ⟨declaration, present, _, _⟩ := certificate
  refine ⟨declaration, present, .inferFree (l := declaration) node ?_ ?_, .free node ?_⟩
  · simpa only [identity] using present
  · exact .vNeutral .headLoc .spineNil
  · simpa only [identity] using present

end Kernel.Proof.Inductive
