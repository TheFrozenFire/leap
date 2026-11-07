import Proof.Terms.Reading

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- Every occupied slot of a committed store, before a worker allocates private scratch syntax. -/
def committedFootprint (t : term.Terms) (e : env.Environment) : ReadFootprint :=
  ⟨List.range (arenaData t.scope.nodes).length,
    List.range (arenaData t.u.levels).length,
    List.range (arenaData e.name_keys).length⟩

/-- A scratch update that preserves the committed footprint preserves the committed readings, even when it removes or reuses private suffix slots. -/
theorem committed_reading_extends {committed scratch scratch' env env' env''}
    (he : ReadingExtends committed scratch env env')
    (hs : ScratchPreserves (committedFootprint committed env) scratch scratch' env' env'') :
    ReadingExtends committed scratch' env env'' := by
  refine ⟨?_, ?_, ?_⟩
  · intro i node hi
    have hm : i ∈ (committedFootprint committed env).nodes :=
      List.mem_range.mpr (List.getElem_of_getElem? hi).choose
    rw [← hs.nodes i hm]
    exact he.nodes i node hi
  · intro i level hi
    have hm : i ∈ (committedFootprint committed env).levels :=
      List.mem_range.mpr (List.getElem_of_getElem? hi).choose
    rw [← hs.levels i hm]
    exact he.levels i level hi
  · intro i nm hi
    have hm : i ∈ (committedFootprint committed env).names :=
      List.mem_range.mpr (List.getElem_of_getElem? hi).choose
    rw [← hs.names i hm]
    exact he.names i nm hi

theorem committed_expr_reads {committed scratch scratch' env env' env'' locals index x}
    (hr : ExprReads committed env locals index x)
    (he : ReadingExtends committed scratch env env')
    (hs : ScratchPreserves (committedFootprint committed env) scratch scratch' env' env'') :
    ExprReads scratch' env'' locals index x :=
  hr.mono (committed_reading_extends he hs)

end Kernel.Proof.Terms
