import Proof.Spec.ExecutionFrames
import Proof.Spec.ExecutionLeaves
import Proof.Nbe.LocalGapBE
import Proof.Nbe.LocalBE

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v} {source : Reading V} {allowed : Name → Prop}

/-- An empty local-creation footprint retains exactly the input frame's local table. -/
theorem frame_locals_of_zero_footprint {W names frame later before after}
    (initial : FrameMatches W names frame before)
    (final : FrameMatches W names later after)
    (growth : FrameGrows frame later)
    (footprint : LocalFootprint 0 before after) : LocalsExtend later frame := by
  intro index entry found
  obtain ⟨info, term, _, _, indexed, _, _, _⟩ := final.locals index entry found
  have atIndex : later.locals info.index.val = some entry := indexed.symm ▸ found
  obtain ⟨type, handle, _, recorded⟩ := final.recorded info.index entry atIndex
  have context : after.s.context = before.s.context := by
    apply UScalar.eq_of_val_eq
    exact final.context.symm.trans (growth.context.trans initial.context)
  rw [context, footprint _ _ _ _ (Nat.zero_le _)] at recorded
  obtain ⟨original, originalFound, _⟩ := initial.created info.index type entry.value handle recorded
  have equal := Option.some.inj ((growth.extends_.locals _ _ originalFound).symm.trans atIndex)
  cases equal
  exact indexed ▸ originalFound

/-- Calls with an empty local-creation footprint preserve complete frame support. -/
theorem Supported.frame_of_zero_footprint {W names frame later before after}
    (support : Supported source allowed (.frame frame))
    (initial : FrameMatches W names frame before)
    (final : FrameMatches W names later after)
    (growth : FrameGrows frame later) (footprint : LocalFootprint 0 before after) :
    Supported source allowed (.frame later) :=
  support.frame_restrict growth.termLocals (frame_locals_of_zero_footprint initial final growth footprint)

/-- A local value code exposes its stored annotation and optional defining term. -/
theorem Supported.local_of_code {entry : LocalCode} {index}
    (support : Supported source allowed (.value (entry.code index))) :
    Supported source allowed (.local entry) := by
  intro n use
  cases use with
  | child member used =>
    apply support n
    apply SubjectUses.child (child := .head (.loc entry.id index entry.ty entry.value))
      (by simp [LocalCode.code, subjectChildren])
    exact .child member used

/-- A raw frame declaration exposes the type term and optional body before lazy evaluation. -/
theorem Supported.frame_declaration {frame : Ctx} {index : Nat} {type value}
    (support : Supported source allowed (.frame frame))
    (declared : frame.termLocals[index]? = some (type, value)) :
    Supported source allowed (.term type) ∧
      ∀ body, value = some body → Supported source allowed (.term body) := by
  have member := List.mem_of_getElem? declared
  constructor
  · exact support.child (List.mem_flatMap.mpr ⟨(type, value), member, by simp⟩)
  · intro body defined
    exact support.child (List.mem_flatMap.mpr ⟨(type, value), member, by simp [defined]⟩)

/-- Creating a local preserves frame support when its evaluated annotation and stored body are supported. -/
theorem Supported.frame_withLocal {frame : Ctx} {index entry}
    (support : Supported source allowed (.frame frame))
    (localSupport : Supported source allowed (.local entry)) :
    Supported source allowed (.frame (frame.withLocal index entry)) := by
  classical
  intro n use
  cases use with
  | child member used => exact support n (.child member used)
  | @«local» _ i entryCode _ found used =>
    by_cases same : i = index
    · subst i
      have equal : entry = entryCode := by simpa [Ctx.withLocal] using found
      exact localSupport n (equal ▸ used)
    · have original : frame.locals i = some entryCode := by
        simpa [Ctx.withLocal, Function.update_of_ne same] using found
      exact support n (.local original used)

/-- A grown frame stays supported when each new local identity reads as a supported value.
The map evidence concerns actual raw identities; existing identities are replayed through frame matching. -/
theorem Supported.frame_of_local_id_insert {W names frame later before after handle result}
    (support : Supported source allowed (.frame frame))
    (resultSupport : Supported source allowed (.value result))
    (initial : FrameMatches W names frame before)
    (final : FrameMatches W names later after)
    (growth : FrameGrows frame later)
    (represented : ReadsVal (Rd.ofEngine names after) handle result)
    (identities : ∀ c i type value found,
      Kernel.Model.FiniteMap.lookup after.s.local_ids.contents (c, i, type, value) = some found →
      Kernel.Model.FiniteMap.lookup before.s.local_ids.contents (c, i, type, value) = some found ∨
        found = handle) : Supported source allowed (.frame later) := by
  intro n use
  cases use with
  | child member used =>
    change _ ∈ later.termLocals.flatMap _ at member
    rw [growth.termLocals] at member
    exact support n (.child member used)
  | @«local» _ index entry _ found used =>
    obtain ⟨info, term, _, _, indexed, _, _, _⟩ := final.locals index entry found
    have atIndex : later.locals info.index.val = some entry := indexed.symm ▸ found
    obtain ⟨type, localHandle, _, recorded⟩ := final.recorded info.index entry atIndex
    rcases identities _ _ _ _ _ recorded with previous | new
    · have context : after.s.context = before.s.context := by
        apply UScalar.eq_of_val_eq
        exact final.context.symm.trans (growth.context.trans initial.context)
      rw [context] at previous
      obtain ⟨original, originalFound, _⟩ := initial.created info.index type entry.value localHandle previous
      have equal := Option.some.inj ((growth.extends_.locals _ _ originalFound).symm.trans atIndex)
      cases equal
      exact support n (.local originalFound used)
    · obtain ⟨actual, actualFound, read⟩ := final.created info.index type entry.value localHandle recorded
      cases Option.some.inj (actualFound.symm.trans atIndex)
      have equal := Reads.functional (new ▸ read) represented
      exact (equal ▸ resultSupport).local_of_code n used

/-- Joint allocation's actual new value has support exactly from the evaluated type and optional body.
Raw identity insertion then transfers it to every newly represented frame local. -/
theorem allocated_local_frame_support {W names frame later before allocated}
    {index type typeHandle localId handle : U32} {value : Option U32}
    {locals : alloc.vec.Vec nbe.LocalInfo}
    {table : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V
      rustc_hash.FxBuildHasher alloc.alloc.Global} {typeValue : CVal}
    (initial : FrameMatches W names frame before)
    (final : FrameMatches W names later
      { allocated with s := { allocated.s with locals := locals, local_ids := table } })
    (growth : FrameGrows frame later)
    (storage : StoreExtends (Rd.ofEngine names before)
      (Rd.ofEngine names { allocated with s := { allocated.s with locals := locals, local_ids := table } }))
    (typeRead : ReadsVal (Rd.ofEngine names before) typeHandle typeValue)
    (identified : nbe.id (alloc.vec.Vec.len before.s.locals) = ok localId)
    (pushed : nbe.Engine.push before (.Neutral (.Local localId) 0#u32) = ok (handle, allocated))
    (appended : alloc.vec.Vec.push allocated.s.locals ⟨index, typeHandle, value, handle⟩ = ok locals)
    (inserted : table.contents = allocated.s.local_ids.contents.put
      (before.s.context, index, type, value) handle)
    (support : Supported source allowed (.frame frame))
    (typeSupport : Supported source allowed (.value typeValue))
    (bodySupport : ∀ body, value = some body → Supported source allowed (.term body)) :
    Supported source allowed (.frame later) := by
  obtain ⟨length, vals, appendedVals, rfl⟩ := push_structure pushed
  have localRead : locals.val[localId.val]? = some ⟨index, typeHandle, value, handle⟩ := by
    simp [vec_push appended, id_val identified]
  have represented : ReadsVal
      (Rd.ofEngine names { before with s := { before.s with vals := vals, locals := locals, local_ids := table } })
      handle ((LocalCode.mk localId.val typeValue value).code index.val) :=
    .neutral (by simp [Rd.slotVal, appendedVals, length])
      (.loc (info := ⟨index, typeHandle, value, handle⟩) localRead (typeRead.mono storage)) .nil
  have newSupport : Supported source allowed (.local ⟨localId.val, typeValue, value⟩) := by
    intro n use
    cases use with
    | child member used =>
      simp only [subjectChildren, List.mem_cons, List.mem_map, Option.mem_toList] at member
      rcases member with rfl | ⟨body, defined, rfl⟩
      · exact typeSupport n used
      · exact bodySupport body defined n used
  apply support.frame_of_local_id_insert (Supported.local_code newSupport)
    initial final growth represented
  intro c i rawType rawValue found present
  change Kernel.Model.FiniteMap.lookup table.contents (c, i, rawType, rawValue) = some found at present
  rw [inserted] at present
  by_cases same : (c, i, rawType, rawValue) = (before.s.context, index, type, value)
  · rw [same, Kernel.Model.FiniteMap.lookup_put_same] at present
    exact .inr (Option.some.inj present).symm
  · rw [Kernel.Model.FiniteMap.lookup_put_other _ _ _ _ same] at present
    exact .inl present

/-- Root-independent frame support follows execution on its actual output frame.
Every lazy local is created from a raw declaration already contained in its input frame. -/
def DependencyFrameFlow (history : Spec.DeclHistory) (source : Reading V)
    (initial later : Ctx) : Prop :=
  ∀ root, Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
    (.frame initial) → Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
      (.frame later)

/-- An unchanged frame preserves support for every declaration root. -/
theorem DependencyFrameFlow.refl (history : Spec.DeclHistory) (source : Reading V) (frame : Ctx) :
    DependencyFrameFlow history source frame frame := fun _ supported => supported

/-- Successive executions compose their support flow at the actual intermediate frame. -/
theorem DependencyFrameFlow.trans {history initial middle later}
    (first : DependencyFrameFlow history source initial middle)
    (second : DependencyFrameFlow history source middle later) :
    DependencyFrameFlow history source initial later := fun root supported => second root (first root supported)

/-- A zero local-creation footprint supplies frame support flow at the same output invariant. -/
theorem DependencyFrameFlow.of_zero_footprint {history W names initial later before after}
    (initialMatches : FrameMatches W names initial before)
    (laterMatches : FrameMatches W names later after)
    (growth : FrameGrows initial later) (footprint : LocalFootprint 0 before after) :
    DependencyFrameFlow history source initial later :=
  fun _ supported => supported.frame_of_zero_footprint initialMatches laterMatches growth footprint

end Kernel.Proof.ModelConstruction
