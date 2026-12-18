import Layered.Nbe.Physical.Inv

/-! # Reduction regions

A checkpoint retains the arena prefix and reassigns suffix IDs. Facts about a prefix value may have been established while the suffix was live. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-- Truncating the closedness vector discards every reusable ID. Recover the meaning of
each retained true bit at the mark and transport it to the reinstalled store. -/
theorem ClosedCacheOK.truncate {mark working restored : Rd} {A : Type}
    (read : ValsReadOK mark) (before : StoreExtends mark working)
    (after : StoreExtends mark restored) (cache : ClosedCacheOK working)
    (cut : alloc.vec.Vec.truncate A working.s.closed (alloc.vec.Vec.len mark.s.vals) =
      ok restored.s.closed) : ClosedCacheOK restored := by
  have kept : restored.s.closed.val = working.s.closed.val.take mark.s.vals.val.length := by
    unfold alloc.vec.Vec.truncate at cut
    rw [← Result.ok_injective cut]
    rw [alloc.vec.Vec.from_val]
    simp [alloc.vec.Vec.len]
  intro v hit
  rw [kept] at hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.length_take] at lt
  have bound := (Nat.lt_min.mp lt).1
  rw [List.getElem?_take_of_lt bound] at hit
  obtain ⟨a, ha, closed⟩ := cache v hit
  exact ⟨a, (read.of_prefix before bound ha).mono after, closed⟩

/-- A copied handle retains the represented value and the local context in which it may be used. -/
def CopiedVal (R S : Rd) (G H : Ghost) (v w : nbe.V) : Prop :=
  H.handles.val w = G.handles.val v ∧ ∃ a, ReadsVal R v a ∧ ReadsVal S w a

namespace CopiedVal

variable {R S U : Rd} {G H J : Ghost} {v w u : nbe.V}

theorem read (copy : CopiedVal R S G H v w) {a} (h : ReadsVal R v a) : ReadsVal S w a := by
  obtain ⟨_, b, old, new⟩ := copy
  exact Reads.functional old h ▸ new

/-- A prefix slot is its own copy even if it acquires a memo in the working store. -/
theorem of_prefix (valid : ValsReadOK U) (before : StoreExtends U R) (after : StoreExtends U S)
    (gb : GhostExtends J G U) (ga : GhostExtends J H U) (lt : v.val < U.s.vals.val.length) :
    CopiedVal R S G H v v := by
  obtain ⟨a, read⟩ := valid v _ (List.getElem?_eq_getElem lt)
  exact ⟨(ga.valOrigin read).trans (gb.valOrigin read).symm, a, read.mono before, read.mono after⟩

theorem mono (copy : CopiedVal R S G H v w) (ext : StoreExtends S U) (ghost : GhostExtends H J S) :
    CopiedVal R U G J v w := by
  obtain ⟨origin, a, old, new⟩ := copy
  exact ⟨(ghost.valOrigin new).trans origin, a, old, new.mono ext⟩

theorem trans (first : CopiedVal R S G H v w) (second : CopiedVal S U H J w u) :
    CopiedVal R U G J v u := by
  obtain ⟨origin, a, old, mid⟩ := first
  exact ⟨second.1.trans origin, a, old, second.read mid⟩

/-- Both kinds of one-hop stamps carry the same scope and origin obligations.
A copy changes neither the input nor the result of the cached judgment. -/
theorem stamp {W : World} {judgment : CVal → CVal → Form} {t t' : nbe.V}
    (source : CopiedVal R S G H v w) (target : CopiedVal R S G H t t')
    (locals : LocalTable.Grows G.locals H.locals)
    (memo : ∃ a b, ReadsVal R v a ∧ ReadsVal R t b ∧ ScopedBy a.Below b ∧
      UsableBy (G.handles.val v) (G.handles.val t) ∧
      Evidence W G.locals (G.handles.val v) (judgment a b)) :
    ∃ a b, ReadsVal S w a ∧ ReadsVal S t' b ∧ ScopedBy a.Below b ∧
      UsableBy (H.handles.val w) (H.handles.val t') ∧
      Evidence W H.locals (H.handles.val w) (judgment a b) := by
  obtain ⟨a, b, input, output, scope, usable, evidence⟩ := memo
  rw [source.1, target.1]
  exact ⟨a, b, source.read input, target.read output, scope, usable, evidence.mono_locals locals⟩

theorem whnf {W : World} {slot : nbe.Slot} {t : nbe.V}
    (source : CopiedVal R S G H v w) (target : CopiedVal R S G H slot.whnfMemo t)
    (locals : LocalTable.Grows G.locals H.locals) (cache : CacheOK W G R)
    (hit : R.s.vals.val[v.val]? = some slot) (live : slot.whnfMemo ≠ nbe.NONE) :
    ∃ a b, ReadsVal S w a ∧ ReadsVal S t b ∧ ScopedBy a.Below b ∧
      UsableBy (H.handles.val w) (H.handles.val t) ∧
      Evidence W H.locals (H.handles.val w) (.whnf a b) :=
  source.stamp (judgment := .whnf) target locals (cache.whnf v slot hit live)

theorem domain {W : World} {slot : nbe.Slot} {t : nbe.V}
    (source : CopiedVal R S G H v w) (target : CopiedVal R S G H slot.domainMemo t)
    (locals : LocalTable.Grows G.locals H.locals) (cache : CacheOK W G R)
    (hit : R.s.vals.val[v.val]? = some slot) (live : slot.domainMemo ≠ nbe.NONE) :
    ∃ a b, ReadsVal S w a ∧ ReadsVal S t b ∧ ScopedBy a.Below b ∧
      UsableBy (H.handles.val w) (H.handles.val t) ∧
      Evidence W H.locals (H.handles.val w) (.dom a b) :=
  source.stamp (judgment := .dom) target locals (cache.domain v slot hit live)

end CopiedVal

end Layered.Nbe.Physical
