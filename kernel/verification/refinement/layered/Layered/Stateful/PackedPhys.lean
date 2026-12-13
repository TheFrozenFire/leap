import Layered.Stateful.Phys

/-!
# The storage reads of the checked inductive block (m3-inductive §1.8)

`RepStoreCore` collects the physical facts the block check reads that hold in both storage representations:
the unpacked bases of a session input (`RepPhys`) and the flat and packed bases of a module input (`RepPacked`,
`L/Stateful/Module.lean`). A flat map's entries are backed where the map is flat.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Check Layered.Sim

namespace Layered.Stateful

/-- m3-inductive §1.8: the physical facts the checked block reads, in either storage representation. -/
structure RepStoreCore (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unleased : Unleased s
  compactNone : s.env.compact_name_intern = none
  depsTail : MemoTailClear s.dependencies
  hintBasesUnpacked :
    (alloc.sync.Arc.deref s.t.scope.hints.heads.base).flat = none ∧
    (alloc.sync.Arc.deref s.t.scope.hints.previous.base).flat = none
  declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameIntern : ∀ fm, s.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  levelMap : ∀ fm, s.t.u.map.base.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- A session input's unpacked storage gives the common core: every map is unpacked. -/
theorem RepPhysFailed.storeCore {s : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) : RepStoreCore s rows := by
  obtain ⟨_, _, _, _, _, _, _, _, levelMapFlat, _, _, nameMapFlat, internFlat, declsFlat⟩ := h.unpacked
  exact
    { envRows := h.envRows, keys := h.keys, terms := h.terms, termNames := h.termNames,
      envNames := h.envNames, envHandles := h.envHandles, quotValid := h.quotValid,
      unleased := h.unleased, compactNone := h.compactNone, depsTail := h.depsTail,
      hintBasesUnpacked := h.hintBasesUnpacked,
      declMap := fun fm flat => by
        change s.env.decls.flat = some fm at flat
        rw [declsFlat] at flat; cases flat
      nameMap := fun fm flat => by
        change s.env.name_map.flat = some fm at flat
        rw [nameMapFlat] at flat; cases flat
      nameIntern := fun fm flat => by rw [internFlat] at flat; cases flat
      levelMap := fun fm flat => by rw [levelMapFlat] at flat; cases flat }

end Layered.Stateful
