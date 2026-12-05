import Layered.Check.StringSchema
import Layered.Check.WorldMeta

/-!
# The Engine World Matches Its Engine

An engine whose term store is well formed, whose node and metadata overlays agree with the store,
and whose environment and known constants satisfy `EnvOK` and `KnownOK` matches `engineWorld en`.
The `hNat` premise supplies safe rows for the zero and successor named by an authorized operation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem engineWorld_matches_with_authorization {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hmb : MetaOverlayOK en)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (authorization : U32 → Prop)
    (hNat : ∀ (n : U32), authorization n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches { engineWorld en with authorized := authorization } en where
  srcLevels := engineWorld_srcLevels hlw.mem
  node := engineWorld_node hok.terms.nodesWF hnb
  nodeBound h := (arenaCell_some_lt hok.terms.nodesWF h).trans_le hok.terms.nodesBound
  decl := engineWorld_decl
  cls := engineWorld_cls hE.table
  known := rfl
  metaHasFree := world_metaHasFree (fun _ _ h => h) hok.terms hmb
    (fun vw e n hvw hn => arenaCell_some_lt hok.terms.nodesWF (engineWorld_node hok.terms.nodesWF hnb vw e n hvw hn))
  metaHasFreeTrue := world_metaHasFreeTrue (fun _ _ h => h) hok.terms hmb
  metaShortBound := world_metaShortBound (fun _ _ h => h) hok.terms hmb
  metaPolymorphic := world_metaPolymorphic (fun _ _ h => h) hok.terms hmb (fun _ _ => engineWorld_level.mpr)
    (fun _ _ h => h)
  metaKeySupportClosed := world_metaKeySupportClosed (fun _ _ h => h) hok.terms hmb
  metaKeySupportMasked := world_metaKeySupportMasked (fun _ _ h => h) hok.terms hmb
  metaMask := world_metaMask (fun _ _ h => h) hok.terms hmb
  metaShortBoundLe := world_metaShortBoundLe (fun _ _ h => h) hok.terms hmb
  levelZero := engineWorld_levelZero hlw
  levelDefined := engineWorld_levelDefined hok hlw
  argsDefined := engineWorld_argsDefined hok hlw
  indResLevel := engineWorld_indResLevel hE hlw
  declNoFree := by
    have closed {e : U32} (hc : TermClosed en.t e) :
        ¬ HasFree { engineWorld en with authorized := authorization } e := by
      obtain ⟨raw, read, bound⟩ := hc
      intro free
      have := hasFree_raw (nodes := arenaCell en.t.scope.nodes) (fun _ _ h => h) free read
      omega
    intro n d hd
    obtain ⟨row, hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact ⟨closed (hE.tyClosed n row hr),
      fun v hints hk => closed (hE.valueClosed n row v hints hr hk),
      fun np ni nm nmin rules k ind r hk hm => closed (hE.rhsClosed n row np ni nm nmin rules k ind r hr hk hm)⟩
  knownReserved := engineWorld_knownReserved hE hK
  knownDecl := engineWorld_knownDecl hE.table hK
  natOpMatch := engineWorld_natOp
  authorizedNatReserved := hNat
  stringSchemaSupported hs W₀ ext :=
    stringSchemaSupported_of_check (fun _ _ hx => ext.node _ _ hx)
      (fun _ _ hu => ext.level _ _ (engineWorld_level.mpr hu)) hE.table hok.terms.nodesWF hlw
      (fun n d hr => ext.decl _ _ (by change (engineWorld en).decl n = _; rw [engineWorld_decl_rows hE.table, hr]; rfl))
      ext.known hs
  nonrecStructure := engineWorld_nonrecStructure hE.table
  ctorFieldsFitU32 := engineWorld_ctorFieldsFitU32 hE
  srcLevelCell := fun _ _ h => h
  srcLevelArenaWF := hlw
  nodeAvoids e n hn := by
    obtain ⟨raw, hraw⟩ := hok.terms.decodes e (arenaCell_some_lt hok.terms.nodesWF hn)
    exact ⟨raw.looseBound, avoids_of_raw (fun _ _ h => h) hraw _
      (fun ho => Nat.lt_irrefl _ (RawTerm.occurs_lt raw _ ho))⟩

theorem engineWorld_matches {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hmb : MetaOverlayOK en)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (hNat : ∀ (n : U32), (engineWorld en).authorized n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches (engineWorld en) en :=
  engineWorld_matches_with_authorization hok hlw hnb hmb hE hK _ hNat

#print axioms engineWorld_matches

end Layered.Check
