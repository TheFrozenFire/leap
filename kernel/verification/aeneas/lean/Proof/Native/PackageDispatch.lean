import Proof.Native.PackageReading
import Proof.Native.DispatchNames
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native
open Nbe

private theorem display_index {e : env.Environment} {n : U32} {text : alloc.sync.Arc Str}
    (storage : Spec.ArenaWF e.names)
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index e.names
      (UScalar.cast .Usize n) = ok text) : (Spec.arenaData e.names)[n.val]? = some text := by
  have hc : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  simpa only [hc] using Levels.arena_get h storage

/-- Successful matching supplies the occupied display slot needed to identify
an authorized native head structurally from the reader's rendering invariant. -/
theorem matches_dispatch_name {V : Type v} {W : World} {R : Reading V}
    (storage : Spec.ArenaWF R.env.names)
    (rendered : Reader.NamesRendered R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    {reference n op} (matched : native.matches reference R.t R.env n = ok true)
    (operation : W.natOp n = some op) : Spec.CNameReads R.env n (operationName op) := by
  obtain ⟨text, _, _, indexed, _⟩ := matches_checked_package matched
  exact dispatch_name_of_rendering rendered hd (display_index storage indexed) operation

/-- A checked root has the dispatched operation's structural name even when
display strings collide. Both display maps select owners; dispatch at that
owner, structural-name dispatch, and the matcher's name comparison identify
the checked reference root. No injectivity of rendered strings is assumed. -/
theorem DeclarationCheck.dispatched_root {V : Type v} {W : World} {R : Reading V}
    {r : native.Reference} {root handle : U32} {out : native.Match}
    {text : alloc.sync.Arc Str} {op : nbe.NatOp}
    (h : DeclarationCheck R.t R.env r root out)
    (ha : Reader.NamesCoherent R.env) (hb : Reader.NamesCoherent r.input.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hp : ReferenceReads r pinned)
    (ht : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index R.env.names
      (UScalar.cast .Usize handle) = ok text)
    (hr : Reader.displayLookup r.input.env text = ok (some root))
    (ho : W.natOp handle = some op) :
    Spec.CNameReads r.input.env root (operationName op) := by
  obtain ⟨actualId, actual, expected, memo, typed, display, hdisplay,
    hlookup, hexpected, _, _, _, _, _, hname, _, _⟩ := h
  have hslot := display_index hb.displayStorage hdisplay
  have hstr : display = text := Option.some.inj (hslot.symm.trans (hb.displaySound text root hr))
  subst display
  have howner := hd actualId text (ha.displaySound text actualId hlookup)
  have hrequested := hd handle text (display_index ha.displayStorage ht)
  have hop : W.natOp actualId = some op := by
    rw [ho] at hrequested
    exact Result.ok_injective (howner.symm.trans hrequested)
  obtain ⟨ci, _, hroot, _⟩ := hp.entry hexpected
  have hactual := dispatch_name_of_rendering rendered hd (ha.displaySound text actualId hlookup) hop
  have he : operationName op = ci.name := match_name_reads ha.storage hb.storage hactual hroot hname
  exact he ▸ hroot

/-- The dispatched operation itself belongs to the whole matched package.
This connects positional package readings to the engine's concrete display
lookup, using the exact display-rendering invariant at occupied operation handles. -/
theorem matches_operation_package {V : Type v} {W : World} {R : Reading V}
    {r : native.Reference} {pinned : Env} {handle : U32} {op : nbe.NatOp}
    (h : native.matches r R.t R.env handle = ok true)
    (ha : Reader.NamesCoherent R.env) (hb : Reader.NamesCoherent r.input.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env) (ho : W.natOp handle = some op)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image) (hp : ReferenceReads r pinned)
    (groups : ReferenceGroups r pinned) :
    ∃ ids, CheckedPackage R.t R.env r ids ∧
      PackageReading R.image pinned (packageNames r pinned ids) ∧
      operationName op ∈ packageNames r pinned ids := by
  have hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b := by
    intro a b nm hA hB
    obtain ⟨A, hA, heA⟩ := hA
    obtain ⟨B, hB, heB⟩ := hB
    exact hb.namesInjective a b A B hA hB (heA.symm.trans heB)
  obtain ⟨text, root, ids, ht, hroot, hm, hc, hpkg, hnames⟩ :=
    matches_package_reading h hr hw hp hi groups
  obtain ⟨out, hcheck, _⟩ := hc root hm
  have hname := hcheck.dispatched_root ha hb hd rendered hp ht hroot ho
  obtain ⟨nm, hnmem, hnm⟩ := hnames root hm
  obtain rfl := hnm.functional hname
  exact ⟨ids, hc, hpkg, hnmem⟩

end Kernel.Proof.Native
