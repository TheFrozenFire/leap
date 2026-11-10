import Proof.Native.PackageDependencies
import Proof.Native.PackageDispatch
import Proof.Native.PackageSemantics

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native
open Nbe

/-- The fixed loader's constructor groups and operation-type dependencies.
These are syntax certificates for the embedded reference, established by the
native package's checked fixed-data computation. -/
structure NativePackageLayout (reference : native.Reference) (image : Env) : Prop where
  constructorGroups : ReferenceGroups reference image
  natDependency : ∀ op ci, image.find? (operationName op) = some ci →
    ConstantOccurs natName ci.toConstantVal.type
  boolDependency : ∀ op ci, op = .Beq ∨ op = .Ble →
    image.find? (operationName op) = some ci → ConstantOccurs boolName ci.toConstantVal.type
  natGroup : ∀ id, Spec.CNameReads reference.input.env id natName →
    ∃ group, reference.group.contents.lookup id = some group ∧
      ∀ nm ∈ [natZeroName, natSuccName],
        ∃ k ∈ group.val, Spec.CNameReads reference.input.env k nm
  boolGroup : ∀ id, Spec.CNameReads reference.input.env id boolName →
    ∃ group, reference.group.contents.lookup id = some group ∧
      ∀ nm ∈ [boolTrueName, boolFalseName],
        ∃ k ∈ group.val, Spec.CNameReads reference.input.env k nm

/-- Type dependencies remain members after translating checked handles to
structural names in the fixed complete reference reading. -/
theorem CheckedPackage.named_type_dependency {t e r ids image}
    (h : CheckedPackage t e r ids) (actualNodes : Spec.ArenaWF t.scope.nodes)
    (actualLevels : Spec.ArenaWF t.u.levels) (hp : ReferenceReads r image)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b)
    {nm dependency} (hn : nm ∈ packageNames r image ids)
    (hd : ∀ ci, image.find? nm = some ci → ConstantOccurs dependency ci.toConstantVal.type) :
    dependency ∈ packageNames r image ids := by
  classical
  obtain ⟨k, hk, hname⟩ := of_decide_eq_true (List.mem_filter.mp hn).2
  obtain ⟨raw, he⟩ := h.reference_entry hk
  obtain ⟨ci, hf, hname', hr, _⟩ := hp.lookup hi he
  obtain rfl := hname.functional hname'
  exact h.type_dependency_name actualNodes actualLevels hp.nodeStorage hp.levelStorage hp hk he hr (hd ci hf)

/-- Checked operation packages include Nat's constructors and, for comparisons,
Bool's constructors, by their fixed type dependencies and loader groups. -/
theorem CheckedPackage.native_constructors {t e r ids image}
    (h : CheckedPackage t e r ids) (actualNodes : Spec.ArenaWF t.scope.nodes)
    (actualLevels : Spec.ArenaWF t.u.levels) (hp : ReferenceReads r image)
    (hi : ∀ a b nm, Spec.CNameReads r.input.env a nm →
      Spec.CNameReads r.input.env b nm → a = b)
    (hl : NativePackageLayout r image) {op}
    (hn : operationName op ∈ packageNames r image ids) :
    natZeroName ∈ packageNames r image ids ∧ natSuccName ∈ packageNames r image ids ∧
      (op = .Beq ∨ op = .Ble → ∀ nm ∈ [boolTrueName, boolFalseName],
        nm ∈ packageNames r image ids) := by
  have hnat := h.named_type_dependency actualNodes actualLevels hp hi hn (hl.natDependency op)
  have hctors := h.named_group hp hnat hl.natGroup
  refine ⟨hctors _ (by simp), hctors _ (by simp), ?_⟩
  intro hbool
  have hb := h.named_type_dependency actualNodes actualLevels hp hi hn (fun ci => hl.boolDependency op ci hbool)
  exact h.named_group hp hb hl.boolGroup

/-- Exact successful authorization and fixed loader syntax supply the complete
whole-package premise of the native semantic theorem. The world gate must
identify generated authorization, and dispatch must use the engine's display
arena; exact display rendering supplies its structural operation name. -/
theorem nativePackagesRead_of_authorized {V : Type v} {W : World} {R : Reading V}
    (pins : ∀ version, VersionReading version)
    (ha : Reader.NamesCoherent R.env)
    (hb : ∀ version, Reader.NamesCoherent (pins version).reference.input.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (hg : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    (hl : ∀ version, NativePackageLayout (pins version).reference (pins version).image) :
    NativePackagesRead W R pins := by
  intro n op hgate hop
  obtain ⟨version, reference, hload, hmatch⟩ := authorized_version (hg n hgate)
  refine ⟨matches_dispatch_name ha.displayStorage rendered hd hmatch hop, ?_⟩
  obtain rfl := Result.ok_injective (hload.symm.trans (pins version).loaded)
  obtain ⟨ids, hc, hp, ho⟩ := matches_operation_package hmatch ha (hb version) hd rendered hop hr hw
    (pins version).reads (pins version).groups
  have hi : ∀ a b nm,
      Spec.CNameReads (pins version).reference.input.env a nm →
      Spec.CNameReads (pins version).reference.input.env b nm → a = b := by
    intro a b nm hA hB
    obtain ⟨A, hA, heA⟩ := hA
    obtain ⟨B, hB, heB⟩ := hB
    exact (hb version).namesInjective a b A B hA hB (heA.symm.trans heB)
  obtain ⟨hz, hs, hbool⟩ := hc.native_constructors hw.nodeStorage hw.levelStorage (pins version).reads hi (hl version) ho
  exact ⟨version, packageNames _ _ ids, hp, ho, hz, hs, hbool⟩

end Kernel.Proof.Native
