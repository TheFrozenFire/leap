import Proof.Nbe.ReductionEta
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Expanding structure fields preserves the major premise and accumulator's common local prefix. -/
def EtaFieldsFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : core.ops.range.Range Std.Usize →
      nbe.Engine →
      Std.U32 →
      nbe.V →
      nbe.V →
      nbe.V →
      Std.U32 →
      nbe.List →
      Std.U32 →
      Std.Usize →
      alloc.vec.Vec Std.U32 →
      Std.U32 →
      alloc.vec.Vec Std.U32 →
      Std.U32 →
      Std.Usize →
      Std.Usize →
      Bool →
      Bool →
      Std.Usize →
      alloc.vec.Vec Std.U32 →
      Bool →
      Bool →
      Option (alloc.sync.Arc env.Identity) →
      Std.U32 →
      Std.Usize →
      smallvec.SmallVec (Array nbe.V 8#usize) nbe.V →
      nbe.V →
      nbe.V →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Slice expr_ast.Node →
      Slice scope_backend.Meta →
      env.Environment →
      Result (Sum (nbe.V × nbe.Engine) (core.result.Result nbe.V nbe.Failure × nbe.Engine))) : Prop :=
  ∀ (iter : core.ops.range.Range Std.Usize) (self : nbe.Engine)
  (induct : Std.U32) (major : nbe.V) (ty : nbe.V) (ty1 : nbe.V) (i : Std.U32)
  (ls : nbe.List) (sp : Std.U32) (params : Std.Usize)
  (ctors : alloc.vec.Vec Std.U32) (i1 : Std.U32) (v : alloc.vec.Vec Std.U32)
  (i2 : Std.U32) (params1 : Std.Usize) (i3 : Std.Usize) (b : Bool) (reflexive : Bool) (nested : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (b1 : Bool) (b2 : Bool) (identity : Option (alloc.sync.Arc env.Identity)) (ctor : Std.U32)
  (fields : Std.Usize)
  (type_args : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V) (c : nbe.V)
  (r : nbe.V) (e : env.Environment) (s : Slice expr_ast.Node)
  (s1 : Slice scope_backend.Meta) (e1 : env.Environment)
  (s2 : Slice expr_ast.Node) (s3 : Slice scope_backend.Meta)
  (e2 : env.Environment) (s4 : Slice expr_ast.Node)
  (s5 : Slice scope_backend.Meta) (e3 : env.Environment)
  (s6 : Slice expr_ast.Node) (s7 : Slice scope_backend.Meta)
  (e4 : env.Environment) (s8 : Slice expr_ast.Node)
  (s9 : Slice scope_backend.Meta) (e5 : env.Environment) out,
    f iter self induct major ty ty1 i ls sp params ctors i1 v i2 params1 i3 b reflexive nested v1 b1 b2 identity ctor fields type_args c r e s s1 e1 s2 s3 e2 s4 s5 e3 s6 s7 e4 s8 s9 e5 = ok out →
    ∀ G Δ m acc key o, Inv W G Δ names self →
      ReadsVal (Rd.ofEngine names self) major m → ReadsVal (Rd.ofEngine names self) r acc →
      ScopedBy key m → ScopedBy key acc → UsableBy o (G.handles.val major) →
      UsableBy o (G.handles.val r) → key Δ.depth → o.Allows Δ → iter.start.val ≤ iter.end.val → iter.end.val ≤ U32.max + 1 →
      (∃ nm, Spec.CNameReads self.env induct nm) →
      ∀ n, StorePrefixInv W (Rd.ofEngine names self) → m.LocalPrefix W n → acc.LocalPrefix W n →
        PrefixPost W names n self (match out with | .inl (v, en) => (.Ok v, en) | .inr p => p)

/-- The structure-eta loop derives each field projection and constructor application. -/
theorem structure_eta_loop_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (loop : EtaFieldsFootprintContract W names (Proof.Core.structure_eta_loop fs)) :
    EtaFieldsFootprintContract W names (Proof.Core.structure_eta_loop (Proof.Core.body fs)) := by
  intro iter self induct major ty ty1 i ls sp params ctors i1 v i2 params1 i3 b reflexive nested v1 b1 b2 identity
    ctor fields type_args c r e s s1 e1 s2 s3 e2 s4 s5 e3 s6 s7 e4 s8 s9 e5 out h
    G Δ m acc key o hinv hm ha hbm hba hum hua hk hu hle hbound hnm n prefixes withinMajor withinAcc
  dsimp only [Proof.Core.structure_eta_loop, Proof.Core.body] at h
  obtain ⟨⟨arg, iter'⟩, hi, h⟩ := bind_eq_ok h
  have hit := usize_range_next hi
  cases arg with
  | none =>
    have heq : iter.start.val = iter.end.val := by omega
    dsimp! at h
    cases Result.ok_injective h
    exact ⟨.refl _ _, prefixes, fun _ hv => by cases hv; exact ⟨acc, ha, withinAcc⟩⟩
  | some f =>
    obtain ⟨rfl, hlt, hstart, hend⟩ := hit
    dsimp! at h
    obtain ⟨field, hf, h⟩ := bind_eq_ok h
    have hfield : field.val = iter.start.val := by
      simp only [lift] at hf
      cases Result.ok_injective hf
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      have hh := iter.start.hBounds
      have hmax : iter.start.val < 2 ^ 32 := by
        have hMax : U32.max = 2 ^ 32 - 1 := by scalar_tac
        rw [hMax] at hbound
        omega
      simpa [Nat.mod_eq_of_lt hmax]
    obtain ⟨⟨rp, en1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨G1, Δ1, hg1, hfg1, hinv1, hx1, hq1⟩ :=
      ih.project self major induct field _ hp G Δ m hinv hm (hbm _ hk) (hum _ hu) hnm
    obtain ⟨foot1, prefixes1, bounded1⟩ := ih.project_footprint self major induct field _ hp G Δ m hinv hm
      (hbm _ hk) (hum _ hu) hnm n prefixes withinMajor
    cases rp with
    | Err err =>
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      cases Result.ok_injective h
      exact ⟨foot1, prefixes1, fun _ hv => by cases hv⟩
    | Ok p =>
      obtain ⟨P, hP, hscP, huP, hatP⟩ := hq1 p rfl
      obtain ⟨P', hP', withinP⟩ := bounded1 p rfl
      cases Reads.functional hP' hP
      repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
      obtain ⟨⟨ra, en2⟩, happ, h⟩ := bind_eq_ok h
      obtain ⟨x, hs⟩ : ∃ x, (Rd.ofEngine names self).slotVal r = some x := by
        cases ha <;> exact ⟨_, by assumption⟩
      have hua' : UsableBy o (G1.handles.val r) := by rw [hg1.vals r x hs]; exact hua
      obtain ⟨G2, Δ2, hg2, hfg2, hinv2, hx2, hq2⟩ :=
        ih.apply en1 r p _ happ G1 Δ1 acc P hinv1 (ha.mono hx1) hP
          (by rw [hfg1.depth]; exact hba _ hk)
          (by rw [hfg1.depth]; exact hscP _ (hbm _ hk))
          (hua' _ (hfg1.usable hu)) (huP _ (hfg1.usable (hum _ hu)))
      obtain ⟨foot2, prefixes2, bounded2⟩ := ih.apply_footprint en1 r p _ happ G1 Δ1 acc P hinv1
        (ha.mono hx1) hP (hfg1.depth ▸ hba _ hk) (hfg1.depth ▸ hscP _ (hbm _ hk))
        (hua' _ (hfg1.usable hu)) (huP _ (hfg1.usable (hum _ hu))) n prefixes1 withinAcc withinP
      cases ra with
      | Err err =>
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        cases Result.ok_injective h
        exact ⟨foot1.trans foot2, prefixes2, fun _ hv => by cases hv⟩
      | Ok next =>
        obtain ⟨A, hA, hscA, huA, hatA⟩ := hq2 next rfl
        obtain ⟨A', hA', withinA⟩ := bounded2 next rfl
        cases Reads.functional hA' hA
        repeat' (first | dsimp! at h | simp only [bind_ok, Aeneas.Std.bind_assoc] at h)
        have hj : (G1.pairOrigin r p).Refines o :=
          LocalOrigin.Refines.join hua' (huP.trans hum)
        have hbm' : ScopedBy key A := fun k hk => hscA _ ⟨hba _ hk, hscP _ (hbm _ hk)⟩
        have hum' : UsableBy o (G2.handles.val major) := by
          obtain ⟨x, hs⟩ : ∃ x, (Rd.ofEngine names self).slotVal major = some x := by
            cases hm <;> exact ⟨_, by assumption⟩
          rw [(hg1.trans hg2 hx1).vals major x hs]
          exact hum
        obtain ⟨foot3, prefixes3, bounded3⟩ :=
          loop iter' en2 induct major ty ty1 i ls sp params ctors i1 v i2
            params1 i3 b reflexive nested v1 b1 b2 identity ctor fields type_args c next e s s1 e1 s2 s3 e2 s4 s5 e3
            s6 s7 e4 s8 s9 e5 out h G2 Δ2 m A key o hinv2 ((hm.mono hx1.toStoreExtends).mono hx2) hA
            hbm hbm' hum' (huA.trans hj) (by rw [hfg2.depth, hfg1.depth]; exact hk)
            (hfg2.usable (hfg1.usable hu)) (by rw [hstart, hend]; omega) (by rw [hend]; exact hbound) (hnm.imp fun _ h => (hx1.trans hx2).cname h) n prefixes2 withinMajor withinA
        exact ⟨(foot1.trans foot2).trans foot3, prefixes3, bounded3⟩

end Kernel.Proof.Nbe
