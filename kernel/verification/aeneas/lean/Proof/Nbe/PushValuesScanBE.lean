import Proof.Nbe.PickValuesBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint
namespace Kernel.Proof.Nbe
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The environment-chain scan with the engine's fixed parameters. -/
def pushValuesScan (self : nbe.Engine) (s : nbe.Store) (env : nbe.EnvId)
    (mask bits : U64) (node : nbe.EnvNode) (base : I32) :=
  nbe.Engine.push_values_loop self self.t self.env s self.params self.locals self.scope self.known
    self.eager self.d self.depth self.probe self.exhausted self.aborted env mask bits node base

/-- A successful scan appends precisely the selected concrete captured handles. -/
def ValuesScanPost (names : verified_arena.Arena env.NameKey) (self : nbe.Engine)
    (s : nbe.Store) (env : nbe.EnvId) (base : Nat) (bits : U64) :
    Sum nbe.Engine (nbe.Failure × nbe.Store) → Prop
  | .inl en => en = {self with s := en.s} ∧ FrameValuesExtension s en.s ∧
      ∃ values, en.s.frame_values.val = s.frame_values.val ++ values ∧
        List.Forall₂ (fun i v => EnvCell (Rd.ofEngine names self) env (i-base) v)
          (maskIndices 64 bits.val) values
  | .inr (_, store) => FrameValuesExtension s store

/-- Reaching a frame copies the remaining selected positions directly from that frame. -/
theorem pushValuesScan_frame {names : verified_arena.Arena env.NameKey} {self : nbe.Engine}
    {env0 env : nbe.EnvId} {σ : CEnv} {node : nbe.EnvNode} {base : I32} {bits mask : U64}
    {s : nbe.Store} {out : Sum nbe.Engine (nbe.Failure × nbe.Store)}
    (hshape : FrameValuesExtension self.s s)
    (he : EnvRep (Rd.ofEngine names self) env σ)
    (hn : self.s.envs.val[env.val]? = some node) (hf : node.frame ≠ nbe.NONE)
    (hb0 : 0 ≤ base.val) (hb64 : base.val < 64) (hbits : 0 < bits.val)
    (hb : ∀ i ∈ maskIndices 64 bits.val, base.val.toNat ≤ i ∧ i-base.val.toNat < σ.cells.length)
    (call : pushValuesScan self s env0 mask bits node base = ok out) :
    ValuesScanPost names self s env base.val.toNat bits out := by
  have hbnat : base.val.toNat < 64 := by omega
  have hne : bits ≠ 0#u64 := by scalar_tac
  unfold pushValuesScan at call
  rw [nbe.Engine.push_values_loop] at call
  obtain ⟨phase, hphase, call⟩ := bind_eq_ok call
  simp only [show (bits != 0#u64) = true by simp [hne],
    show (node.frame != nbe.NONE) = true by simp [hf], ite_true] at hphase
  obtain ⟨idx, hidx, hphase⟩ := bind_eq_ok hphase
  simp only [lift] at hidx
  cases Result.ok_injective hidx
  obtain ⟨fr, hfr, hphase⟩ := bind_eq_ok hphase
  have hfr := vec_index hfr
  rw [U32.cast_Usize_val_eq, hshape.shape] at hfr
  change self.s.frames.val[node.frame.val]? = some fr at hfr
  obtain ⟨rest, hrest, hphase⟩ := bind_eq_ok hphase
  have hrestval : rest.val = bits.val >>> base.val.toNat := by
    have hs := U64.ShiftRight_IScalar_spec bits base hb0 hb64
    rw [hrest, WP.spec_ok] at hs
    exact hs.1
  obtain ⟨complement, hcomplement, hphase⟩ := bind_eq_ok hphase
  simp only [lift] at hcomplement
  cases Result.ok_injective hcomplement
  obtain ⟨missing, hmissing, hphase⟩ := bind_eq_ok hphase
  simp only [lift] at hmissing
  cases Result.ok_injective hmissing
  split at hphase
  · obtain ⟨failure, hfailure, hphase⟩ := bind_eq_ok hphase
    cases Result.ok_injective hphase
    cases Result.ok_injective call
    exact FrameValuesExtension.refl s
  · rename_i hmissing
    have hz : rest &&& ~~~fr.mask = 0#u64 := by scalar_tac
    have hkeys : maskIndices 64 bits.val = (maskIndices 64 rest.val).map (base.val.toNat + ·) := by
      rw [hrestval]
      apply maskIndices_shift (by omega)
        (by simpa only [UScalarTy.U64_numBits_eq] using bits.hmax)
      exact fun i hi => (hb i hi).1
    have hmember (i : Nat) (hi : i ∈ maskIndices 64 rest.val) :
        base.val.toNat+i ∈ maskIndices 64 bits.val := by
      rw [hkeys]
      exact List.mem_map.mpr ⟨i, hi, rfl⟩
    have hbound (i : Nat) (hi : i ∈ maskIndices 64 rest.val) : i < σ.cells.length := by
      have h := (hb _ (hmember i hi)).2
      omega
    have hbit (i : Nat) (hi : i ∈ maskIndices 64 rest.val) : fr.mask.val.testBit i = true :=
      U64.subset_of_and_not_zero hz (List.mem_filter.mp hi).2
    let value (i : Nat) : nbe.V := (frameValue self.s fr i).getD nbe.UNUSED
    have hvalue (i : Nat) (hi : i ∈ maskIndices 64 rest.val) :
        frameValue self.s fr i = some (value i) := by
      obtain ⟨v, hv⟩ := he.frame_occupied hn hf hfr (hbound i hi) (hbit i hi)
      simp only [value, hv, Option.getD_some]
    obtain ⟨en, hcopy, hphase⟩ := bind_eq_ok hphase
    cases Result.ok_injective hphase
    cases Result.ok_injective call
    obtain ⟨hengine, hext, happ⟩ := push_frame_values_spec value hcopy
      (fun i hi => hshape.frameValue (hvalue i hi))
    refine ⟨hengine, hext, (maskIndices 64 rest.val).map value, happ, ?_⟩
    rw [hkeys]
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i hi
    have hlen : node.len.val = σ.cells.length := by
      obtain ⟨core, hc, hs, hl⟩ := he.node
      change Option.map _ self.s.envs.val[env.val]? = some core at hc
      rw [hn] at hc
      cases Option.some.inj hc
      exact hl
    simpa using (EnvCell.frame hn hf hfr (hlen ▸ hbound i hi) (hbit i hi) (hvalue i hi))

/-- Advancing one source node lifts each concrete captured-cell certificate. -/
theorem EnvCell.succ_pairs {R : Rd} {env : nbe.EnvId} {node : nbe.EnvNode} {base : Nat}
    (hn : R.s.envs.val[env.val]? = some node) (hf : node.frame = nbe.NONE) (hl : node.len ≠ 0#u32)
    {indices : List Nat} {values : List nbe.V}
    (pairs : List.Forall₂ (fun i v => EnvCell R node.parent (i-(base+1)) v) indices values)
    (hlo : ∀ i ∈ indices, base+1 ≤ i) :
    List.Forall₂ (fun i v => EnvCell R env (i-base) v) indices values := by
  induction pairs with
  | nil => exact .nil
  | @cons i v is vs h hs ih =>
    have hi := hlo i (List.mem_cons_self ..)
    have heq : i-base = (i-(base+1))+1 := by omega
    refine .cons ?_ (ih (fun i hi => hlo i (List.mem_cons_of_mem _ hi)))
    rw [heq]
    exact EnvCell.succ hn hf hl h


/-- An exhausted mask returns without touching the engine's scratch vector. -/
theorem pushValuesScan_zero {names : verified_arena.Arena env.NameKey} {self : nbe.Engine}
    {env0 env : nbe.EnvId} {node : nbe.EnvNode} {base : I32} {mask : U64}
    {s : nbe.Store} {out : Sum nbe.Engine (nbe.Failure × nbe.Store)}
    (call : pushValuesScan self s env0 mask 0#u64 node base = ok out) :
    ValuesScanPost names self s env base.val.toNat 0#u64 out := by
  unfold pushValuesScan at call
  rw [nbe.Engine.push_values_loop] at call
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok] at call
  cases Result.ok_injective call
  exact ⟨rfl, .refl _, [], by simp, .nil⟩

/-- A chain node copies its selected cell and delegates the remaining suffix to its parent. -/
theorem pushValuesScan_cons {names : verified_arena.Arena env.NameKey} {self : nbe.Engine}
    {env0 env : nbe.EnvId} {node : nbe.EnvNode} {base : I32} {bits mask : U64}
    {s : nbe.Store} {out : Sum nbe.Engine (nbe.Failure × nbe.Store)} {parentLength : Nat}
    (hshape : FrameValuesExtension self.s s)
    (hn : self.s.envs.val[env.val]? = some node) (hf : node.frame = nbe.NONE) (hl : node.len ≠ 0#u32)
    (hb0 : 0 ≤ base.val) (hb64 : base.val < 64) (hbits : 0 < bits.val)
    (hb : ∀ i ∈ maskIndices 64 bits.val, base.val.toNat ≤ i ∧ i-base.val.toNat < parentLength+1)
    (ih : ∀ (s' : nbe.Store) (bits' : U64) (node' : nbe.EnvNode) (base' : I32)
      (out' : Sum nbe.Engine (nbe.Failure × nbe.Store)), FrameValuesExtension self.s s' →
      self.s.envs.val[node.parent.val]? = some node' → base'.val = base.val+1 →
      (∀ i ∈ maskIndices 64 bits'.val, base'.val.toNat ≤ i ∧ i-base'.val.toNat < parentLength) →
      pushValuesScan self s' env0 mask bits' node' base' = ok out' →
      ValuesScanPost names self s' node.parent base'.val.toNat bits' out')
    (call : pushValuesScan self s env0 mask bits node base = ok out) :
    ValuesScanPost names self s env base.val.toNat bits out := by
  have hbnat : base.val.toNat < 64 := by omega
  have hne : bits ≠ 0#u64 := by scalar_tac
  unfold pushValuesScan at call
  rw [nbe.Engine.push_values_loop] at call
  obtain ⟨phase, hphase, call⟩ := bind_eq_ok call
  simp only [show (bits != 0#u64) = true by simp [hne], hf, bne_self_eq_false,
    ite_true, Bool.false_eq_true, ite_false] at hphase
  obtain ⟨power, hpower, hphase⟩ := bind_eq_ok hphase
  have hpowerVal : power.val = 2 ^ base.val.toNat := by
    have hs := U64.ShiftLeft_IScalar_spec 1#u64 base hb0 hb64
    rw [hpower, WP.spec_ok] at hs
    rw [hs.1, show (1#u64 : U64).val = 1 from rfl, Nat.one_shiftLeft,
      show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hbnat)]
  obtain ⟨selected, hselected, hphase⟩ := bind_eq_ok hphase
  simp only [lift] at hselected
  cases Result.ok_injective hselected
  obtain ⟨⟨values, rest⟩, hpick, hphase⟩ := bind_eq_ok hphase
  change pickMaskCell s bits power node.value = ok (values, rest) at hpick
  have picked := pickMaskCell_spec hpowerVal hbnat hbits (fun i hi => (hb i hi).1) hpick
  have hstep : FrameValuesExtension s {s with frame_values := values} := .append picked.1
  obtain ⟨base', hbase', hphase⟩ := bind_eq_ok hphase
  have hbaseVal : base'.val = base.val+1 := by
    have hs := IScalar.add_equiv base 1#i32
    rw [hbase'] at hs
    exact hs.2.1
  have hbaseNat : base'.val.toNat = base.val.toNat+1 := by omega
  obtain ⟨idx, hidx, hphase⟩ := bind_eq_ok hphase
  simp only [lift] at hidx
  cases Result.ok_injective hidx
  obtain ⟨parent, hparent, hphase⟩ := bind_eq_ok hphase
  have hparent := vec_index hparent
  rw [U32.cast_Usize_val_eq, hshape.shape] at hparent
  change self.s.envs.val[node.parent.val]? = some parent at hparent
  cases Result.ok_injective hphase
  change pushValuesScan self {s with frame_values := values} env0 mask rest parent base' = ok out at call
  have bounds : ∀ i ∈ maskIndices 64 rest.val,
      base'.val.toNat ≤ i ∧ i-base'.val.toNat < parentLength := by
    intro i hi
    have hlo := picked.2.2 i hi
    have hmem : i ∈ maskIndices 64 bits.val := by
      rw [picked.2.1]
      exact List.mem_append_right _ hi
    have hup := (hb i hmem).2
    omega
  have hret := ih _ _ _ _ _ (hshape.trans hstep) hparent hbaseVal bounds call
  cases out with
  | inr err => exact hstep.trans hret
  | inl en =>
    obtain ⟨hengine, hext, tail, htail, pairs⟩ := hret
    refine ⟨hengine, hstep.trans hext, (if bits.val.testBit base.val.toNat then [node.value] else []) ++ tail,
      ?_, ?_⟩
    · rw [htail, picked.1, List.append_assoc]
    · rw [picked.2.1]
      apply List.rel_append
      · cases hbit : bits.val.testBit base.val.toNat with
        | false => exact .nil
        | true =>
          simp only [ite_true]
          exact .cons (by simpa using EnvCell.zero hn hf hl) .nil
      · rw [hbaseNat] at pairs
        exact EnvCell.succ_pairs hn hf hl pairs picked.2.2

/-- The environment-chain scan preserves scratch storage and copies every selected captured cell in order. -/
theorem pushValuesScan_spec (names : verified_arena.Arena env.NameKey) (self : nbe.Engine)
    (env0 : nbe.EnvId) (mask : U64) :
    ∀ (fuel : Nat) (s : nbe.Store) (bits : U64) (node : nbe.EnvNode) (base : I32)
      (env : nbe.EnvId) (σ : CEnv) (out : Sum nbe.Engine (nbe.Failure × nbe.Store)),
      0 ≤ base.val → base.val.toNat+fuel = 64 → FrameValuesExtension self.s s →
      EnvRep (Rd.ofEngine names self) env σ → self.s.envs.val[env.val]? = some node →
      (∀ i ∈ maskIndices 64 bits.val, base.val.toNat ≤ i ∧ i-base.val.toNat < σ.cells.length) →
      pushValuesScan self s env0 mask bits node base = ok out →
      ValuesScanPost names self s env base.val.toNat bits out := by
  intro fuel
  induction fuel with
  | zero =>
    intro s bits node base env σ out hb0 hroom hs he hn hb call
    by_cases hz : bits = 0#u64
    · subst bits
      exact pushValuesScan_zero call
    · have hp : 0 < bits.val := by scalar_tac
      have hm : bits.val < 2 ^ 64 := by simpa only [UScalarTy.U64_numBits_eq] using bits.hmax
      have hkeys := maskIndices_clear hm hp
      have hmem : StdModel.trailingZeros 64 bits.val ∈ maskIndices 64 bits.val := by
        rw [hkeys]; exact .head _
      have hbound := (List.mem_filter.mp hmem).1 |> List.mem_range.mp
      have hlo := (hb _ hmem).1
      omega
  | succ fuel ih =>
    intro s bits node base env σ out hb0 hroom hs he hn hb call
    by_cases hz : bits = 0#u64
    · subst bits
      exact pushValuesScan_zero call
    have hp : 0 < bits.val := by scalar_tac
    have hb64 : base.val < 64 := by omega
    by_cases hf : node.frame = nbe.NONE
    · have raw : (Rd.ofEngine names self).envAt env =
          some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
        simp [Rd.envAt, hn]
      cases he with
      | root hcore hframe hlen hsub =>
        have hm : bits.val < 2 ^ 64 := by simpa only [UScalarTy.U64_numBits_eq] using bits.hmax
        have hkeys := maskIndices_clear hm hp
        have hmem : StdModel.trailingZeros 64 bits.val ∈ maskIndices 64 bits.val := by
          rw [hkeys]; exact .head _
        have hbound := (hb _ hmem).2
        simp [CEnv.cells] at hbound
      | @cons _ core f g a cells hcore hframe hlen hsub hval hparent =>
        rw [raw] at hcore
        cases hcore
        have hlen : node.len.val = cells.length+1 := hlen
        have hnonzero : node.len ≠ 0#u32 := by scalar_tac
        apply pushValuesScan_cons hs hn hf hnonzero hb0 hb64 hp
          (parentLength := cells.length) hb ?_ call
        intro s' bits' node' base' out' hs' hn' hbase' hb' call'
        exact ih s' bits' node' base' node.parent (.mk g cells) out'
          (by omega) (by omega) hs' hparent hn' hb' call'
      | frame hcore hframe hfr hbound hsub hlen hnone hpresent hread =>
        rw [raw] at hcore
        cases hcore
        exact (hframe hf).elim
    · exact pushValuesScan_frame hs he hn hf hb0 hb64 hp hb call

end Kernel.Proof.Nbe
