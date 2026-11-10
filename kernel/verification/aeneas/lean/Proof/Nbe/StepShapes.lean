import Proof.Nbe.StepSupport

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Numeral equality compares the payloads of their arena entries. -/
def compareNats (self : nbe.Engine) (ix iy : U32) : Result Bool := do
  let ix' ← lift (UScalar.cast .Usize ix)
  let bx ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc num_bigint.biguint.BigUint)) self.s.nats ix'
  let iy' ← lift (UScalar.cast .Usize iy)
  let by' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.sync.Arc num_bigint.biguint.BigUint)) self.s.nats iy'
  alloc.sync.Arc.eq num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint bx by'

theorem compareNats_true {names self ix iy nx ny}
    (hx : (Rd.ofEngine names self).NatAt ix nx) (hy : (Rd.ofEngine names self).NatAt iy ny)
    (hc : compareNats self ix iy = ok true) : nx = ny := by
  unfold compareNats at hc
  obtain ⟨ix', hix, hc⟩ := bind_eq_ok hc
  obtain ⟨bx, hbx, hc⟩ := bind_eq_ok hc
  obtain ⟨iy', hiy, hc⟩ := bind_eq_ok hc
  obtain ⟨by', hby, heq⟩ := bind_eq_ok hc
  have hixVal : ix'.val = ix.val := by
    simp only [lift, Result.ok.injEq] at hix
    rw [← hix, U32.cast_Usize_val_eq]
  have hiyVal : iy'.val = iy.val := by
    simp only [lift, Result.ok.injEq] at hiy
    rw [← hiy, U32.cast_Usize_val_eq]
  have hbx' := vec_index hbx
  have hby' := vec_index hby
  rw [hixVal] at hbx'
  rw [hiyVal] at hby'
  obtain ⟨bx', hbx'', hnx⟩ := hx
  obtain ⟨by'', hby'', hny⟩ := hy
  cases Option.some.inj (hbx'.symm.trans hbx'')
  cases Option.some.inj (hby'.symm.trans hby'')
  simp only [alloc.sync.Arc.eq, num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint,
    num_bigint.biguint.BigUint.Insts.CoreCmpPartialEqBigUint.eq, Result.ok.injEq, decide_eq_true_eq] at heq
  exact hnx.trans (heq.trans hny.symm)

/-- String equality reads the two retained literal nodes. -/
def compareStrings (self : nbe.Engine) (ex ey : U32) : Result Bool := do
  let view ← nbe.Engine.view self
  let nx ← nbe.View.node view ex
  let ny ← nbe.View.node view ey
  expr_ast.Node.Insts.CoreCmpPartialEqNode.eq nx ny

theorem compareStrings_true {W names G Δ self x y ex ey}
    (hi : Inv W G Δ names self) (hx : ReadsVal (Rd.ofEngine names self) x (.str ex))
    (hy : ReadsVal (Rd.ofEngine names self) y (.str ey))
    (hc : compareStrings self ex ey = ok true) : ∀ Δ', ConvD W Δ' (.str ex) (.str ey) := by
  have hsx : Rd.slotVal (Rd.ofEngine names self) x = some (.Str ex) := by cases hx; assumption
  have hsy : Rd.slotVal (Rd.ofEngine names self) y = some (.Str ey) := by cases hy; assumption
  obtain ⟨sx, hsx'⟩ := hi.store.strings x ex hsx
  obtain ⟨sy, hsy'⟩ := hi.store.strings y ey hsy
  unfold compareStrings at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  obtain ⟨nx, hnx, hc⟩ := bind_eq_ok hc
  obtain ⟨ny, hny, hc⟩ := bind_eq_ok hc
  have hnx' := hi.world.terms view ex nx hv hnx
  have hny' := hi.world.terms view ey ny hv hny
  cases Option.some.inj (hnx'.symm.trans hsx')
  cases Option.some.inj (hny'.symm.trans hsy')
  simp only [expr_ast.Node.Insts.CoreCmpPartialEqNode.eq, alloc.sync.Arc.eq,
    alloc.string.String.Insts.CoreCmpPartialEqString.eq, bind_ok] at hc
  have hsame : (sx == sy) = true := by
    split at hc
    · exact Result.ok_injective hc
    · cases Result.ok_injective hc
  have heq : sx = sy := by simpa using hsame
  subst sy
  exact fun _ => .convStr hsx' hsy'

/-- The first conversion phase compares lambdas and equal literal shapes. -/
noncomputable def shapeAction (fs : Proof.Core.Functions) : ConvAction := fun self x y => do
  let view ← nbe.Engine.view self
  let vx ← nbe.View.val view x
  let vy ← nbe.View.val view y
  match vx, vy with
  | .Lam .., .Lam .. => stopBoolAction (Proof.Core.conv_lambdas fs) self x y
  | .Sort a, .Sort b => do
    let (same, en) ← nbe.Engine.level_eq self a b
    ok (.inr (.Ok (.Done same), en))
  | .Nat a, .Nat b => do
    let same ← compareNats self a b
    ok (.inr (.Ok (.Done same), self))
  | .Str a, .Str b => do
    let same ← compareStrings self a b
    ok (.inr (.Ok (.Done same), self))
  | _, _ => passAction self x y

/-- Literal equality and binder comparisons certify every final shape verdict. -/
theorem shapeAction_spec {W names fs} (ih : CoreSpec W names fs) :
    ActionContract W names (shapeAction fs) := by
  intro self x y out hc G Δ a b hi hx hy hba hbb hux huy
  unfold shapeAction at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  cases Result.ok_injective hv
  obtain ⟨vx, hvx, hc⟩ := bind_eq_ok hc
  obtain ⟨vy, hvy, hc⟩ := bind_eq_ok hc
  cases vx <;> cases vy
  all_goals dsimp only at hc
  all_goals first
    | exact passAction_spec W names self x y out hc G Δ a b hi hx hy hba hbb hux huy
    | (
      obtain ⟨σ, rfl⟩ := lam_of_runtime hx hvx
      obtain ⟨σ', rfl⟩ := lam_of_runtime hy hvy
      apply stopBoolAction_post hc
      intro result hcall
      exact ih.conv_lambdas self x y result hcall G Δ _ _ hi hx hy hba hbb hux huy trivial trivial)
    | (
      obtain ⟨u, rfl, hu⟩ := sort_of_runtime hx hvx
      obtain ⟨v, rfl, hv⟩ := sort_of_runtime hy hvy
      obtain ⟨⟨same, en⟩, hlevel, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      obtain ⟨G1, Δ1, hg1, hf1, hi1, hs1, hq1⟩ := levelEq_spec hi hu hv hlevel
      refine ⟨G1, Δ1, hg1, hf1, hi1, hs1, fun _ hr => ?_⟩
      cases hr
      intro ht
      rw [hq1 same rfl ht]
      exact fun _ _ _ _ _ => .inl .convRefl)
    | (
      obtain ⟨nx, rfl, hnx⟩ := nat_of_runtime hx hvx
      obtain ⟨ny, rfl, hny⟩ := nat_of_runtime hy hvy
      obtain ⟨same, hsame, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _, fun _ hr => ?_⟩
      cases hr
      intro ht
      have heq := compareNats_true hnx hny (ht ▸ hsame)
      rw [heq]
      exact fun _ _ _ _ _ => .inl .convRefl)
    | (
      have ha := str_of_runtime hx hvx
      have hb := str_of_runtime hy hvy
      subst a
      subst b
      obtain ⟨same, hsame, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hc
      refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _, fun _ hr => ?_⟩
      cases hr
      intro ht
      exact fun _ _ _ _ _ => .inl (compareStrings_true hi hx hy (ht ▸ hsame) _))

end Kernel.Proof.Nbe
