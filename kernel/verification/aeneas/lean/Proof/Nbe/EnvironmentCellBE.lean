import Proof.Nbe.Use

open Aeneas Aeneas.Std
namespace Kernel.Proof.Nbe

/-- The concrete handle stored at a captured index, following the environment's nodes and frames. -/
inductive EnvCell (R : Rd) : nbe.EnvId → Nat → nbe.V → Prop
  | zero {env node} : R.s.envs.val[env.val]? = some node → node.frame = nbe.NONE →
      node.len ≠ 0#u32 → EnvCell R env 0 node.value
  | succ {env node i v} : R.s.envs.val[env.val]? = some node → node.frame = nbe.NONE →
      node.len ≠ 0#u32 → EnvCell R node.parent i v → EnvCell R env (i+1) v
  | frame {env node fr i v} : R.s.envs.val[env.val]? = some node → node.frame ≠ nbe.NONE →
      R.s.frames.val[node.frame.val]? = some fr → i < node.len.val → fr.mask.val.testBit i = true →
      frameValue R.s fr i = some v → EnvCell R env i v

/-- Concrete captured handles inherit the containing environment's origin. -/
theorem EnvCell.origin {W H R env i v} (hc : EnvCell R env i v) (hi : HandlesOK W H R) :
    (H.val v).Refines (H.env env) := by
  induction hc with
  | zero hn hf hl => exact ((hi.envs _ _ hn).1 hf hl).2.2.2
  | succ hn hf hl hc ih => exact ih.trans ((hi.envs _ _ hn).1 hf hl).2.2.1
  | frame hn hf hfr hb hm hv => exact ((hi.envs _ _ hn).2 hf _ hfr _ _ hm hv).2

/-- A concrete captured handle reads as exactly the represented cell at that index. -/
theorem EnvCell.read {R env i v σ} (hc : EnvCell R env i v) (he : EnvRep R env σ) :
    ∃ a, σ.cell i = some a ∧ ReadsVal R v a := by
  induction hc generalizing σ with
  | @zero env node hn hf hl =>
    have raw : R.envAt env = some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
      simp [Rd.envAt, hn]
    cases he with
    | root he hframe hlen hs =>
      rw [raw] at he
      cases he
      exact (hl hlen).elim
    | cons he hframe hlen hs ha hp =>
      rw [raw] at he
      cases he
      exact ⟨_, rfl, ha⟩
    | frame he hframe hfr hb hs hlen hn hv hr =>
      rw [raw] at he
      cases he
      exact (hframe hf).elim
  | @succ env node i v hn hf hl hc ih =>
    have raw : R.envAt env = some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
      simp [Rd.envAt, hn]
    cases he with
    | root he hframe hlen hs =>
      rw [raw] at he
      cases he
      exact (hl hlen).elim
    | cons he hframe hlen hs ha hp =>
      rw [raw] at he
      cases he
      obtain ⟨a, hcell, hv⟩ := ih hp
      exact ⟨a, hcell, hv⟩
    | frame he hframe hfr hb hs hlen hn hv hr =>
      rw [raw] at he
      cases he
      exact (hframe hf).elim
  | @frame env node fr i v hn hf hfr hb hm hv =>
    have raw : R.envAt env = some ⟨node.parent, node.value, node.len, node.subst, node.frame⟩ := by
      simp [Rd.envAt, hn]
    cases he with
    | root he hframe hlen hs =>
      rw [raw] at he
      cases he
      exact (hf hframe).elim
    | cons he hframe hlen hs ha hp =>
      rw [raw] at he
      cases he
      exact (hf hframe).elim
    | @frame _ _ fr' f cells he hframe hfr' hbound hs hlen hn hv' hr =>
      rw [raw] at he
      cases he
      cases hfr.symm.trans hfr'
      change cells.length = node.len.val at hlen
      have hindex : i < cells.length := by omega
      cases hcell : cells[i]? with
      | none => simp at hcell; omega
      | some value =>
        cases value with
        | none => have hfalse := (hn i hindex).mp hcell; simp [hm] at hfalse
        | some a => exact ⟨a, Option.join_eq_some_iff.mpr hcell, hr i a hcell v hv⟩

end Kernel.Proof.Nbe
