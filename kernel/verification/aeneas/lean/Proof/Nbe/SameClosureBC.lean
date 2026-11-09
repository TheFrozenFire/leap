import Proof.Nbe.AbsentArgumentsBC
import Proof.Nbe.Lookup

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Kernel.Proof.Nbe

/-- Clearing the least set bit retains every other set bit. -/
theorem clear_low_bit {width n : Nat} (hn : n < 2 ^ width) :
    ∀ j, n.testBit j = true → j ≠ StdModel.trailingZeros width n →
      (n &&& (n - 1)).testBit j = true := by
  induction width generalizing n with
  | zero => simp at hn; subst n; simp
  | succ width ih =>
    have hq : n / 2 < 2 ^ width := by rw [Nat.pow_succ] at hn; omega
    intro j hb hj
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨hb, ?_⟩
    by_cases heven : n % 2 = 0
    · have hn0 : n ≠ 0 := by intro h; simp [h] at hb
      cases j with
      | zero => simp [Nat.testBit_zero, heven] at hb
      | succ j =>
        have hb' : (n / 2).testBit j = true := by simpa [Nat.testBit_succ] using hb
        have hj' : j ≠ StdModel.trailingZeros width (n / 2) := by
          simp only [StdModel.trailingZeros, heven, ite_true] at hj
          omega
        have hret := ih hq j hb' hj'
        simp only [Nat.testBit_and, Bool.and_eq_true] at hret
        rw [Nat.testBit_succ, show (n - 1) / 2 = n / 2 - 1 by omega]
        exact hret.2
    · have hodd : n % 2 = 1 := by omega
      have hz : StdModel.trailingZeros (width + 1) n = 0 := by simp [StdModel.trailingZeros, heven]
      rw [hz] at hj
      cases j with
      | zero => contradiction
      | succ j =>
        rw [Nat.testBit_succ, show (n - 1) / 2 = n / 2 by omega]
        simpa [Nat.testBit_succ] using hb


/-- The generated closure scanner with its captured engine and compared closures. -/
def closure_scan (self : nbe.Engine) (x y : nbe.V) (a : U32) (e : nbe.EnvId) (b : U32)
    (c : U32) (f : nbe.EnvId) (d : U32) (md mb bits : U64) :=
  nbe.Engine.same_closure_loop self self.t self.env self.s self.params self.locals self.scope self.known
    self.eager self.d self.depth self.probe self.exhausted self.aborted x y a e b c f d md mb bits
    scope_backend.ALL_VARIABLES scope_backend.ALL_VARIABLES

/-- The closure scanner retains the store and compares every selected environment cell. -/
theorem closure_scan_read {W names self G Δ x y a e b c f d md mb σ τ}
    (hi : Inv W G Δ names self) (he : EnvRep (Rd.ofEngine names self) e σ)
    (hf : EnvRep (Rd.ofEngine names self) f τ) :
    ∀ bits out, closure_scan self x y a e b c f d md mb bits = ok out →
      match out with
      | Sum.inl (res, store) => store = self.s ∧ res ≠ .Ok true
      | Sum.inr store => store = self.s ∧ ∀ j, bits.val.testBit j = true → σ.cell j = τ.cell j := by
  intro bits
  generalize hn : bits.val = remaining
  induction remaining using Nat.strong_induction_on generalizing bits with
  | h remaining ih =>
    intro out hc
    unfold closure_scan at hc
    rw [nbe.Engine.same_closure_loop] at hc
    split at hc
    · rename_i hne
      have hpos : 0 < bits.val := by scalar_tac
      obtain ⟨index, hindex, hc⟩ := bind_eq_ok hc
      have hindexval : index.val = StdModel.trailingZeros 64 bits.val := by
        unfold core.num.U64.trailing_zeros at hindex
        dsimp only at hindex
        split at hindex
        · cases Result.ok_injective hindex
          simp only [U32.ofNatCore_val_eq, U64.numBits, UScalarTy.U64_numBits_eq]
        · simp at hindex
      obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
      cases Result.ok_injective hv
      obtain ⟨left, hleft, hc⟩ := bind_eq_ok hc
      obtain ⟨step, hstep, hc⟩ := bind_eq_ok hc
      cases left with
      | Err err =>
        dsimp! at hstep
        cases Result.ok_injective hstep
        repeat' (first | dsimp! at hc | simp only [bind_ok] at hc)
        cases Result.ok_injective hc
        exact ⟨rfl, by simp⟩
      | Ok vl =>
        obtain ⟨right, hright, hstep⟩ := bind_eq_ok hstep
        cases right with
        | Err err =>
          cases Result.ok_injective hstep
          repeat' (first | dsimp! at hc | simp only [bind_ok] at hc)
          cases Result.ok_injective hc
          exact ⟨rfl, by simp⟩
        | Ok vr =>
          by_cases heq : vl = vr
          · subst vr
            simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              nbe.V.Insts.CoreCmpPartialEqV.eq] at hstep
            obtain ⟨vlcode, hcell, hlread⟩ := (lookup_spec hi.handles hleft he).1
            obtain ⟨vrcode, hcell', hrread⟩ := (lookup_spec hi.handles hright hf).1
            have hsame : σ.cell index.val = τ.cell index.val := by
              rw [hcell, hcell', Reads.functional hlread hrread]
            obtain ⟨before, hbefore, hstep⟩ := bind_eq_ok hstep
            obtain ⟨bits1, hbits1, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            repeat' (first | dsimp! at hc | simp only [bind_ok] at hc)
            have hbeforeval : before.val = bits.val - 1 := by
              have h := UScalar.sub_equiv bits 1#u64
              rw [hbefore] at h
              have hv := h.2.1
              scalar_tac
            have hbitsval : bits1.val = bits.val &&& (bits.val - 1) := by
              have h := Result.ok_injective hbits1
              cases h
              simp only [UScalar.val_and, hbeforeval]
            have hdec : bits1.val < remaining := by
              have hb : bits.val &&& (bits.val - 1) ≤ bits.val - 1 := Nat.and_le_right
              omega
            have hret := ih _ hdec bits1 rfl out hc
            cases out with
            | inl pair => exact hret
            | inr store =>
              refine ⟨hret.1, ?_⟩
              intro j hj
              have hj : bits.val.testBit j = true := by rwa [hn]
              by_cases hji : j = index.val
              · simpa [hji] using hsame
              · apply hret.2 j
                rw [hbitsval]
                exact clear_low_bit (width := 64) (by simpa only [UScalarTy.U64_numBits_eq] using bits.hmax) j hj (by rwa [← hindexval])
          · simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              nbe.V.Insts.CoreCmpPartialEqV.eq, heq] at hstep
            cases hstep
            repeat' (first | dsimp! at hc | simp only [bind_ok] at hc)
            cases Result.ok_injective hc
            exact ⟨rfl, by simp⟩
    · have hz : bits.val = 0 := by scalar_tac
      cases Result.ok_injective hc
      exact ⟨rfl, fun j hj => by simp [← hn, hz] at hj⟩


/-- A readable lambda slot identifies its captured code. -/
theorem Reads.lam_code {R v A a e b} (hr : ReadsVal R v A)
    (hs : R.slotVal v = some (.Lam a e b)) :
    ∃ σ, A = .lam a σ b ∧ EnvRep R e σ := by
  cases hr <;> simp_all

/-- A readable Π slot identifies its captured code. -/
theorem Reads.pi_code {R v A a e b} (hr : ReadsVal R v A)
    (hs : R.slotVal v = some (.Pi a e b)) :
    ∃ σ, A = .pi a σ b ∧ EnvRep R e σ := by
  cases hr <;> simp_all

/-- Avoidance rules exclude every occurrence rule at the same index. -/
theorem Avoids.not_mentions {W e i} (ha : Avoids W e i) : ¬ Mentions W e i := by
  induction ha <;> intro hm <;> cases hm <;> simp_all

/-- A mask query certifies occupancy of its source node. -/
theorem Inv.maskOccupied {W G Δ names en view e mask} (hi : Inv W G Δ names en)
    (hv : nbe.Engine.view en = ok view) (hc : nbe.View.mask view e = ok mask) :
    (W.node e).isSome := by
  have occupied : ∀ {e m}, VariableMask W e m → (W.node e).isSome := by
    intro e m h
    cases h <;> exact Option.isSome_iff_exists.mpr ⟨_, by assumption⟩
  obtain ⟨_, _, hx, _⟩ := hi.maskReading hv hc
  exact occupied (hi.variableMask hx)

/-- A mentioned variable has a set bit in any nonsaturated returned mask. -/
theorem Inv.mentioned_mask_bit {W G Δ names en view e mask} (hi : Inv W G Δ names en)
    (hv : nbe.Engine.view en = ok view) (hc : nbe.View.mask view e = ok mask)
    (hs : mask ≠ scope_backend.ALL_VARIABLES) {j} (hm : Mentions W e j) :
    mask.val.testBit j = true := by
  have ha := NeedsBC.maskSound_of_inv hi _ _ _ hv (hi.maskOccupied hv hc) hc hs j
  cases h : mask.val.testBit j with
  | true => rfl
  | false => exact False.elim ((ha h).not_mentions hm)

/-- Runtime closure dispatch keeps matching lambda or Π triples. -/
def closure_pair (self : nbe.Engine) (x y : nbe.Val) :
    Result ((U32 × nbe.EnvId × U32 × U32 × nbe.EnvId × U32) ⊕
      (core.result.Result Bool nbe.Failure × nbe.Engine)) :=
  match x with
  | .Lam a e b =>
    match y with
    | .Lam c f d => ok (.inl (a, e, b, c, f, d))
    | _ => ok (.inr (.Ok false, self))
  | .Pi a e b =>
    match y with
    | .Pi c f d => ok (.inl (a, e, b, c, f, d))
    | _ => ok (.inr (.Ok false, self))
  | _ => ok (.inr (.Ok false, self))

/-- A refused runtime dispatch returns false without changing the engine. -/
theorem closure_pair_false {self x y pair}
    (hc : closure_pair self x y = ok (.inr pair)) : pair = (.Ok false, self) := by
  cases x <;> cases y <;> simp_all [closure_pair]

/-- An accepted runtime dispatch consists of matching closure kinds. -/
theorem closure_pair_true {self x y a e b c f d}
    (hc : closure_pair self x y = ok (.inl (a, e, b, c, f, d))) :
    (x = .Lam a e b ∧ y = .Lam c f d) ∨ (x = .Pi a e b ∧ y = .Pi c f d) := by
  cases x <;> cases y <;> simp_all [closure_pair]

/-- Direct closure comparison preserves the store and certifies agreement of its captures. -/
theorem same_closure_read {W names self x y out G Δ A B}
    (hc : nbe.Engine.same_closure self x y = ok out)
    (hi : Inv W G Δ names self) (hx : ReadsVal (Rd.ofEngine names self) x A)
    (hy : ReadsVal (Rd.ofEngine names self) y B) :
    out.2 = self ∧ (out.1 = .Ok true → SameClosure W A B) := by
  unfold nbe.Engine.same_closure at hc
  obtain ⟨view, hv, hc⟩ := bind_eq_ok hc
  obtain ⟨node1, hn1, hc⟩ := bind_eq_ok hc
  obtain ⟨node2, hn2, hc⟩ := bind_eq_ok hc
  have hs1 := view_val_slot (names := names) hv hn1
  have hs2 := view_val_slot (names := names) hv hn2
  obtain ⟨picked, hpicked, hc⟩ := bind_eq_ok hc
  cases picked with
  | inr pair =>
    have hp : pair = (.Ok false, self) := closure_pair_false (self := self) (x := node1) (y := node2) hpicked
    subst pair
    cases Result.ok_injective hc
    exact ⟨rfl, by simp⟩
  | inl tuple =>
    rcases tuple with ⟨a, e, b, c, f, d⟩
    have shape : (node1 = .Lam a e b ∧ node2 = .Lam c f d) ∨
        (node1 = .Pi a e b ∧ node2 = .Pi c f d) := closure_pair_true (self := self) (x := node1) (y := node2) hpicked
    obtain ⟨σ, τ, he, hf, hshape⟩ : ∃ σ τ,
        EnvRep (Rd.ofEngine names self) e σ ∧ EnvRep (Rd.ofEngine names self) f τ ∧
        ((A = .lam a σ b ∧ B = .lam c τ d) ∨ (A = .pi a σ b ∧ B = .pi c τ d)) := by
      rcases shape with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨σ, hA, he⟩ := hx.lam_code (hs1.trans (congrArg some h1))
        obtain ⟨τ, hB, hf⟩ := hy.lam_code (hs2.trans (congrArg some h2))
        exact ⟨σ, τ, he, hf, .inl ⟨hA, hB⟩⟩
      · obtain ⟨σ, hA, he⟩ := hx.pi_code (hs1.trans (congrArg some h1))
        obtain ⟨τ, hB, hf⟩ := hy.pi_code (hs2.trans (congrArg some h2))
        exact ⟨σ, τ, he, hf, .inr ⟨hA, hB⟩⟩
    have roots : (W.node a).isSome ∧ (W.node b).isSome := by
      have hr := hx.termRoots hi.termRoots
      rcases hshape with ⟨hA, _⟩ | ⟨hA, _⟩ <;> subst A <;> exact ⟨hr.1, hr.2.2⟩
    dsimp! at hc
    split at hc
    · cases Result.ok_injective hc
      exact ⟨rfl, by simp⟩
    · rename_i hac
      have hac : a = c := UScalar.eq_of_val_eq (by simpa using hac)
      subst c
      split at hc
      · cases Result.ok_injective hc
        exact ⟨rfl, by simp⟩
      · rename_i hbd
        have hbd : b = d := UScalar.eq_of_val_eq (by simpa using hbd)
        subst d
        obtain ⟨equal, hequal, hc⟩ := bind_eq_ok hc
        have hequal' : decide (e = f) = equal := Result.ok_injective hequal
        split at hc
        · rename_i heq
          have heq : e = f := of_decide_eq_true (hequal'.trans heq)
          subst f
          have heq := Reads.functional he hf
          subst τ
          have hout : out = (.Ok true, self) := by
            simpa [nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq] using hc.symm
          subst out
          exact ⟨rfl, fun _ => ⟨a, b, σ, σ, hshape, roots.1, roots.2, rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
        · obtain ⟨ie, hie, hc⟩ := bind_eq_ok hc
          obtain ⟨en, hen, hc⟩ := bind_eq_ok hc
          obtain ⟨if_, hif_, hc⟩ := bind_eq_ok hc
          obtain ⟨fn, hfn, hc⟩ := bind_eq_ok hc
          split at hc
          · cases Result.ok_injective hc
            exact ⟨rfl, by simp⟩
          · rename_i hsubst
            have hsubst : en.subst = fn.subst := UScalar.eq_of_val_eq (by simpa using hsubst)
            have hes := vec_index hen
            have hfs := vec_index hfn
            have hev : ie.val = e.val := by cases Result.ok_injective hie; exact U32.cast_Usize_val_eq e
            have hfv : if_.val = f.val := by cases Result.ok_injective hif_; exact U32.cast_Usize_val_eq f
            rw [hev] at hes
            rw [hfv] at hfs
            have hsub : σ.subst = τ.subst := by
              obtain ⟨en', hen', hs, _⟩ := he.node
              obtain ⟨fn', hfn', ht, _⟩ := hf.node
              simp only [Rd.envAt, hes, hfs, Option.map_some, Option.some.injEq] at hen' hfn'
              subst en'
              subst fn'
              exact Rd.SubstReads.functional hs (hsubst ▸ ht)
            obtain ⟨view1, hv1, hc⟩ := bind_eq_ok hc
            obtain ⟨md, hmd, hc⟩ := bind_eq_ok hc
            obtain ⟨mb, hmb, hc⟩ := bind_eq_ok hc
            split at hc
            · cases Result.ok_injective hc
              exact ⟨rfl, by simp⟩
            · rename_i hmdsat
              split at hc
              · cases Result.ok_injective hc
                exact ⟨rfl, by simp⟩
              · rename_i hmbsat
                obtain ⟨shifted, hshifted, hc⟩ := bind_eq_ok hc
                obtain ⟨bits, hbits, hc⟩ := bind_eq_ok hc
                obtain ⟨scan, hscan, hc⟩ := bind_eq_ok hc
                cases Result.ok_injective hv1
                have hread := closure_scan_read hi he hf bits scan hscan
                have hbitsval : bits.val = md.val ||| (mb.val >>> 1) := by
                  have hs := U64.ShiftRight_IScalar_spec mb 1#i32 (by decide) (by decide)
                  rw [hshifted, WP.spec_ok] at hs
                  have hb := Result.ok_injective hbits
                  cases hb
                  rw [UScalar.val_or, hs.1]
                  rfl
                cases scan with
                | inl pair =>
                  rcases pair with ⟨res, store⟩
                  obtain ⟨rfl, hn⟩ := hread
                  cases Result.ok_injective hc
                  exact ⟨rfl, fun h => False.elim (hn h)⟩
                | inr store =>
                  obtain ⟨rfl, hagree⟩ := hread
                  cases Result.ok_injective hc
                  refine ⟨rfl, fun _ => ⟨a, b, σ, τ, hshape, hi.maskOccupied rfl hmd,
                    hi.maskOccupied rfl hmb, hsub, ?_, ?_⟩⟩
                  · intro j hj
                    apply hagree j
                    simp only [hbitsval, Nat.testBit_or, Bool.or_eq_true]
                    exact .inl (hi.mentioned_mask_bit rfl hmd hmdsat hj)
                  · intro j hj
                    apply hagree j
                    simp only [hbitsval, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
                    exact .inr (by simpa [Nat.add_comm] using hi.mentioned_mask_bit rfl hmb hmbsat hj)


/-- The generated closure comparison satisfies its conversion contract. -/
theorem NeedsBC.sameClosure_spec (W : World) (names : verified_arena.Arena env.NameKey) :
    NeedsBC.SameClosureSpec W names := by
  intro self x y out hc G Δ A B hi hx hy hA hB hux huy
  obtain ⟨hen, hsame⟩ := same_closure_read hc hi hx hy
  rcases out with ⟨res, en⟩
  dsimp only at hen hsame
  subst en
  refine ⟨G, Δ, GhostExtends.refl G _, FrameGrows.refl Δ, hi, EngineExtends.refl _, ?_⟩
  intro answer hr htrue Δ'' hcurrent ho hp hs
  subst answer
  exact .convClosure (hsame hr)

end Kernel.Proof.Nbe
