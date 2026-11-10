import Proof.Nbe.ElimsBE
import Proof.Nbe.NeedsBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Reading a neutral slot determines its head and spine readings. -/
theorem Reads.neutral_inv {R v a h sp} (hr : ReadsVal R v a)
    (hs : R.slotVal v = some (.Neutral h sp)) :
    ∃ ch es, a = .neutral ch es ∧ Reads R .head h ch ∧ Reads R .spine sp es := by
  cases hr <;> simp_all

/-- A represented empty spine is precisely the zero spine handle. -/
theorem Reads.spine_empty_iff {R sp es} (hr : Reads R .spine sp es) : es = [] ↔ sp = 0#u32 := by
  constructor
  · intro he
    cases hr with
    | nil => rfl
    | snoc _ _ _ _ => simp at he
  · intro he
    subst sp
    exact hr.functional .nil

/-- A successful natural-value observation characterizes the input's literal reading. -/
theorem nat_value_spec {names self view v a o}
    (hv : nbe.Engine.view self = ok view) (hr : ReadsVal (Rd.ofEngine names self) v a)
    (h : nbe.View.nat_value view v = ok o) :
    (∀ b, o = some b → a = .nat b.val) ∧ (o = none → ∀ k, a ≠ .nat k) := by
  cases Result.ok_injective hv
  unfold nbe.View.nat_value at h
  obtain ⟨val, hval, h⟩ := bind_eq_ok h
  have hs := view_val_slot (names := names) hv hval
  cases hr with
  | nat hs' hn =>
    rw [hs'] at hs; cases hs
    obtain ⟨j, hj, h⟩ := bind_eq_ok h
    simp only [lift] at hj
    cases Result.ok_injective hj
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    cases Result.ok_injective h
    have hb := vec_index hb
    rw [U32.cast_Usize_val_eq] at hb
    obtain ⟨b', hb', hk⟩ := hn
    rw [hb] at hb'; cases hb'
    exact ⟨fun b he => by cases he; exact congrArg CVal.nat hk, by simp⟩
  | _ =>
    simp_all only [Option.some.injEq]
    subst val
    cases Result.ok_injective h
    exact ⟨by simp, by intros; simp⟩

/-- Appending eliminations preserves their rigid-variable bound. -/
theorem CElim.BelowAll.append {k xs ys} (hx : CElim.BelowAll k xs) (hy : CElim.BelowAll k ys) :
    CElim.BelowAll k (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih => cases x with
    | app a => exact ⟨hx.1, ih hx.2⟩
    | proj n i => exact ih hx

/-- Single application performs beta reduction, computes literal successors, or extends a neutral. -/
theorem apply_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (hnat : NeedsBE.NatSpec W names) (hneutral : NeedsBE.NeutralAppSpec W names) :
    Contract.apply W names (Proof.Core.body fs) := by
  intro self f arg out h G Δ a b hinv ha hb hba hbb huf hub
  let o := G.pairOrigin f arg
  have huo : o.Allows Δ := LocalOrigin.join_allows huf hub
  have hof : (G.handles.val f).Refines o := LocalOrigin.Refines.join_left _ _
  have hoa : (G.handles.val arg).Refines o := LocalOrigin.Refines.join_right huf hub
  dsimp only [Proof.Core.apply, Proof.Core.body] at h
  obtain ⟨view, hv, h⟩ := bind_eq_ok h
  obtain ⟨node, hn, h⟩ := bind_eq_ok h
  have hslot := view_val_slot (names := names) hv hn
  have neutral : ∀ hd sp, node = .Neutral hd sp →
      (∀ ch es, Reads (Rd.ofEngine names self) .head hd ch →
        Reads (Rd.ofEngine names self) .spine sp es → ¬ SuccLit W ch es b) →
      (do let (v, self1) ← nbe.Engine.neutral_app self f (.App arg)
          ok (core.result.Result.Ok v, self1)) = ok out →
      EnginePost W names G Δ self out
        (fun Δ' G' => ValOut (fun k => a.Below k ∧ b.Below k) o
          (fun Δ'' c => Derives W Δ'' (.apply a b c)) Δ' G') := by
    intro hd sp he hnot hcall
    subst node
    obtain ⟨ch, es, rfl, hhead, hsp⟩ := ha.neutral_inv hslot
    obtain ⟨⟨v, self1⟩, happ, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨G1, Δ1, hg, hf, hinv1, hx, hq⟩ :=
      hneutral self f (.App arg) v self1 happ G Δ ch es (.app b) o hinv ha (.app hb)
        huo hof (by intro v he; cases he; exact hoa)
    obtain ⟨hr, hu⟩ := hq v rfl
    refine ⟨G1, Δ1, hg, hf, hinv1, hx, fun r he => ?_⟩
    cases he
    exact ⟨_, hr, fun k hk => ⟨hk.1.1, hk.1.2.append ⟨hk.2, trivial⟩⟩, hu,
      fun _ _ _ _ _ => .neutralApp (hnot ch es hhead hsp)⟩
  cases node with
  | Neutral hd sp =>
    dsimp only at h
    cases hd with
    | Const n levels cls =>
      dsimp only at h
      by_cases hsp0 : sp = 0#u32
      · subst sp
        simp only at h
        cases cls with
        | Constructor =>
          obtain ⟨isSucc, hsucc, h⟩ := bind_eq_ok h
          have hsucc' : isSucc = true ↔ W.known.nat_succ = some n := by
            rw [hinv.world.known]
            cases hk : self.known.nat_succ with
            | none => simp [hk, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hsucc; simp [← hsucc]
            | some n' =>
              simp [hk, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
                core.cmp.PartialEqU32, UScalar.eq_equiv] at hsucc
              simp [← hsucc, eq_comm, UScalar.eq_equiv]
          cases isSucc with
          | false =>
            apply neutral _ _ rfl ?_ h
            intro ch es hhead hsp ⟨n', us, k, hknown, he, hes, hearg⟩
            cases hhead
            cases he
            exact Bool.false_ne_true (hsucc'.mpr hknown)
          | true =>
            obtain ⟨view2, hv2, h⟩ := bind_eq_ok h
            obtain ⟨nat, hvalue, h⟩ := bind_eq_ok h
            have hvnat := nat_value_spec hv2 hb hvalue
            cases nat with
            | none =>
              apply neutral _ _ rfl ?_ h
              intro ch es hhead hsp ⟨n', us, k, hknown, he, hes, hearg⟩
              exact hvnat.2 rfl k hearg
            | some num =>
              have hbb' := hvnat.1 num rfl
              obtain ⟨nat2, hvalue2, h⟩ := bind_eq_ok h
              have heq : nat2 = some num := by rw [hvalue] at hvalue2; exact Result.ok_injective hvalue2.symm
              subst nat2
              obtain ⟨num2, hunwrap, h⟩ := bind_eq_ok h
              cases Result.ok_injective hunwrap
              obtain ⟨one, hone, h⟩ := bind_eq_ok h
              cases Result.ok_injective hone
              obtain ⟨sum, hsum, h⟩ := bind_eq_ok h
              cases Result.ok_injective hsum
              obtain ⟨⟨v, self1⟩, hmake, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              obtain ⟨ch, es, rfl, hhead, hsp⟩ := ha.neutral_inv hslot
              cases hhead with
              | const hnm hlevels =>
                have he : es = [] := hsp.functional .nil
                subst es
                subst b
                obtain ⟨G1, Δ1, hg, hf, hinv1, hx, hq⟩ := hnat _ _ _ _ hmake G Δ hinv
                obtain ⟨hr, hu⟩ := hq v rfl
                refine ⟨G1, Δ1, hg, hf, hinv1, hx, fun r he => ?_⟩
                cases he
                exact ⟨_, hr, (fun _ _ => True.intro),
                  by rw [hu]; exact LocalOrigin.Refines.independent _,
                  fun _ _ _ _ _ => .succLit (hsucc'.mp rfl)⟩
        | _ =>
          apply neutral _ _ rfl ?_ h
          intro ch es hhead hsp ⟨n', us, k, hknown, he, hes, hearg⟩
          cases hhead
          cases he
      · simp only [hsp0] at h
        split at h
        · contradiction
        · apply neutral _ _ rfl ?_ h
          intro ch es hhead hsp ⟨n', us, k, hknown, he, hes, hearg⟩
          exact hsp0 (hsp.spine_empty_iff.mp hes)
    | _ =>
      apply neutral _ _ rfl ?_ h
      intro ch es hhead hsp ⟨n', us, k, hknown, he, hes, hearg⟩
      cases hhead
      cases he
  | Lam d env body =>
    obtain ⟨τ, rfl, henv⟩ := ha.lam_inv hslot
    obtain ⟨hol, hfree⟩ := hinv.handles.lam_parts hslot
    obtain ⟨⟨env1, self1⟩, hext, h⟩ := bind_eq_ok h
    obtain ⟨hx1, hok1, hr1, -, -, envs, ext, rfl, hold, hnew, hext1, hret⟩ :=
      extend_spec names self env arg env1 self1 τ b hinv.store.extended hext henv hb
    obtain ⟨G1, hinv1, hg1, scopes1, locals1, vals1, huenv1, href1⟩ :=
      hinv.extend hx1 hok1 ((extend_clearable hinv.clearable hext).extended) hold hnew hext1 hret henv.isSome hb.isSome (hol _ huf) hub
    have hx1 := hx1.issued (EvaluatorIssuance.of_eq rfl rfl scopes1 locals1 rfl vals1 rfl)
    have hor : (G1.termOrigin W Δ env1 body).Refines o := by
      apply LocalOrigin.Refines.join (href1.trans (LocalOrigin.Refines.join (hol.trans hof) hoa))
      exact termOrigin_refines huo (fun hf => hof.ne_independent (hfree hf))
    obtain ⟨G2, Δ2, hg2, hf2, hinv2, hx2, hq2⟩ :=
      ih.eval _ env1 body out h G1 Δ (τ.push b) hinv1 hr1 (hba.push hbb) huenv1 ((hinv.termScopes.closures f _ hslot huf).2)
    refine ⟨G2, Δ2, hg1.trans hg2 hx1, hf2, hinv2, hx1.trans hx2, fun r hr => ?_⟩
    obtain ⟨c, hc, hsc, hu, hat⟩ := hq2 r hr
    exact ⟨c, hc, fun k hk => hsc k (hk.1.push hk.2), hu.trans hor,
      (hat.restrict hor).mono fun _ hd => .beta hd⟩
  | _ =>
    obtain ⟨err, herr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, Δ, .refl _ _, .refl _, hinv, .refl _, fun _ h => by cases h⟩

end Kernel.Proof.Nbe
