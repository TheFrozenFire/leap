import Layered.Check.Ctors
import Layered.Check.LitReplays
import Layered.Check.LitOcc

/-!
# Constructor certificates under another known table

The certificates `check_ctor` leaves read only literal-free inputs when the constructor type has no literal of a
gated kind and the frame's locals hold none. Then they replay under any known table that agrees with the world's
on the slots the derivation rules read outside the gated literals.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- What moves a certificate read in `W` with locals table `T` and frame `Δ` to the known table `k'`: the tables
agree outside the gate, the rows and the frame's locals in `F` hold no gated literal, and `Δ` is current. -/
def LitFrame (W : World) (g : LitGate) (F : Nat → Prop) (k' : nbe.Known) (T : LocalTable) (Δ : Ctx) : Prop :=
  KnownAgrees W.known k' g ∧ LitWorld W g F ∧ LitTable W g F T Δ.context ∧ OFrame T Δ (.dependent Δ.context) Δ

section
variable {rows : U32 → Option env.Decl} {W : World} {g : LitGate} {F : Nat → Prop} {k' : nbe.Known}
  {T : LocalTable} {Δ : Ctx}

theorem Replays.lit_form (hL : LitFrame W g F k' T Δ) {f : Form} (h : Replays W T Δ f)
    (hin : LitInputs W g F f) : Replays { W with known := k' } T Δ f ∧ LitOutputs W g F f :=
  ⟨Replays.lit_transport hL.1 hL.2.1 hL.2.2.1 h hin, Replays.lit_outputs hL.1 hL.2.1 hL.2.2.1 h hin hL.2.2.2⟩

theorem ConvReplays.lit (hL : LitFrame W g F k' T Δ) {a b : CVal} (h : ConvReplays W T Δ a b)
    (ha : LitVal W g F a) (hb : LitVal W g F b) : ConvReplays { W with known := k' } T Δ a b := fun Δ' hf =>
  (h Δ' hf).imp (fun d => (Derives.lit_transport_of hL.1 hL.2.1 d (hL.2.2.1.ctx hf)
      (show LitInputs W g F (.conv a b) from ⟨ha, hb⟩)).2)
    (fun d => (Derives.lit_transport_of hL.1 hL.2.1 d (hL.2.2.1.ctx hf)
      (show LitInputs W g F (.conv b a) from ⟨hb, ha⟩)).2)

theorem ParamCert.lit (hL : LitFrame W g F k' T Δ) {en : nbe.Engine} {d p : U32} (h : ParamCert W T Δ en d p)
    (hd : LitTerm W g F d)
    (hpt : ∀ i pt o, arenaCell en.t.scope.nodes p.val = some (.Free i) → en.locals.val[i.val]? = some (pt, o) →
      LitTerm W g F pt) :
    ParamCert { W with known := k' } T Δ en d p := by
  obtain ⟨i, pt, o, va, vb, hc, hl, hRa, hRb, hcv⟩ := h
  obtain ⟨hRa', hva⟩ := Replays.lit_form hL hRa ⟨litEnvFor_empty _ _ _ _, hd⟩
  obtain ⟨hRb', hvb⟩ := Replays.lit_form hL hRb ⟨litEnvFor_empty _ _ _ _, hpt i pt o hc hl⟩
  exact ⟨i, pt, o, va, vb, hc, hl, hRa', hRb', ConvReplays.lit hL hcv hva hvb⟩

theorem FieldCert.lit (hL : LitFrame W g F k' T Δ) {d : U32} {ul : Lvl} (h : FieldCert W T Δ d ul)
    (hd : LitTerm W g F d) : FieldCert { W with known := k' } T Δ d ul := by
  obtain ⟨τ, u, hI, hWh, hlv⟩ := h
  obtain ⟨hI', hτ⟩ := Replays.lit_form hL hI ⟨litEnvFor_empty _ _ _ _, hd⟩
  exact ⟨τ, u, hI', (Replays.lit_form hL hWh hτ).1, hlv⟩

theorem CtorArg.lit (hL : LitFrame W g F k' T Δ) {ck ck' : check.Checker} {np : Usize} {ps : Slice U32}
    {ul : Lvl} {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {count : Nat}
    {ra : RawTerm} {a x : U32} {q : U32 × RawTerm} {qs : List (U32 × RawTerm)} {rf rf' : alloc.vec.Vec U32}
    {sh sh' : alloc.vec.Vec (Option (U32 × Usize))}
    (h : CtorArg rows W T Δ ck ck' np ps ul f inds lvls count ra a x q qs rf rf' sh sh')
    (ha : LitTerm W g F a)
    (hpt : ∀ y ∈ ps.val, ∀ i pt o, arenaCell ck'.en.t.scope.nodes y.val = some (.Free i) →
      ck'.en.locals.val[i.val]? = some (pt, o) → LitTerm W g F pt) :
    CtorArg rows { W with known := k' } T Δ ck ck' np ps ul f inds lvls count ra a x q qs rf rf' sh sh' := by
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · obtain ⟨h1, h2, h3, hp⟩ := h.1 hlt
    exact ⟨h1, h2, h3, ParamCert.lit hL hp ha (hpt x (List.mem_of_getElem? h1))⟩
  · obtain ⟨hf, rest⟩ := h.2 hge
    exact ⟨FieldCert.lit hL hf ha, rest⟩

theorem CtorStep.lit (hL : LitFrame W g F k' T Δ) {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {a x : U32}
    (hn : ∀ y, W.node y = arenaCell ckF.en.t.scope.nodes y.val)
    (h : CtorStep rows W T Δ ckF np ps ul f inds lvls s a x s')
    (ha : ∀ ra, RawTermDenotes (arenaCell ckF.en.t.scope.nodes) a ra → ¬ RawHasLit g ra ∧ ∀ i, ¬ RawFree ra i)
    (hF : ∀ q ∈ s.1, F q.1.val)
    (hpt : ∀ y ∈ ps.val, ∀ i pt o, arenaCell ckF.en.t.scope.nodes y.val = some (.Free i) →
      ckF.en.locals.val[i.val]? = some (pt, o) → LitTerm W g F pt) :
    CtorStep rows { W with known := k' } T Δ ckF np ps ul f inds lvls s a x s' := by
  obtain ⟨ck0, q, ra, d, h1, h2, h3, h4, h5, hra, hd, harg⟩ := h
  obtain ⟨hnl, hnf⟩ := ha ra hra
  have hargs : ∀ (g' : LitGate), ∀ y ∈ s.1.map (fun q => RawTerm.free q.1), ¬ RawHasLit g' y :=
    fun _ => RawHasLit.not_free_map (·.1) s.1
  have hdl : LitTerm W g F d := RawTermDenotes.litTerm hn hd
    (fun hl => hnl (RawHasLit.substBlock (hargs g) hl))
    (fun i hi => by
      rcases RawFree.substBlock hi with h' | ⟨y, hy, hfy⟩
      · exact absurd h' (hnf i)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        simp only [RawFree] at hfy
        subst hfy
        exact hF p hp)
  exact ⟨ck0, q, ra, d, h1, h2, h3, h4, h5, hra, hd, CtorArg.lit hL harg hdl hpt⟩

theorem CtorStep.prefix {W' : World} {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32}
    {s s' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {a x : U32}
    (h : CtorStep rows W' T Δ ckF np ps ul f inds lvls s a x s') : ∃ q, s'.1 = s.1 ++ [q] := by
  obtain ⟨_, q, _, _, h1, -⟩ := h
  exact ⟨q, h1⟩

theorem CtorTele.lit (hL : LitFrame W g F k' T Δ) {ckF : check.Checker} {np : Usize} {ps : Slice U32} {ul : Lvl}
    {f : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32}
    (hn : ∀ y, W.node y = arenaCell ckF.en.t.scope.nodes y.val)
    (hpt : ∀ y ∈ ps.val, ∀ i pt o, arenaCell ckF.en.t.scope.nodes y.val = some (.Free i) →
      ckF.en.locals.val[i.val]? = some (pt, o) → LitTerm W g F pt)
    {s s'' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {e ef : U32}
    {xs : List U32}
    (h : CtorTele (arenaCell ckF.en.t.scope.nodes) (CtorStep rows W T Δ ckF np ps ul f inds lvls) s e xs s'' ef) :
    (∃ r, RawTermDenotes (arenaCell ckF.en.t.scope.nodes) e r ∧ ¬ RawHasLit g r ∧ ∀ i, ¬ RawFree r i) →
    (∀ q ∈ s''.1, F q.1.val) →
    CtorTele (arenaCell ckF.en.t.scope.nodes) (CtorStep rows { W with known := k' } T Δ ckF np ps ul f inds lvls)
      s e xs s'' ef ∧ ∃ t, s''.1 = s.1 ++ t := by
  induction h with
  | stop hc hnp => exact fun _ _ => ⟨.stop hc hnp, [], by simp⟩
  | @pi s0 s1 s2 e0 a b x xs0 ef0 hc hp _ ih =>
    intro hr hF
    obtain ⟨re, hre, hl, hfr⟩ := hr
    obtain ⟨ra, rb, rfl, hra, hrb⟩ := raw_inv hc hre
    obtain ⟨hT', t, ht⟩ := ih ⟨rb, hrb, fun h' => hl (.inr h'), fun i hi => hfr i (.inr hi)⟩ hF
    obtain ⟨q, hq⟩ := CtorStep.prefix hp
    have ha : ∀ ra', RawTermDenotes (arenaCell ckF.en.t.scope.nodes) a ra' →
        ¬ RawHasLit g ra' ∧ ∀ i, ¬ RawFree ra' i := by
      intro ra' hra'
      cases RawTermDenotes.functional hra' hra
      exact ⟨fun h' => hl (.inl h'), fun i hi => hfr i (.inl hi)⟩
    have hF0 : ∀ q ∈ s0.1, F q.1.val := fun q' hq' => hF q' (by rw [ht, hq]; simp [hq'])
    exact ⟨.pi hc (CtorStep.lit hL hn hp ha hF0 hpt) hT', q :: t, by rw [ht, hq]; simp⟩

end

end Layered.Check
