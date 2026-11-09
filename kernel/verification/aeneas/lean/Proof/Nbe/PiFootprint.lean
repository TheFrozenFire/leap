import Proof.Nbe.Pis
import Proof.Nbe.BinderFootprintBT
import Proof.Nbe.FamilyFootprint

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A scalar callback preserves the common local prefix of three value inputs. -/
def Scalar3FootprintContract {α : Type} (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.V → nbe.V → nbe.V → Result (core.result.Result α nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self p q x out, f self p q x = ok out → ∀ G Δ P Q A,
    Inv W G Δ names self → ReadsVal (Rd.ofEngine names self) p P →
    ReadsVal (Rd.ofEngine names self) q Q → ReadsVal (Rd.ofEngine names self) x A →
    P.Below Δ.depth → Q.Below Δ.depth → A.Below Δ.depth →
    G.UsableVal Δ p → G.UsableVal Δ q → G.UsableVal Δ x →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → P.LocalPrefix W n → Q.LocalPrefix W n → A.LocalPrefix W n →
      LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2)

/-- A binder helper preserves the prefixes of both captures and its fresh variable's type. -/
theorem under_pair_footprint {α W names self dom p q out G Δ D P Q n}
    (fn : core.ops.function.FnOnce (nbe.V × nbe.V) (nbe.Engine × nbe.V)
      (core.result.Result α nbe.Failure × nbe.Engine))
    (callback : Scalar3FootprintContract W names (fun self p q x => fn.call_once (p, q) (self, x)))
    (call : nbe.Engine.under fn self dom (p, q) = ok out) (inv : Inv W G Δ names self)
    (hd : ReadsVal (Rd.ofEngine names self) dom D) (hp : ReadsVal (Rd.ofEngine names self) p P)
    (hq : ReadsVal (Rd.ofEngine names self) q Q) (bd : D.Below Δ.depth)
    (bp : P.Below Δ.depth) (bq : Q.Below Δ.depth)
    (ud : G.UsableVal Δ dom) (up : G.UsableVal Δ p) (uq : G.UsableVal Δ q)
    (withinD : D.LocalPrefix W n) (withinP : P.LocalPrefix W n) (withinQ : Q.LocalPrefix W n) :
    LocalFootprint n self out.2 ∧ StorePrefixInv W (Rd.ofEngine names out.2) := by
  have safe := under_footprint_contract fn (fun _ _ => True) call inv hd ud withinD (by
    intro en x G1 Δ1 result entry withinX invoked
    obtain ⟨hp1, bp1, up1⟩ := entry.val hp bp up
    obtain ⟨hq1, bq1, uq1⟩ := entry.val hq bq uq
    obtain ⟨bx, ux⟩ := entry.argument bd ud
    obtain ⟨foot, prefixes⟩ := callback en p q x result invoked G1 Δ1 P Q (.rigidVar Δ.depth D)
      entry.inv hp1 hq1 entry.reads bp1 bq1 bx up1 uq1 ux n entry.inv.prefixes withinP withinQ withinX
    exact ⟨foot, prefixes, fun _ _ => trivial⟩)
  exact ⟨safe.1, safe.2.1⟩

/-- Π comparison's binder callback bounds both instantiated codomains before conversion. -/
theorem conv_pis_closure_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (instantiate : Val2FootprintContract W names (Proof.Core.instantiate fs))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs)) :
    Scalar3FootprintContract W names (fun self p q x =>
      Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once
        (Proof.Core.body fs) (p, q) (self, x)) := by
  intro self p q x out call G Δ P Q A inv hp hq hx bp bq bx up uq ux n prefixes withinP withinQ withinX
  dsimp only [Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once,
    Proof.Core.body] at call
  obtain ⟨⟨r1, en1⟩, first, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bound1⟩ := instantiate self p x _ first G Δ P A inv hp hx bp bx up ux
    n prefixes withinP withinX
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.instantiate self p x _ first G Δ P A inv hp hx bp bx up ux
  cases r1 with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1⟩
  | Ok b =>
    obtain ⟨B, hb, scopeB, useB, _⟩ := result1 b rfl
    obtain ⟨B', hb', withinB⟩ := bound1 b rfl
    cases Reads.functional hb' hb
    obtain ⟨⟨r2, en2⟩, second, call⟩ := bind_eq_ok call
    have uq1 := ghost1.usableVal frame1 hq uq
    have ux1 := ghost1.usableVal frame1 hx ux
    obtain ⟨foot2, prefixes2, bound2⟩ := instantiate en1 q x _ second G1 Δ1 Q A inv1
      (hq.mono growth1) (hx.mono growth1) (frame1.depth ▸ bq) (frame1.depth ▸ bx) uq1 ux1
      n prefixes1 withinQ withinX
    obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := ih.instantiate en1 q x _ second G1 Δ1 Q A inv1
      (hq.mono growth1) (hx.mono growth1) (frame1.depth ▸ bq) (frame1.depth ▸ bx) uq1 ux1
    cases r2 with
    | Err err => cases Result.ok_injective call; exact ⟨foot1.trans foot2, prefixes2⟩
    | Ok c =>
      obtain ⟨C, hc, scopeC, useC, _⟩ := result2 c rfl
      obtain ⟨C', hc', withinC⟩ := bound2 c rfl
      cases Reads.functional hc' hc
      have ub1 := useB _ (frame1.allows (LocalOrigin.join_allows up ux))
      obtain ⟨foot3, prefixes3⟩ := conv en2 b c out call G2 Δ2 B C inv2 (hb.mono growth2) hc
        ((frame1.trans frame2).depth ▸ scopeB _ ⟨bp, bx⟩)
        (frame2.depth ▸ scopeC _ ⟨frame1.depth ▸ bq, frame1.depth ▸ bx⟩)
        (ghost2.usableVal frame2 hb ub1) (useC _ (frame2.allows (LocalOrigin.join_allows uq1 ux1)))
        n prefixes2 withinB withinC
      exact ⟨(foot1.trans foot2).trans foot3, prefixes3⟩

/-- Domain comparison followed by a common fresh-variable comparison. -/
noncomputable def compareDomainsUnder (fs : Proof.Core.Functions)
    (fn : core.ops.function.FnOnce (nbe.V × nbe.V) (nbe.Engine × nbe.V)
      (core.result.Result Bool nbe.Failure × nbe.Engine))
    (self : nbe.Engine) (x y : nbe.V) : Result (core.result.Result Bool nbe.Failure × nbe.Engine) := do
  let (r1, en1) ← Proof.Core.lam_domain fs self x
  match r1 with
  | .Ok dx =>
    let (r2, en2) ← Proof.Core.lam_domain fs en1 y
    match r2 with
    | .Ok dy =>
      let (r3, en3) ← Proof.Core.conv fs en2 dx dy
      match r3 with
      | .Ok equal => if equal then nbe.Engine.under fn en3 dx (x, y) else ok (r3, en3)
      | .Err _ => ok (r3, en3)
    | .Err err => ok (.Err err, en2)
  | .Err err => ok (.Err err, en1)

/-- Domain comparisons and their common binder callback preserve the original pair's prefix. -/
theorem compareDomainsUnder_footprint {W names fs} (ih : CoreSpec W names fs)
    (fn : core.ops.function.FnOnce (nbe.V × nbe.V) (nbe.Engine × nbe.V)
      (core.result.Result Bool nbe.Failure × nbe.Engine))
    (callback : Scalar3FootprintContract W names (fun self p q x => fn.call_once (p, q) (self, x)))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs)) :
    Scalar2FootprintContract W names (compareDomainsUnder fs fn) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  unfold compareDomainsUnder at call
  obtain ⟨⟨r1, en1⟩, first, call⟩ := bind_eq_ok call
  obtain ⟨foot1, prefixes1, bound1⟩ := ih.lam_domain_footprint self x _ first G Δ a inv hx ba ux
    n prefixes withinA
  obtain ⟨G1, Δ1, ghost1, frame1, inv1, growth1, result1⟩ := ih.lam_domain self x _ first G Δ a inv hx ba ux
  cases r1 with
  | Err err => cases Result.ok_injective call; exact ⟨foot1, prefixes1⟩
  | Ok dx =>
    obtain ⟨D, hd, scopeD, useD, _⟩ := result1 dx rfl
    obtain ⟨D', hd', withinD⟩ := bound1 dx rfl
    cases Reads.functional hd' hd
    obtain ⟨⟨r2, en2⟩, second, call⟩ := bind_eq_ok call
    have uy1 := ghost1.usableVal frame1 hy uy
    obtain ⟨foot2, prefixes2, bound2⟩ := ih.lam_domain_footprint en1 y _ second G1 Δ1 b inv1
      (hy.mono growth1) (frame1.depth ▸ bb) uy1 n prefixes1 withinB
    obtain ⟨G2, Δ2, ghost2, frame2, inv2, growth2, result2⟩ := ih.lam_domain en1 y _ second G1 Δ1 b inv1
      (hy.mono growth1) (frame1.depth ▸ bb) uy1
    have ghost02 := ghost1.trans ghost2 growth1
    have frame02 := frame1.trans frame2
    have growth02 := growth1.trans growth2
    have foot02 := foot1.trans foot2
    cases r2 with
    | Err err => cases Result.ok_injective call; exact ⟨foot02, prefixes2⟩
    | Ok dy =>
      obtain ⟨E, he, scopeE, useE, _⟩ := result2 dy rfl
      obtain ⟨E', he', withinE⟩ := bound2 dy rfl
      cases Reads.functional he' he
      obtain ⟨⟨r3, en3⟩, compared, call⟩ := bind_eq_ok call
      have ud1 := useD _ (frame1.allows ux)
      have ud2 := ghost2.usableVal frame2 hd ud1
      have ue2 := useE _ (frame2.allows uy1)
      obtain ⟨foot3, prefixes3⟩ := conv en2 dx dy _ compared G2 Δ2 D E inv2 (hd.mono growth2) he
        (frame02.depth ▸ scopeD _ ba) (frame2.depth ▸ scopeE _ (frame1.depth ▸ bb)) ud2 ue2
        n prefixes2 withinD withinE
      obtain ⟨G3, Δ3, ghost3, frame3, inv3, growth3, _⟩ := ih.conv en2 dx dy _ compared G2 Δ2 D E inv2
        (hd.mono growth2) he (frame02.depth ▸ scopeD _ ba) (frame2.depth ▸ scopeE _ (frame1.depth ▸ bb)) ud2 ue2
      cases r3 with
      | Err err => cases Result.ok_injective call; exact ⟨foot02.trans foot3, prefixes3⟩
      | Ok equal =>
        cases equal with
        | false => cases Result.ok_injective call; exact ⟨foot02.trans foot3, prefixes3⟩
        | true =>
          have ghost03 := ghost02.trans ghost3 growth02
          have frame03 := frame02.trans frame3
          have growth03 := growth02.trans growth3
          obtain ⟨foot4, prefixes4⟩ := under_pair_footprint fn callback call inv3
            (hd.mono (growth2.trans growth3)) (hx.mono growth03) (hy.mono growth03)
            (frame03.depth ▸ scopeD _ ba) (frame03.depth ▸ ba) (frame03.depth ▸ bb)
            (ghost3.usableVal frame3 (hd.mono growth2) ud2)
            (ghost03.usableVal frame03 hx ux) (ghost03.usableVal frame03 hy uy)
            withinD withinA withinB
          exact ⟨(foot02.trans foot3).trans foot4, prefixes4⟩

/-- Π conversion bounds its domains and fresh-variable codomain comparison in one common prefix. -/
theorem conv_pis_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (callback : Scalar3FootprintContract W names (fun self p q x =>
      Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs (p, q) (self, x)))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs)) :
    Scalar2FootprintContract W names (Proof.Core.conv_pis (Proof.Core.body fs)) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  apply compareDomainsUnder_footprint ih
    ⟨Proof.Core.conv_pis.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs⟩ callback conv
    self x y out ?_ G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  dsimp only [Proof.Core.conv_pis, Proof.Core.body] at call
  unfold compareDomainsUnder
  convert call using 1 <;> rfl

/-- Lambda conversion bounds domain comparison and the full-checking binder callback. -/
theorem conv_lambdas_footprint_body {W names fs} (ih : CoreSpec W names fs)
    (callback : Scalar3FootprintContract W names (fun self p q x =>
      Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs (p, q) (self, x)))
    (conv : Scalar2FootprintContract W names (Proof.Core.conv fs)) :
    Scalar2FootprintContract W names (Proof.Core.conv_lambdas (Proof.Core.body fs)) := by
  intro self x y out call G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  apply compareDomainsUnder_footprint ih
    ⟨Proof.Core.conv_lambdas.closure.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultBoolFailure.call_once fs⟩ callback conv
    self x y out ?_ G Δ a b inv hx hy ba bb ux uy n prefixes withinA withinB
  dsimp only [Proof.Core.conv_lambdas, Proof.Core.body] at call
  unfold compareDomainsUnder
  convert call using 1 <;> rfl

end Kernel.Proof.Nbe
