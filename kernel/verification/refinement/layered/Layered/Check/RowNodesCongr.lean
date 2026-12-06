import SessionTheory.Rows

/-!
# Row readings over cells that agree at every slot

The cell walks of a row reading (`PiBodyAt`, `PiDomainAt`, `NodesAvoids`) read the cells only at the index of a slot. Two cell functions that agree at every slot's index therefore give the same raw uses, the same prefix supports, the same support conversions and the same written constructor telescope.
-/

set_option autoImplicit false

open Metalean Metalean.Checker.Value Leap.EndStatement Leap.SessionTheory

namespace Layered.Check

variable {H : Type} {index : H → Nat} {nodes₀ nodes₁ : Nat → Option (NodeView H)}

theorem piBodyAt_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {e : H} {k : Nat} {r : H}
    (h : PiBodyAt index nodes₀ e k r) : PiBodyAt index nodes₁ e k r := by
  induction h with
  | zero hc => exact .zero ((hN _).trans hc)
  | succ hc _ ih => exact .succ ((hN _).trans hc) ih

theorem piDomainAt_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {e : H} {k : Nat} {r : H}
    (h : PiDomainAt index nodes₀ e k r) : PiDomainAt index nodes₁ e k r := by
  induction h with
  | zero hc => exact .zero ((hN _).trans hc)
  | succ hc _ ih => exact .succ ((hN _).trans hc) ih

theorem nodesAvoids_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {e : H} {i : Nat}
    (h : NodesAvoids index nodes₀ e i) : NodesAvoids index nodes₁ e i := by
  induction h with
  | bound hc hne => exact .bound ((hN _).trans hc) hne
  | free hc => exact .free ((hN _).trans hc)
  | sort hc => exact .sort ((hN _).trans hc)
  | const hc => exact .const ((hN _).trans hc)
  | nat hc => exact .nat ((hN _).trans hc)
  | str hc => exact .str ((hN _).trans hc)
  | app hc _ _ ih1 ih2 => exact .app ((hN _).trans hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam ((hN _).trans hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi ((hN _).trans hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE ((hN _).trans hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj ((hN _).trans hc) ih

theorem rawUses_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {t : H} {np f : Nat} :
    RawUses index nodes₁ t np f ↔ RawUses index nodes₀ t np f :=
  ⟨fun ⟨b, hb, hav⟩ => ⟨b, piBodyAt_nodes (fun h => (hN h).symm) hb, fun h => hav (nodesAvoids_nodes hN h)⟩,
   fun ⟨b, hb, hav⟩ => ⟨b, piBodyAt_nodes hN hb, fun h => hav (nodesAvoids_nodes (fun h => (hN h).symm) h)⟩⟩

theorem rawSupport_of_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {t : H} {np g j : Nat}
    (h : RawSupport index nodes₀ t np g j) : RawSupport index nodes₁ t np g j := by
  have back : ∀ {d : H} {i : Nat}, ¬ NodesAvoids index nodes₀ d i → ¬ NodesAvoids index nodes₁ d i :=
    fun hav h => hav (nodesAvoids_nodes (fun h => (hN h).symm) h)
  induction h with
  | direct hj hd hav => exact .direct hj (piDomainAt_nodes hN hd) (back hav)
  | trans _ hj hd hav ih => exact .trans ih hj (piDomainAt_nodes hN hd) (back hav)

theorem rawSupport_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {t : H} {np g j : Nat} :
    RawSupport index nodes₁ t np g j ↔ RawSupport index nodes₀ t np g j :=
  ⟨rawSupport_of_nodes (fun h => (hN h).symm), rawSupport_of_nodes hN⟩

theorem supportConv_of_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {ζ : Sigs} {E : Env ζ} {t : H}
    {nl np k : Nat} {PW posCtx : Ctx ζ nl 0 (np + k)} {p : Perm k} {nf : Nat} {g : Fin k}
    (h : SupportConv index E nodes₀ t PW posCtx p nf g) : SupportConv index E nodes₁ t PW posCtx p nf g := by
  obtain ⟨m, ΓS, incl, A, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨m, ΓS, incl, A, τ, h1, h2, fun j hj => (rawSupport_nodes hN).trans (h3 j hj), h4, h5, h6,
    fun q' hq' hnf hmen => ?_, h8⟩
  obtain ⟨hlt, hsup, huse, v, hv, hτ⟩ := h7 q' hq' hnf hmen
  exact ⟨hlt, (rawSupport_nodes hN).mpr hsup, (rawUses_nodes hN).mpr huse, v, hv, hτ⟩

/-- The written constructor telescope moves to cells that agree at every slot. -/
theorem writtenCtorTele_of_nodes (hN : ∀ h, nodes₁ (index h) = nodes₀ (index h)) {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable H E pre} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {dec : IndBlockDecor E η} {t : H} {ty : Expr ζ ι.nlevels 0}
    (h : WrittenCtorTele index E η B nodes₀ t sSort c hi dec ty) :
    WrittenCtorTele index E η B nodes₁ t sSort c hi dec ty := by
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hhd, huses, hsupp⟩ := h
  exact ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, hhd, fun f hf => (rawUses_nodes hN).trans (huses f hf),
    fun g => supportConv_of_nodes hN (hsupp g)⟩

end Layered.Check
