import Proof.Nbe.ProvenanceBody
import Proof.Nbe.ProvenanceOrder

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # The order on actual obligation instances

The transitions of `ProvenanceOrder.lean`, instantiated with the sizes of
actual derivations:
- `linkRun_beta`: a link's recorded application run, β at a closure whose
  ghost evidence is part of the link's, enters the closure's body coherence;
  the run's obligation keeps the link's evidence, so the body coherence sees
  the closure's evidence;
- `appFromCell_instance`: the application body with the function from a
  cell, with the argument's generic check and actual evaluation and the β
  body run taken from the generic inference and the actual evaluation;
- `app_chain_rank_fails`: the concrete ranks do not realize that transition.
  The body coherence's measure adds its generic inference to its cells'
  bound, and a designation's rank adds its occurrence's cells to its own
  runs. At the closure's body, the designation of the closure's rigid variable
  carries the argument's cells, bounded by the parent's `n`, and the
  certificate's body inference is part of the function cell's link, also
  bounded by `n`. The child measure charges `n` twice, so the shared evidence
  of `appFromCell` needs ranks that count a referenced derivation once,
  whichever links reference it. -/

/-- **A link's recorded β run enters the closure's body coherence with the
link's evidence.** -/
theorem linkRun_beta {W : World} {Δ d σ b a r t m own g} (h : DerivesS W Δ (.apply (.lam d σ b) a r) t)
    (ht : t ≤ own) (hg : g ≤ m) :
    ∃ sβ, DerivesS W Δ (.eval (σ.push a) b r) sβ ∧
      Transition ⟨.runSound, m, [t]⟩ ⟨.provInterp, m + own, []⟩ ∧
      Transition ⟨.bodyCoherence, m, [sβ]⟩ ⟨.runSound, m, [t]⟩ := by
  cases h with
  | beta hb => exact ⟨_, hb, .linkRun ht ObKind.noConfusion, .beta hg (by omega)⟩

/-- **The application body with the function from a cell, on actual runs.**
The generic inference infers the function, exposes its type and checks the
argument (inference `stx`, recorded conversion `sc`, and evaluation `sxg` when
the Π type uses it); the actual evaluation evaluates the function to a
closure, the argument (`sX`) and the closure's body under it (`sβ`). With the
closure's captures `C` and certificate `cs` inside the cell's link rank `n`,
the body coherence is below the parent's. -/
theorem appFromCell_instance {W : World} {Δ σg σa e f x bt r sb se sv n C cs}
    (hn : W.node e = some (.App f x)) (hg : DerivesS W Δ (.infer .full σg e bt) sb)
    (ha : DerivesS W Δ (.eval σa e r) se) (hr : IsLam r) (hC : C ≤ n) (hcs : cs ≤ n) :
    ∃ T P D tx sf sA sD stx sc sxg F Xa sF sX sβ dF σF bF, DerivesS W Δ (.infer .full σg f T) sf ∧
      DerivesS W Δ (.whnf T P) sA ∧ DerivesS W Δ (.dom P D) sD ∧ DerivesS W Δ (.infer .full σg x tx) stx ∧
      ConvEither W Δ D tx sc ∧ ((∃ Xg, DerivesS W Δ (.eval σg x Xg) sxg) ∨ sxg = 0) ∧
      DerivesS W Δ (.eval σa f F) sF ∧ F = .lam dF σF bF ∧ DerivesS W Δ (.eval σa x Xa) sX ∧
      DerivesS W Δ (.eval (σF.push Xa) bF r) sβ ∧
      Transition ⟨.bodyCoherence, max (max C cs) n, [sxg + stx + sc, sX, sβ, sv]⟩
        ⟨.bodyCoherence, n, [sb, se, sv]⟩ := by
  have hgen : ∃ T P D tx sf sA sD stx sc sxg, DerivesS W Δ (.infer .full σg f T) sf ∧
      DerivesS W Δ (.whnf T P) sA ∧ DerivesS W Δ (.dom P D) sD ∧ DerivesS W Δ (.infer .full σg x tx) stx ∧
      ConvEither W Δ D tx sc ∧ ((∃ Xg, DerivesS W Δ (.eval σg x Xg) sxg) ∨ sxg = 0) ∧
      sxg + stx + sc < sb := by
    cases hg with
    | appFullUses hn' h1 h2 _ h3 h4 h5 h5' _ h6 _ =>
      rw [hn] at hn'; cases hn'
      obtain ⟨_, h5, hle⟩ := ConvEither.of_oriented h5 h5'
      exact ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, Or.inl ⟨_, h6⟩, by omega⟩
    | appFullAvoids hn' h1 h2 _ h3 h4 h5 h5' _ _ =>
      rw [hn] at hn'; cases hn'
      obtain ⟨_, h5, hle⟩ := ConvEither.of_oriented h5 h5'
      exact ⟨_, _, _, _, _, _, _, _, _, 0, h1, h2, h3, h4, h5, Or.inr rfl, by omega⟩
    | _ => simp_all
  obtain ⟨T, P, D, tx, sf, sA, sD, stx, sc, sxg, h1, h2, h3, h4, h5, h6, hlt⟩ := hgen
  cases ha with
  | app hn' hF hX hap =>
    rw [hn] at hn'; cases hn'
    cases hap with
    | beta hb =>
      exact ⟨T, P, D, tx, sf, sA, sD, stx, sc, sxg, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, hF, rfl,
        hX, hb, .appFromCell hC hcs hlt (by omega)⟩
    | succLit => exact hr.elim
    | neutralApp => exact hr.elim
  | _ => simp_all

/-- **The concrete ranks charge the parent's evidence twice** at the
application body with the function from a cell, for all parent runs of an
application body.
The child's cell bound is at least the rank of the designation of the
closure's rigid variable: its occurrence's cells `nx`, the argument's generic
check `stx`, its compatibility chain `ch` and actual evaluation `sX`. The
child's measure adds the certificate's body inference `sbG`, its β run `sβ`
and the observation `sv`. The argument's cells and the function cell's
certificate (with its captures `C`) are both within the parent's `n`. -/
theorem app_chain_rank_fails (sb se sv : Nat) (hb : 0 < sb) (he : 2 ≤ se) :
    ∃ n nx C sbG stx ch sX sβ, nx ≤ n ∧ C + sbG ≤ n ∧ stx < sb ∧ sX + sβ + 2 ≤ se ∧
      n + sb + se + sv ≤ max C (nx + stx + ch + sX) + sbG + sβ + sv :=
  ⟨sb + se, sb + se, 0, sb + se, 0, 0, 0, 0, by omega, by omega, by omega, by omega, by omega⟩

end Kernel.Proof.Nbe
