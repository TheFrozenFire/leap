namespace Kernel.Proof.Nbe

/-! # Why the fragment's order counts supports

An order that adds the sizes of a link's evidence to the sizes of the runs
recorded with it does not decrease at the application body with the function
from a cell: the function cell's link already contains the closure's
certificate, and the child's links charge it again, so the child's measure is
at least the parent's for every size of the runs (`app_rank_fails`,
`app_chain_rank_fails`). The support order counts the trace nodes a call
records, shared evidence once (`supportOrder`), and drops the parent's generic
inference node there (`BodyCoherenceT.app_case`). -/

/-- **The additive rank fails at an application body**, for every size of the
runs. A cell holding the closure `F` carries `F`'s certificate (`cs`, with its
captures' rank `C`) within its link rank `n`; the argument's designation for
`F`'s rigid variable is a `sameOcc` link of rank `n` plus the argument's
generic and actual evaluations (`sxg`, `sX`). The body call's rank (the larger
of the captures' and the designation's, plus the certificate, the β run `sβ`
and the observation `sv`) is at least the parent's `n + sb + se + sv` once the
certificate is as large as the parent's runs. -/
theorem app_rank_fails (sb se sv sxg sX sβ : Nat) (hb : sxg + 1 ≤ sb) (he : sX + sβ + 2 ≤ se) :
    ∃ n C cs, C + cs ≤ n ∧ n + sb + se + sv ≤ max C (n + sxg + sX) + cs + sβ + sv :=
  ⟨sb + se, 0, sb + se, by omega, by omega⟩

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
