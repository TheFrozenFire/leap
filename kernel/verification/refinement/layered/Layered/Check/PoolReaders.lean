import Layered.Check.StorePool
import Layered.Check.HolderTransport

/-! Transport of pooled stores between the readers eligible to select them. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem StorePoolEntryOK.reframe {a b : parse.Input} {rows s} (entry : StorePoolEntryOK a rows s)
    (terms : b.t = a.t) (env : b.env = a.env) (ctx : b.context = a.context)
    (gen : b.generations = a.generations) (capture : b.context_reset = false → a.context_reset = false)
    (jobs : b.jobs = a.jobs) (batch : b.pending_batch = a.pending_batch) :
    StorePoolEntryOK b rows s := by
  rcases entry with fresh | ⟨tag, gs, dead, bound, holder, named, readers⟩
  · exact .inl fresh
  refine .inr ⟨tag, gs, dead, gen ▸ bound, by rw [terms, env]; exact holder, by rw [env]; exact named, ?_⟩
  intro reader context eligible same
  have previous : PoolEligible a reader context := by
    cases eligible with
    | captured h => rw [env, ctx]; exact .captured (capture h)
    | queued member => rw [env]; exact .queued (jobs ▸ member)
    | batch installed member => exact .batch (batch ▸ installed) member
  simpa only [terms, env] using readers reader context previous same

/-- After a mask and before a new context capture, retained batch jobs still read the batch environment. -/
theorem StorePoolEntryOK.after_mask {i out : parse.Input} {rows rows' s} (entry : StorePoolEntryOK i rows s)
    (reset : out.context_reset = true) (jobs : out.jobs.val = [])
    (batch : out.pending_batch = i.pending_batch) (terms : out.t = i.t)
    (gens : out.generations = i.generations) (keys : out.env.name_keys = i.env.name_keys)
    (names : out.env.names = i.env.names) (rowsKept : RowsKept i.env out.env)
    (newRows : EnvRows out.env rows') : StorePoolEntryOK out rows' s := by
  rcases entry with fresh | ⟨tag, gen, dead, bound, holder, positive, eligible⟩
  · exact .inl fresh
  refine .inr ⟨tag, gen, dead, gens ▸ bound, ?_, ?_, ?_⟩
  · rw [terms]
    exact holder.grow (.refl _) (.refl _) (by rw [keys]; exact .refl _) (by rw [names]; exact .refl _) rowsKept
  · rw [names]; exact positive
  · intro reader ctx reads equal
    cases reads with
    | captured live => rw [reset] at live; contradiction
    | queued member => rw [jobs] at member; cases member
    | batch installed member =>
      obtain ⟨tagEq, jr, G, _, known, envOK, inv, empty⟩ := eligible _ _ (.batch (batch ▸ installed) member) equal
      refine ⟨tagEq, jr, G, ?_, known, terms ▸ envOK, terms ▸ inv, empty⟩
      intro readerEq
      funext n
      exact Result.ok_injective ((envOK.table.map n).symm.trans (readerEq ▸ newRows.map n))

end Layered.Check
