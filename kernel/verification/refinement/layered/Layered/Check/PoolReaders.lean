import Layered.Check.StorePool
import Layered.Check.PooledNameRows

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
  · exact .inl ⟨fresh.1, by rw [terms, env]; exact fresh.2.1, fresh.2.2⟩
  refine .inr ⟨tag, gs, dead, gen ▸ bound, by rw [terms, env]; exact holder, by rw [env]; exact named, ?_⟩
  intro reader context eligible same
  have previous : PoolEligible a reader context := by
    cases eligible with
    | captured h => rw [env, ctx]; exact .captured (capture h)
    | queued member => rw [env]; exact .queued (jobs ▸ member)
    | batch installed member => exact .batch (batch ▸ installed) member
  simpa only [terms, env] using readers reader context previous same

/-- A store returned by a successful job can be pooled on a drained input. Only the
captured reader can select it there, and every positive entry names an existing row. -/
theorem StorePoolEntryOK.of_finished_job {inp : parse.Input} {rows} {s : nbe.Store} {tag : synthetic.Context} {G : Ghost}
    (gen : s.generation = some tag.generation) (dead : tag.live = false)
    (bound : tag.generation.val ≤ inp.generations.val)
    (agrees : inp.context_reset = false → tag.generation = inp.context.generation → tag = inp.context)
    (jobs : inp.jobs.val = []) (batch : inp.pending_batch = none)
    (holder : HolderOK inp.t inp.env s.verdict_known s.native)
    (known : KnownOK inp.env tag tag.known) (envOK : EnvOK inp.t inp.env tag rows)
    (values : StoreInv (staticWorld inp.t inp.env tag tag.known) G s inp.env)
    (empty : ∀ lid, G.locals s.context.val lid = none) : StorePoolEntryOK inp rows s := by
  refine .inr ⟨tag, gen, dead, bound, holder, ?_, ?_⟩
  · intro n hit
    obtain ⟨d, row⟩ := holder.has_decl hit
    exact envOK.rowsNamed n d (Result.ok_injective ((envOK.table.map n).symm.trans row))
  · intro reader ctx eligible same
    cases eligible with
    | captured live =>
      obtain rfl := agrees live same
      exact ⟨rfl, rows, G, fun _ => rfl, known, envOK, values, empty⟩
    | queued member => rw [jobs] at member; cases member
    | batch installed _ => rw [batch] at installed; cases installed

/-- After a mask and before a new context capture, retained batch jobs still read the batch environment. -/
theorem StorePoolEntryOK.after_mask {i out : parse.Input} {rows rows' s} (entry : StorePoolEntryOK i rows s)
    (reset : out.context_reset = true) (jobs : out.jobs.val = [])
    (batch : out.pending_batch = i.pending_batch) (terms : out.t = i.t)
    (gens : out.generations = i.generations) (keys : out.env.name_keys = i.env.name_keys)
    (names : out.env.names = i.env.names) (rowsKept : RowsKept i.env out.env)
    (newRows : EnvRows out.env rows') : StorePoolEntryOK out rows' s := by
  have moveHolder {key native} (h : HolderOK i.t i.env key native) : HolderOK out.t out.env key native := by
    rw [terms]
    exact h.grow (.refl _) (.refl _) (by rw [keys]; exact .refl _) (by rw [names]; exact .refl _) rowsKept
  rcases entry with ⟨none_, holder, values⟩ | ⟨tag, gen, dead, bound, holder, positive, eligible⟩
  · exact .inl ⟨none_, moveHolder holder, values⟩
  refine .inr ⟨tag, gen, dead, gens ▸ bound, moveHolder holder, ?_, ?_⟩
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
