module

@[expose] public section

namespace KernelModel

/-- A declaration-check attempt's observations at the captured cancellation location. -/
inductive PollToken where
  | never
  | atLoc (location : Nat) (answers : Nat → Bool) (offset : Nat)

namespace PollToken

def poll : PollToken → Bool × PollToken
  | .never => (false, .never)
  | .atLoc l answers i => (answers i, .atLoc l answers (i + 1))

theorem poll_never : poll .never = (false, .never) := rfl

/-- The pass reply belongs to the captured location and starts at its first observation. -/
def StartsAt : PollToken → PollToken → Prop
  | .never, .never => True
  | .atLoc l _ _, .atLoc m _ j => l = m ∧ j = 0
  | _, _ => False

/-- The polls consumed by one attempt before the budget is released. -/
inductive Reads : PollToken → List Bool → PollToken → Prop where
  | nil (t) : Reads t [] t
  | cons {t b t' bs u} : t.poll = (b, t') → Reads t' bs u → Reads t (b :: bs) u

theorem reads_never {bs t} : Reads .never bs t ↔ t = .never ∧ ∀ b ∈ bs, b = false := by
  induction bs with
  | nil => constructor
           · intro h; cases h; simp
           · rintro ⟨rfl, _⟩; exact .nil _
  | cons b bs ih =>
    constructor
    · intro h
      cases h with
      | cons first tail =>
        cases first
        obtain ⟨rfl, rest⟩ := ih.mp tail
        exact ⟨rfl, fun x hx => (List.mem_cons.mp hx).elim id (rest x)⟩
    · rintro ⟨rfl, h⟩
      have hb := h b (List.mem_cons_self ..)
      subst b
      exact .cons rfl (ih.mpr ⟨rfl, fun x hx => h _ (List.mem_cons_of_mem _ hx)⟩)

theorem reads_atLoc (l : Nat) (answers : Nat → Bool) (i : Nat) (bs : List Bool) (t : PollToken) :
    Reads (.atLoc l answers i) bs t ↔
      bs = List.ofFn (fun j : Fin bs.length => answers (i + j.val)) ∧
        t = .atLoc l answers (i + bs.length) := by
  induction bs generalizing i with
  | nil => constructor
           · intro h; cases h; simp
           · rintro ⟨_, ht⟩; simpa using ht ▸ Reads.nil (.atLoc l answers (i + 0))
  | cons b bs ih =>
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, List.cons.injEq, List.length_cons]
    have shift (j : Fin bs.length) : i + (j.val + 1) = i + 1 + j.val := by omega
    simp only [shift, ← Nat.add_assoc, Nat.add_right_comm i bs.length 1]
    constructor
    · intro h
      cases h with
      | cons first tail =>
        cases first
        obtain ⟨seq, out⟩ := (ih (i + 1)).mp tail
        exact ⟨⟨rfl, seq⟩, out⟩
    · rintro ⟨⟨rfl, seq⟩, out⟩
      exact .cons rfl ((ih (i + 1)).mpr ⟨seq, out⟩)

end PollToken
end KernelModel
