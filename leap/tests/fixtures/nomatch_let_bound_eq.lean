inductive Tag where
  | ind (n : Nat)
  | ctor (n : Nat) (m : Nat)
  | recInfo (a b c : Nat)

def consumer (x : Tag)
    (_h1 : ∀ a b c, x = Tag.recInfo a b c → False)
    (_h2 : ∀ n m, x = Tag.ctor n m → False) : Nat :=
  match x with
  | .ind n => n
  | .ctor n m => False.elim (_h2 n m rfl)
  | .recInfo a b c => False.elim (_h1 a b c rfl)

def let_bound_nomatch (n : Nat) : Nat :=
  let c0 : Tag := .ind n
  consumer c0 (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)

theorem let_bound_nomatch_with_dep (n : Nat) : True := by
  let c0 : Tag := .ind n
  have hdep : c0 = .ind n := rfl
  let _ := hdep
  have _ : ∀ a b c, c0 = Tag.recInfo a b c → False := fun _ _ _ h => nomatch h
  exact trivial
