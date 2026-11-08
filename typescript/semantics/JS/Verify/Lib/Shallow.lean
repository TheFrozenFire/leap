import JS.Shallow.Expr
import JS.Verify.Lib.Order

namespace JS.Verify.Lib

open JS JS.Shallow

theorem seq_ok {σ ρ : Type} {m k : SM σ ρ Unit} {s s' : σ} (h : m s = .ok () s') :
    SM.seq m k s = k s' := by
  simp only [SM.seq, SM.bind, h]

theorem step_ok {σ ρ : Type} {f : σ → Option σ} {s s' : σ} (h : f s = some s') :
    SM.step (ρ := ρ) f s = .ok () s' := by
  simp only [SM.step, h]

/-- A `while` loop completes in a state satisfying `Q` when every iteration from the invariant
either exits into `Q` or completes its body into the invariant with a smaller measure. -/
theorem while_rule {σ ρ : Type} (μ : σ → Nat) (c : σ → Option Bool) (b : SM σ ρ Unit) (I Q : σ → Prop)
    (hstep : ∀ s, I s → (c s = some false ∧ Q s) ∨
      (c s = some true ∧ ∃ s', b s = .ok () s' ∧ I s' ∧ μ s' < μ s)) :
    ∀ s, I s → ∃ s', SM.whileLoop [] μ (SM.lift c) b s = .ok () s' ∧ Q s' := by
  suffices H : ∀ n s, μ s < n → I s → ∃ s', SM.whileLoop [] μ (SM.lift c) b s = .ok () s' ∧ Q s' from
    fun s => H _ s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro s hn hI
    rw [SM.whileLoop_eq]
    rcases hstep s hI with ⟨hc, hQ⟩ | ⟨hc, s', hb, hI', hlt⟩
    · exact ⟨s, by simp only [SM.lift, hc], hQ⟩
    · obtain ⟨s'', h1, h2⟩ := ih s' (by omega) hI'
      exact ⟨s'', by simp only [SM.lift, hc, hb, SM.afterBody, hlt, ite_true, h1], h2⟩

/-- `while_rule` for a `for` loop, whose measure decreases from the test to the update. -/
theorem for_rule {σ ρ : Type} (μ : σ → Nat) (c : σ → Option Bool) (u b : SM σ ρ Unit) (I Q : σ → Prop)
    (hstep : ∀ s, I s → (c s = some false ∧ Q s) ∨
      (c s = some true ∧ ∃ s' s'', b s = .ok () s' ∧ u s' = .ok () s'' ∧ I s'' ∧ μ s'' < μ s)) :
    ∀ s, I s → ∃ s', SM.forLoop [] μ (SM.lift c) u b s = .ok () s' ∧ Q s' := by
  suffices H : ∀ n s, μ s < n → I s → ∃ s', SM.forLoop [] μ (SM.lift c) u b s = .ok () s' ∧ Q s' from
    fun s => H _ s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro s hn hI
    rw [SM.forLoop_eq]
    rcases hstep s hI with ⟨hc, hQ⟩ | ⟨hc, s', s'', hb, hu, hI', hlt⟩
    · exact ⟨s, by simp only [SM.lift, hc], hQ⟩
    · obtain ⟨s''', h1, h2⟩ := ih s'' (by omega) hI'
      exact ⟨s''', by simp only [SM.lift, hc, hb, hu, SM.afterBody, hlt, ite_true, h1], h2⟩

theorem idx_of {a : Array Number} {k : Int} (hk : 0 ≤ k) : idx a k = a.toList[k.toNat]? := by
  unfold idx
  split
  · rename_i h; simp [h.2]
  · rename_i h
    have : a.size ≤ k.toNat := by omega
    simp [this]

theorem read_of {a : Array Number} {k : Nat} (h : k < 2^32 - 1) : Shallow.read a k = some a.toList[k]? := by
  unfold Shallow.read
  rw [ite_eq_left (by omega), idx_of (by omega)]
  simp

theorem iadd_of {a b : Int} (h : (a + b).natAbs ≤ 2^53) : iadd a b = some (a + b) := by
  unfold iadd safe; simp [h]

theorem isub_of {a b : Int} (h : (a - b).natAbs ≤ 2^53) : isub a b = some (a - b) := by
  unfold isub safe; simp [h]

theorem upd_of {a : Array Number} {k : Nat} (v : Number) (h : k < a.size) :
    upd a k v = some (a.set! k v) := by
  unfold upd; simp [h]

theorem toNum_number (x : Number) : Numeric.toNum x = x := rfl

theorem toNum_option (o : Option Number) : Numeric.toNum o = num o := rfl

theorem toList_set! (a : Array Number) (k : Nat) (v : Number) : (a.set! k v).toList = a.toList.set k v := by
  simp

/-- A `for` loop that keeps `I` until its test is false, where it establishes `Q`, and whose
iterations decrease the measure, completes normally in a state satisfying `Q`. -/
theorem forLoop_rule {σ ρ : Type} (μ : σ → Nat) (c : SM σ ρ Bool) (u b : SM σ ρ Unit) (I Q : σ → Prop)
    (h : ∀ s, I s → (c s = .ok false s ∧ Q s) ∨
      (c s = .ok true s ∧ ∃ s₂ s₃, b s = .ok () s₂ ∧ u s₂ = .ok () s₃ ∧ μ s₃ < μ s ∧ I s₃))
    (s : σ) (hs : I s) : ∃ s', SM.forLoop [] μ c u b s = .ok () s' ∧ Q s' := by
  rcases h s hs with ⟨hc, hq⟩ | ⟨hc, s₂, s₃, hb, hu, hlt, hi⟩
  · rw [SM.forLoop_eq, hc]
    exact ⟨s, rfl, hq⟩
  · obtain ⟨s', hl, hq⟩ := forLoop_rule μ c u b I Q h s₃ hi
    rw [SM.forLoop_eq, hc]
    refine ⟨s', ?_, hq⟩
    simp only [SM.afterBody, hb, hu, hlt, ↓reduceIte, hl]
termination_by μ s

/-- `Option.bind_some` as a rewrite that is not definitional for `simp`: used definitionally, the
kernel checks `(some k).bind fun x => read a x` against `read a k` by unfolding `read`, which
recurses too deeply. -/
theorem bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a := by
  rw [Option.bind_some]

/-- `Option.map_some` as a rewrite that is not definitional for `simp`, like `bind_some'`. -/
theorem map_some' {α β : Type} (a : α) (f : α → β) : (some a).map f = some (f a) := by
  rw [Option.map_some]

theorem lift_ok {σ ρ α : Type} {f : σ → Option α} {s : σ} {a : α} (h : f s = some a) :
    (SM.lift f : SM σ ρ α) s = .ok a s := by
  simp only [SM.lift, h]

theorem ite_ok {σ ρ : Type} {c : SM σ ρ Bool} {t e : SM σ ρ Unit} {s : σ} {b : Bool} (h : c s = .ok b s) :
    SM.ite c t e s = (if b then t else e) s := by
  simp only [SM.ite, SM.bind, h]

theorem read_nat {a : Array JS.Number} {k : Nat} (hk : k < a.size) (hs : a.size < 2^32) :
    read a (k : Int) = some (some a[k]) := by
  simp [JS.Shallow.read, idx, hk]; omega

theorem upd_nat {a : Array JS.Number} {k : Nat} (hk : k < a.size) (v : JS.Number) :
    upd a (k : Int) v = some (a.setIfInBounds k v) := by
  simp [upd, hk]

theorem iadd_nat {k : Nat} (hk : k < 2^53) : iadd (k : Int) 1 = some ((k + 1 : Nat) : Int) := by
  simp [iadd, safe]; omega

theorem read_int {a : Array JS.Number} {k : Int} (h0 : 0 ≤ k) (hk : k < a.size)
    (hs : a.size < 2^32) : read a k = some (some a[k.toNat]!) := by
  have : k.toNat < a.size := by omega
  simp [JS.Shallow.read, idx, this]; omega

theorem iadd_int {k : Int} (h0 : 0 ≤ k) (hk : k < 2^53) : iadd k 1 = some (k + 1) := by
  simp [iadd, safe]; omega

theorem upd_int {a : Array JS.Number} {k : Int} (h0 : 0 ≤ k) (hk : k < a.size) (v : JS.Number) :
    upd a k v = some (a.set! k.toNat v) := by
  have : k.toNat < a.size := by omega
  simp [upd, h0, this]

theorem seq_ret {σ ρ : Type} {m k : SM σ ρ Unit} {s s' : σ} {r : ρ} (h : m s = .ret r s') :
    SM.seq m k s = .ret r s' := by
  simp [SM.seq, SM.bind, h]

theorem idx_of_lt {a : Array Number} {k : Int} (h0 : 0 ≤ k) (h : k < a.size) :
    idx a k = some a[k.toNat] := by
  unfold idx; rw [dite_eq_left_of_eq_true (eq_true ⟨h0, by omega⟩)]

theorem idx_of_ge {a : Array Number} {k : Int} (h : a.size ≤ k) : idx a k = none := by
  unfold idx; rw [dite_eq_right_of_eq_false (eq_false (by omega))]

theorem read_of_bound {a : Array Number} {k : Int} (h0 : 0 ≤ k) (h : k < 2^32 - 1) :
    Shallow.read a k = some (idx a k) := by
  unfold Shallow.read; simp [h0, show k < 4294967295 by omega]

theorem num_some (x : Number) : num (some x) = x := rfl

@[simp, ts_simp] theorem lt_nan (x : Number) : lt x Number.nan = false := by
  simp [lt]


@[ts_simp] theorem read_getElem {a : Array Number} {k : Int} (h0 : 0 ≤ k) (hk : k < a.size)
    (hs : a.size < 2^32) : read a k = some (some a[k.toNat]) := by
  simp [Shallow.read, idx, h0, show k.toNat < a.size by omega]
  omega

@[ts_simp] theorem ihalf_of {a : Int} (h : a.natAbs ≤ 2^53) : ihalf a = some (a / 2) := by
  simp [ihalf, h]

@[ts_simp] theorem iushr1_of {a : Int} (hlo : 0 ≤ a) (hhi : a < 2^32) : iushr1 a = some (a / 2) := by
  exact ite_eq_left ⟨hlo, hhi⟩

@[ts_simp] theorem isar1_of {a : Int} (hlo : -2^31 ≤ a) (hhi : a < 2^31) : isar1 a = some (a / 2) := by
  unfold isar1
  rw [ite_eq_left (by omega)]

@[ts_simp] theorem signedRightShift_one {a : Int} (hlo : -2^31 ≤ a) (hhi : a < 2^31) :
    Number.signedRightShift (Number.ofInt a) (Number.ofInt 1) = Number.ofInt (a / 2) := by
  simp only [Number.signedRightShift, Shallow.toInt32Int_ofInt hlo hhi]
  rfl

/-- `a.pop()` of a nonempty array: its last element and the array without it. -/
@[ts_simp] theorem popA_of_pos {a : Array Number} (h : 0 < a.size) :
    popA a = some (some a[a.size - 1], a.pop) := by
  simp [popA, Array.back?_eq_getElem?]

/-- `a.shift()` of a nonempty array: its first element and the array without it. -/
@[ts_simp] theorem shiftA_of_pos {a : Array Number} (h : 0 < a.size) :
    shiftA a = some (some a[0], a.extract 1 a.size) := by
  simp [shiftA, h]

@[ts_simp] theorem pop_append_last {a : Array Number} (h : 0 < a.size) : a.pop ++ #[a[a.size - 1]] = a := by
  rcases a with ⟨l⟩
  simp only [List.size_toArray] at h
  apply Array.toList_inj.1
  simp only [Array.toList_append, Array.toList_pop, List.getElem_toArray, List.size_toArray]
  have hne : l ≠ [] := by intro e; subst e; simp at h
  rw [show l[l.length - 1] = l.getLast hne by simp [List.getLast_eq_getElem]]
  exact List.dropLast_concat_getLast hne

@[ts_simp] theorem first_append_shift {a : Array Number} (h : 0 < a.size) : #[a[0]] ++ a.extract 1 a.size = a :=
  head_append_tail (by omega)

attribute [ts_simp] seq_ok step_ok lift_ok ite_ok seq_ret iadd_of isub_of upd_of
attribute [ts_simp] toNum_number toNum_option num_some read_nat upd_nat read_int upd_int

theorem seq_seq_ok {σ ρ : Type} {m k j : SM σ ρ Unit} {s s' : σ} (h : m s = .ok () s') :
    SM.seq (SM.seq m k) j s = SM.seq k j s' := by
  simp only [SM.seq, SM.bind, h]

end JS.Verify.Lib
