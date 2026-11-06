import JS.Logic.Frame

namespace JS.Logic

/-- A dense array whose elements are represented by a fixed embedding into JavaScript values. -/
def DenseValues {α : Type} (encode : α → Value) (s : State) (l : Loc) (xs : Array α) : Prop :=
  DenseArray s l (xs.toList.map encode)

theorem DenseValues.dense {α : Type} {encode : α → Value} {s : State} {l : Loc} {xs : Array α}
    (h : DenseValues encode s l xs) : DenseArray s l (xs.toList.map encode) := h

theorem DenseValues.of_dense {α : Type} {encode : α → Value} {s : State} {l : Loc}
    {xs : Array α} {vals : List Value} (h : DenseArray s l vals)
    (hv : vals = xs.toList.map encode) : DenseValues encode s l xs := by subst hv; exact h

theorem DenseValues.size_le {α : Type} {encode : α → Value} {s : State} {l : Loc} {xs : Array α}
    (h : DenseValues encode s l xs) (hw : World s) : xs.size ≤ 2^32 - 1 := by
  simpa using h.dense.length_le hw

theorem DenseValues.kept {α : Type} {encode : α → Value} {s s' : State} {l : Loc} {xs : Array α}
    (h : DenseValues encode s l xs) (hk : Kept s s') : DenseValues encode s' l xs := h.dense.kept hk

theorem DenseValues.of_obj_eq {α : Type} {encode : α → Value} {s s' : State} {l : Loc} {xs : Array α}
    (ho : s'.obj? l = s.obj? l) (hi : s'.intrinsics = s.intrinsics)
    (h : DenseValues encode s l xs) : DenseValues encode s' l xs := by
  simp only [DenseValues, DenseArray, hi, ho] at *
  exact h

theorem DenseValues.getMemberP_length {α : Type} {encode : α → Value} {s : State} {l : Loc}
    {xs : Array α} (h : DenseValues encode s l xs) :
    getMemberP s (.object l) (.string (JSString.ofString "length")) = some (.number (.ofNat xs.size)) := by
  simpa using h.dense.getMemberP_length

theorem DenseValues.getMemberP_index {α : Type} {encode : α → Value} {s : State} {l : Loc}
    {xs : Array α} (h : DenseValues encode s l xs) (hs : xs.size ≤ 2^32 - 1) {i : Nat}
    (hi : i < xs.size) : getMemberP s (.object l) (.number (.ofNat i)) = some (encode xs[i]) := by
  have hget := h.dense.getMemberP_index (by simpa using hs) (i := i) (by simpa using hi)
  simpa using hget

/-- Slicing commutes with any element representation. -/
theorem values_slice {α : Type} (encode : α → Value) (xs : Array α) (a stop : Nat) :
    ((xs.toList.map encode).drop (min a xs.size)).take (stop - min a xs.size) =
      (xs.extract a stop).toList.map encode := by
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]
  by_cases ha : a ≤ xs.size
  · rw [Nat.min_eq_left ha]
  · rw [Nat.min_eq_right (by omega)]
    simp [List.drop_eq_nil_of_le (show (xs.toList.map encode).length ≤ xs.size by simp),
      List.drop_eq_nil_of_le (show (xs.toList.map encode).length ≤ a by simp; omega)]


/-- A call returns a represented array with an explicit identity or freshness contract. -/
def ReturnsValues {α : Type} (encode : α → Value) (s : State) (ys : Array α)
    (fresh : Loc → Prop) : Post Value :=
  ⟨fun v s' => ∃ out, v = .object out ∧ DenseValues encode s' out ys ∧ fresh out ∧ World s' ∧
    Extends s s', fun _ _ => False⟩

theorem Frame.returnsValues {α : Type} {encode : α → Value} {c : Ctx}
    {Γ : List (String × Binding)} {env : EnvLoc} {σ : State} {ys : Array α}
    {fresh : Loc → Prop} {out : Loc} (hF : Frame c Γ env σ)
    (hd : DenseValues encode σ out ys) (hf : fresh out) :
    (StmtPost.ofCall (ReturnsValues encode c.s₀ ys fresh)).ret (.object out) σ :=
  ⟨out, rfl, hd, hf, hF.world, hF.ext⟩

theorem Total.returnsValues {α : Type} {encode : α → Value} {call : Nat → M Value} {s : State}
    {ys : Array α} {fresh : Loc → Prop} (h : Total call (ReturnsValues encode s ys fresh) s) :
    ∃ k₀ out s', (∀ k, k₀ ≤ k → run (call k) s = (.ok (.object out), s')) ∧
      DenseValues encode s' out ys ∧ fresh out ∧ World s' ∧ Extends s s' := by
  obtain ⟨k₀, ⟨r, s'⟩, hk, hq⟩ := h.converges
  rcases r with e | v
  · cases e <;> cases hq
  · obtain ⟨out, rfl, hd, hf, hw, hx⟩ := hq
    exact ⟨k₀, out, s', hk, hd, hf, hw, hx⟩

theorem Total.returnsValues_frame {α : Type} {encode : α → Value} {c : Ctx}
    {Γ : List (String × Binding)} {env : EnvLoc} {σ : State} {call : Nat → M Value}
    {ys : Array α} {fresh : Loc → Prop} {Q : Post Value}
    (hF : Frame c Γ env σ) (h : Total call (ReturnsValues encode σ ys fresh) σ)
    (hk : ∀ out σ', Frame c Γ env σ' → Kept σ σ' → DenseValues encode σ' out ys → fresh out →
      Q.ok (.object out) σ') : Total call Q σ :=
  Total.mono h (fun _ σ' ⟨out, hv, hd, hf, hw, hx⟩ => hv ▸ hk out σ' (hF.extend hw hx) hx.kept hd hf)
    (fun _ _ h => h.elim)

end JS.Logic
