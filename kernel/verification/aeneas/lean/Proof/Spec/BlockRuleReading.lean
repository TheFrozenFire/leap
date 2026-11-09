import Proof.Spec.BlockPackageReading
import ConLeche.Verify.Denote.ErasedEq
import ConLeche.Model.Inductives.NestPosOut

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (renameLocals Local bindPi bindLambda mentionsLocal)

/-! ## Reading closed telescopes -/

theorem mentionsLocal_abstract1 {y x : Nat} :
    ∀ (e : ConLeche.Expr) (k : Nat), mentionsLocal y (e.abstract1 x k) = true → mentionsLocal y e = true := by
  intro e
  induction e with
  | fvar i t _ =>
    intro k h
    simp only [ConLeche.Expr.abstract1] at h
    split at h
    · simp [mentionsLocal] at h
    · exact h
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro k h
    simp only [ConLeche.Expr.abstract1, mentionsLocal, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [mentionsLocal, iha _ h]
    · simp [mentionsLocal, ihb _ h]
  | letE a v b iha ihv ihb =>
    intro k h
    simp only [ConLeche.Expr.abstract1, mentionsLocal, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp [mentionsLocal, iha _ h]
    · simp [mentionsLocal, ihv _ h]
    · simp [mentionsLocal, ihb _ h]
  | proj n j a ih => intro k h; exact ih k h
  | bvar | sort | const | lit => intro k h; simp [ConLeche.Expr.abstract1, mentionsLocal] at h

/-- Renaming commutes with abstracting a local when no other mentioned local takes its new name. -/
theorem renameLocals_abstract1 {f : Nat → Nat} {x : Nat} :
    ∀ (e : ConLeche.Expr) (k : Nat), (∀ y, mentionsLocal y e = true → f y = f x → y = x) →
      renameLocals f (e.abstract1 x k) = (renameLocals f e).abstract1 (f x) k := by
  intro e
  induction e with
  | fvar i t _ =>
    intro k h
    by_cases hix : i = x
    · subst hix; simp [ConLeche.Expr.abstract1, renameLocals]
    · have hne : f i ≠ f x := fun heq => hix (h i (by simp [mentionsLocal]) heq)
      simp [ConLeche.Expr.abstract1, renameLocals, hix, hne]
  | app a b iha ihb =>
    intro k h
    simp only [ConLeche.Expr.abstract1, renameLocals]
    rw [iha k fun y hy => h y (by simp [mentionsLocal, hy]), ihb k fun y hy => h y (by simp [mentionsLocal, hy])]
  | lam a b iha ihb =>
    intro k h
    simp only [ConLeche.Expr.abstract1, renameLocals]
    rw [iha k fun y hy => h y (by simp [mentionsLocal, hy]),
      ihb (k + 1) fun y hy => h y (by simp [mentionsLocal, hy])]
  | forallE a b iha ihb =>
    intro k h
    simp only [ConLeche.Expr.abstract1, renameLocals]
    rw [iha k fun y hy => h y (by simp [mentionsLocal, hy]),
      ihb (k + 1) fun y hy => h y (by simp [mentionsLocal, hy])]
  | letE a v b iha ihv ihb =>
    intro k h
    simp only [ConLeche.Expr.abstract1, renameLocals]
    rw [iha k fun y hy => h y (by simp [mentionsLocal, hy]), ihv k fun y hy => h y (by simp [mentionsLocal, hy]),
      ihb (k + 1) fun y hy => h y (by simp [mentionsLocal, hy])]
  | proj n j a ih =>
    intro k h
    simp only [ConLeche.Expr.abstract1, renameLocals]
    rw [ih k fun y hy => h y (by simpa [mentionsLocal] using hy)]
  | bvar | sort | const | lit => intro k _; rfl

theorem looseBVarsBounded_abstract1 {x : Nat} :
    ∀ (e : ConLeche.Expr) (k : Nat), e.looseBVarsBounded k = true →
      (e.abstract1 x k).looseBVarsBounded (k + 1) = true := by
  intro e
  induction e with
  | bvar i => intro k h; simp [ConLeche.Expr.abstract1, ConLeche.Expr.looseBVarsBounded] at h ⊢; omega
  | fvar i t _ =>
    intro k _
    simp only [ConLeche.Expr.abstract1]
    split <;> simp [ConLeche.Expr.looseBVarsBounded]
  | app a b iha ihb =>
    intro k h
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [ConLeche.Expr.abstract1, ConLeche.Expr.looseBVarsBounded, iha k h.1, ihb k h.2]
  | lam a b iha ihb =>
    intro k h
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [ConLeche.Expr.abstract1, ConLeche.Expr.looseBVarsBounded, iha k h.1, ihb (k + 1) h.2]
  | forallE a b iha ihb =>
    intro k h
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [ConLeche.Expr.abstract1, ConLeche.Expr.looseBVarsBounded, iha k h.1, ihb (k + 1) h.2]
  | letE a v b iha ihv ihb =>
    intro k h
    simp only [ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [ConLeche.Expr.abstract1, ConLeche.Expr.looseBVarsBounded, iha k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
  | proj n j a ih => intro k h; exact ih k h
  | sort | const | lit => intro k _; rfl

/-- The locals mentioned by a closed telescope: those of its body and of its binders' types. -/
def TeleMentions (xs : List Local) (body : ConLeche.Expr) (y : Nat) : Prop :=
  mentionsLocal y body = true ∨ ∃ x ∈ xs, mentionsLocal y x.type = true

theorem bindPi_mentions : ∀ (xs : List Local) (body : ConLeche.Expr) (y : Nat),
    mentionsLocal y (bindPi xs body) = true → TeleMentions xs body y
  | [], body, y, h => Or.inl h
  | x :: xs, body, y, h => by
    simp only [bindPi, List.foldr_cons, mentionsLocal, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
    · rcases bindPi_mentions xs body y (mentionsLocal_abstract1 _ 0 h) with h' | ⟨z, hz, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h'⟩

theorem bindLambda_mentions : ∀ (xs : List Local) (body : ConLeche.Expr) (y : Nat),
    mentionsLocal y (bindLambda xs body) = true → TeleMentions xs body y
  | [], body, y, h => Or.inl h
  | x :: xs, body, y, h => by
    simp only [bindLambda, List.foldr_cons, mentionsLocal, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
    · rcases bindLambda_mentions xs body y (mentionsLocal_abstract1 _ 0 h) with h' | ⟨z, hz, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h'⟩

theorem bindPi_closed : ∀ (xs : List Local) (body : ConLeche.Expr), body.looseBVarsBounded 0 = true →
    (∀ x ∈ xs, x.type.looseBVarsBounded 0 = true) → (bindPi xs body).looseBVarsBounded 0 = true
  | [], _, hb, _ => hb
  | x :: xs, body, hb, ht => by
    simp only [bindPi, List.foldr_cons, ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨ht x (List.mem_cons_self ..), looseBVarsBounded_abstract1 _ 0
      (bindPi_closed xs body hb fun y hy => ht y (List.mem_cons_of_mem _ hy))⟩

theorem bindLambda_closed : ∀ (xs : List Local) (body : ConLeche.Expr), body.looseBVarsBounded 0 = true →
    (∀ x ∈ xs, x.type.looseBVarsBounded 0 = true) → (bindLambda xs body).looseBVarsBounded 0 = true
  | [], _, hb, _ => hb
  | x :: xs, body, hb, ht => by
    simp only [bindLambda, List.foldr_cons, ConLeche.Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨ht x (List.mem_cons_self ..), looseBVarsBounded_abstract1 _ 0
      (bindLambda_closed xs body hb fun y hy => ht y (List.mem_cons_of_mem _ hy))⟩

variable {acval : Name → (Name → Nat) → Term} {env : Env}

/-- **A closed Π telescope reads as the Π-tower of its binders' readings**, at a layout placing the binders at consecutive levels from the depth and separating them from every other mentioned local. -/
theorem denote_bindPi {pairs : List (Nat × Nat)} (ψ : Name → Nat) :
    ∀ (xs : List Local) (d : Nat) (body : ConLeche.Expr) (B : Term),
      (∀ i x, xs[i]? = some x → pairs.lookup x.id = some (d + i)) →
      (∀ y, TeleMentions xs body y → ∀ x ∈ xs, levelOf pairs y = levelOf pairs x.id → y = x.id) →
      body.looseBVarsBounded 0 = true → (∀ x ∈ xs, x.type.looseBVarsBounded 0 = true) →
      (∀ i x, xs[i]? = some x → ∃ T, denote acval env ψ (d + i) (renameLocals (levelOf pairs) x.type) = some T) →
      denote acval env ψ (d + xs.length) (renameLocals (levelOf pairs) body) = some B →
      denote acval env ψ d (renameLocals (levelOf pairs) (bindPi xs body))
        = some (mkPisAV (readTele acval env pairs d xs ψ) B)
  | [], d, body, B, _, _, _, _, _, hB => by simpa [bindPi, readTele, mkPisAV] using hB
  | x :: xs, d, body, B, hlook, hinj, hb, ht, hread, hB => by
    have hx : levelOf pairs x.id = d := by
      have h0 := hlook 0 x rfl
      simp only [Nat.add_zero] at h0
      simp [levelOf, h0]
    obtain ⟨T, hT⟩ := hread 0 x rfl
    have hrest := denote_bindPi ψ xs (d + 1) body B
      (fun i y hy => by rw [show d + 1 + i = d + (i + 1) by omega]; exact hlook (i + 1) y hy)
      (fun y hy z hz => hinj y (hy.elim Or.inl fun ⟨w, hw, h⟩ => Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩) z
        (List.mem_cons_of_mem _ hz))
      hb (fun y hy => ht y (List.mem_cons_of_mem _ hy))
      (fun i y hy => by rw [show d + 1 + i = d + (i + 1) by omega]; exact hread (i + 1) y hy)
      (by rw [show d + 1 + xs.length = d + (x :: xs).length by simp; omega]; exact hB)
    have hcl : (bindPi xs body).looseBVarsBounded 0 = true :=
      bindPi_closed xs body hb fun y hy => ht y (List.mem_cons_of_mem _ hy)
    have hcomm := renameLocals_abstract1 (f := levelOf pairs) (x := x.id) (bindPi xs body) 0 fun y hy hyx =>
      hinj y (bindPi_mentions xs body y hy |>.elim Or.inl fun ⟨w, hw, h⟩ =>
        Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩) x (List.mem_cons_self ..) hyx
    simp only [Nat.add_zero] at hT
    have herase := Model.erasedEq_abstract1_instantiate1 (d := d) (ty := renameLocals (levelOf pairs) x.type)
      (renameLocals (levelOf pairs) (bindPi xs body)) 0 (by rw [looseBVarsBounded_renameLocals]; exact hcl)
    show denote acval env ψ d (.forallE (renameLocals (levelOf pairs) x.type)
      (renameLocals (levelOf pairs) ((bindPi xs body).abstract1 x.id 0))) = _
    rw [hcomm, hx, denote_forallE, hT]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [denote_erasedEq herase, hrest]
    simp [readTele, readAt, hT, mkPisAV]

/-- **A closed λ telescope reads as the λ-tower of its binders' readings**, under the same layout conditions. -/
theorem denote_bindLambda {pairs : List (Nat × Nat)} (ψ : Name → Nat) :
    ∀ (xs : List Local) (d : Nat) (body : ConLeche.Expr) (B : Term),
      (∀ i x, xs[i]? = some x → pairs.lookup x.id = some (d + i)) →
      (∀ y, TeleMentions xs body y → ∀ x ∈ xs, levelOf pairs y = levelOf pairs x.id → y = x.id) →
      body.looseBVarsBounded 0 = true → (∀ x ∈ xs, x.type.looseBVarsBounded 0 = true) →
      (∀ i x, xs[i]? = some x → ∃ T, denote acval env ψ (d + i) (renameLocals (levelOf pairs) x.type) = some T) →
      denote acval env ψ (d + xs.length) (renameLocals (levelOf pairs) body) = some B →
      denote acval env ψ d (renameLocals (levelOf pairs) (bindLambda xs body))
        = some (mkLamsAV (readTele acval env pairs d xs ψ) B)
  | [], d, body, B, _, _, _, _, _, hB => by simpa [bindLambda, readTele, mkLamsAV] using hB
  | x :: xs, d, body, B, hlook, hinj, hb, ht, hread, hB => by
    have hx : levelOf pairs x.id = d := by
      have h0 := hlook 0 x rfl
      simp only [Nat.add_zero] at h0
      simp [levelOf, h0]
    obtain ⟨T, hT⟩ := hread 0 x rfl
    have hrest := denote_bindLambda ψ xs (d + 1) body B
      (fun i y hy => by rw [show d + 1 + i = d + (i + 1) by omega]; exact hlook (i + 1) y hy)
      (fun y hy z hz => hinj y (hy.elim Or.inl fun ⟨w, hw, h⟩ => Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩) z
        (List.mem_cons_of_mem _ hz))
      hb (fun y hy => ht y (List.mem_cons_of_mem _ hy))
      (fun i y hy => by rw [show d + 1 + i = d + (i + 1) by omega]; exact hread (i + 1) y hy)
      (by rw [show d + 1 + xs.length = d + (x :: xs).length by simp; omega]; exact hB)
    have hcl : (bindLambda xs body).looseBVarsBounded 0 = true :=
      bindLambda_closed xs body hb fun y hy => ht y (List.mem_cons_of_mem _ hy)
    have hcomm := renameLocals_abstract1 (f := levelOf pairs) (x := x.id) (bindLambda xs body) 0 fun y hy hyx =>
      hinj y (bindLambda_mentions xs body y hy |>.elim Or.inl fun ⟨w, hw, h⟩ =>
        Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩) x (List.mem_cons_self ..) hyx
    simp only [Nat.add_zero] at hT
    have herase := Model.erasedEq_abstract1_instantiate1 (d := d) (ty := renameLocals (levelOf pairs) x.type)
      (renameLocals (levelOf pairs) (bindLambda xs body)) 0 (by rw [looseBVarsBounded_renameLocals]; exact hcl)
    show denote acval env ψ d (.lam (renameLocals (levelOf pairs) x.type)
      (renameLocals (levelOf pairs) ((bindLambda xs body).abstract1 x.id 0))) = _
    rw [hcomm, hx, denote_lam, hT]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [denote_erasedEq herase, hrest]
    simp [readTele, readAt, hT, mkLamsAV]

/-! ## Readings under agreeing layouts -/

/-- Renamings agreeing on the mentioned locals give erasure-equal expressions. -/
theorem renameLocals_erasedEq {f g : Nat → Nat} :
    ∀ (e : ConLeche.Expr), (∀ y, mentionsLocal y e = true → f y = g y) →
      ConLeche.Expr.ErasedEq (renameLocals f e) (renameLocals g e) := by
  intro e
  induction e with
  | fvar i t _ => intro h; exact h i (by simp [mentionsLocal])
  | bvar i => intro _; rfl
  | sort u => intro _; rfl
  | const n us => intro _; exact ⟨rfl, rfl⟩
  | lit l => intro _; rfl
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro h
    exact ⟨iha fun y hy => h y (by simp [mentionsLocal, hy]), ihb fun y hy => h y (by simp [mentionsLocal, hy])⟩
  | letE a v b iha ihv ihb =>
    intro h
    exact ⟨iha fun y hy => h y (by simp [mentionsLocal, hy]), ihv fun y hy => h y (by simp [mentionsLocal, hy]),
      ihb fun y hy => h y (by simp [mentionsLocal, hy])⟩
  | proj n j a ih => intro h; exact ⟨rfl, rfl, ih fun y hy => h y (by simpa [mentionsLocal] using hy)⟩

/-- Two layouts placing every mentioned local at the same level read alike. -/
theorem readAt_congr {acval : Name → (Name → Nat) → Term} {env : Env} {pairs₁ pairs₂ : List (Nat × Nat)}
    {e : ConLeche.Expr} (h : ∀ y, mentionsLocal y e = true → levelOf pairs₁ y = levelOf pairs₂ y) (d : Nat)
    (ψ : Name → Nat) : readAt acval env pairs₁ d e ψ = readAt acval env pairs₂ d e ψ := by
  unfold readAt
  rw [denote_erasedEq (renameLocals_erasedEq e h)]

theorem readTele_append {acval : Name → (Name → Nat) → Term} {env : Env} {pairs : List (Nat × Nat)}
    (ψ : Name → Nat) : ∀ (d : Nat) (xs ys : List Local),
      readTele acval env pairs d (xs ++ ys) ψ = readTele acval env pairs d xs ψ ++ readTele acval env pairs (d + xs.length) ys ψ
  | d, [], ys => by simp [readTele]
  | d, x :: xs, ys => by
    simp only [List.cons_append, readTele, List.length_cons]
    rw [readTele_append ψ (d + 1) xs ys, show d + 1 + xs.length = d + (xs.length + 1) by omega]

theorem place_append (xs ys : List Local) (base : Nat) :
    place (xs ++ ys) base = place xs base ++ place ys (base + xs.length) := by
  simp only [place, List.map_append, List.length_append]
  rw [← List.range'_append_1, List.zip_append (by simp)]

end Kernel.Proof.ModelConstruction
