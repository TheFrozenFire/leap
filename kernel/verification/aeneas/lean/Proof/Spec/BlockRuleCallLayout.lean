import Proof.Spec.BlockRuleTower

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local Checking mentionsLocal renameLocals)

universe v

/-- **An opening's locals are fresh and supported**: each opened local's type mentions only the context and the earlier opened locals, and the residual mentions only the context and the opened locals. -/
theorem Opening.support {environment : env.Environment} {parameters : List Name} :
    ∀ {Γ : List Local} {e : ConLeche.Expr} {xs : List Local} {rest : ConLeche.Expr},
      Opening (Checking.interpretation environment parameters) Γ e xs rest → (Γ.map Local.id).Nodup →
      ((Γ ++ xs).map Local.id).Nodup ∧
        (∀ (i : Nat) (x : Local), xs[i]? = some x → ∀ y, mentionsLocal y x.type = true →
          y ∈ (Γ ++ xs.take i).map Local.id) ∧
        ∀ y, mentionsLocal y rest = true → y ∈ (Γ ++ xs).map Local.id
  | _, _, _, _, .done hw, hnd =>
    ⟨by simpa using hnd, fun _ _ h => by simp at h,
      fun y hy => by simpa using (interpretation_whnf_support hw).mentions y hy⟩
  | Γ, _, x :: xs, _, .bind hw hty hfresh rest, hnd => by
    have hnd' : ((Γ ++ [x]).map Local.id).Nodup := by
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, by simpa using hfresh⟩
    obtain ⟨hnd'', htypes, hrest⟩ := Opening.support rest hnd'
    have hx : ∀ y, mentionsLocal y x.type = true → y ∈ Γ.map Local.id := by
      rcases hty with h | h
      · intro y hy
        rw [h] at hy
        exact (interpretation_whnf_support hw).mentions y (by simp [mentionsLocal, hy])
      · exact fun y hy => (interpretation_defeq_support h).2.mentions y hy
    refine ⟨by simpa using hnd'', fun i z hz y hy => ?_, fun y hy => by simpa using hrest y hy⟩
    cases i with
    | zero => cases hz; simpa using hx y hy
    | succ i => simpa using htypes i z hz y hy

theorem lookup_pushLocals_not {y : Nat} : ∀ (xs : List Local) (d : Nat) (pairs : List (Nat × Nat)),
    y ∉ xs.map Local.id → (pushLocals xs d pairs).lookup y = pairs.lookup y
  | [], _, _, _ => rfl
  | x :: xs, d, pairs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [pushLocals, lookup_pushLocals_not xs (d + 1) _ h.2]
    have hb : (y == x.id) = false := by simpa using h.1
    simp [List.lookup, hb]

theorem lookup_pushLocals_mem : ∀ (xs : List Local) (d : Nat) (pairs : List (Nat × Nat)),
    (xs.map Local.id).Nodup → ∀ (a : Nat) (x : Local), xs[a]? = some x →
      (pushLocals xs d pairs).lookup x.id = some (d + a)
  | [], _, _, _, _, _, h => nomatch h
  | z :: xs, d, pairs, hnd, 0, x, h => by
    cases h
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [pushLocals, lookup_pushLocals_not xs (d + 1) _ hnd.1]
    simp [List.lookup]
  | z :: xs, d, pairs, hnd, a + 1, x, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [pushLocals, lookup_pushLocals_mem xs (d + 1) _ hnd.2 a x h]
    congr 1; omega

theorem take_getElem?_of_mem {L : List Local} {n : Nat} {z : Local} (hz : z ∈ L.take n) :
    ∃ a, a < n ∧ L[a]? = some z := by
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hz
  have hlt := (List.getElem?_eq_some_iff.mp ha).1
  simp only [List.length_take] at hlt
  exact ⟨a, by omega, by rwa [List.getElem?_take_of_lt (by omega)] at ha⟩

theorem levelOf_place_lt {L : List Local} (hnd : (L.map Local.id).Nodup) {n : Nat} {y : Nat}
    (hy : y ∈ (L.take n).map Local.id) : levelOf (place L 0) y < n := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  obtain ⟨a, ha, hza⟩ := take_getElem?_of_mem hz
  rw [levelOf_place hnd hza]; exact ha

variable {acval : Name → (Name → Nat) → Term} {E : Env}

theorem denote_good_place {L : List Local} {n : Nat} {e : ConLeche.Expr} (hnd : (L.map Local.id).Nodup)
    (hgood : Good E ((L.take n).map Local.id) e) (ψ : Name → Nat) :
    ∃ T, denote acval E ψ n (renameLocals (levelOf (place L 0)) e) = some T := by
  refine denote_good (fun y hy => ?_) hgood ψ
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  obtain ⟨a, ha, hza⟩ := take_getElem?_of_mem hz
  exact ⟨a, by simpa using lookup_place (base := 0) hnd hza, ha⟩

theorem shiftUp_iterate_le (p K i : Nat) : (shiftUp p)^[K] i ≤ i + K := by
  rw [shiftUp_iterate]; split <;> omega

/-- **From the rule layout to a field's context**: an expression over the parameters, the fields before position `|Fa|` and the first `a` call arguments reads in the rule layout — parameters, motives and minors, all fields, call arguments — as in the context layout — parameters, earlier fields, call arguments — at the frame without the motive, minor and later field values. -/
theorem interp_readAt_rule_bridge (hacl : ∀ n ψ k, (acval n ψ).liftN 1 k = acval n ψ) {V : Type v} [SetTheory V]
    {P MN Fa Fb As : List Local} (hnd : ((P ++ MN ++ (Fa ++ Fb) ++ As).map Local.id).Nodup) {a : Nat}
    {e : ConLeche.Expr} (hgood : Good E (((P ++ Fa ++ As).take (P.length + Fa.length + a)).map Local.id) e)
    {xsP xsMN fsA fsB zs : List V} (hzs : zs.length = a) (hMN : xsMN.length = MN.length)
    (hFa : fsA.length = Fa.length) (hFb : fsB.length = Fb.length) (ρ : Nat → V) (ψ : Name → Nat) :
    interp V (consList zs (consList (xsP ++ xsMN ++ (fsA ++ fsB)) ρ))
        (readAt acval E (place (P ++ MN ++ (Fa ++ Fb) ++ As) 0)
          (P.length + MN.length + (Fa.length + Fb.length) + a) e ψ) =
      interp V (consList zs (consList (xsP ++ fsA) ρ))
        (readAt acval E (place (P ++ Fa ++ As) 0) (P.length + Fa.length + a) e ψ) := by
  set n := P.length + Fa.length + a
  have nd₁ : ((P ++ Fa ++ Fb ++ As).map Local.id).Nodup := hnd.sublist (by
    simp only [List.map_append, List.append_assoc]
    exact (List.Sublist.refl _).append ((List.sublist_append_right _ _)))
  have nd₀ : ((P ++ Fa ++ As).map Local.id).Nodup := nd₁.sublist (by
    simp only [List.map_append, List.append_assoc]
    exact (List.Sublist.refl _).append ((List.Sublist.refl _).append (List.sublist_append_right _ _)))
  have hmen : ∀ y, mentionsLocal y e = true → y ∈ ((P ++ Fa ++ As).take n).map Local.id := hgood.2.2
  have hmem₀ : ∀ y, mentionsLocal y e = true → y ∈ (P ++ Fa ++ As).map Local.id := fun y hy => by
    have := hmen y hy; rw [List.map_take] at this; exact List.mem_of_mem_take this
  have hins₁ : ∀ y, mentionsLocal y e = true →
      levelOf (place (P ++ Fa ++ Fb ++ As) 0) y =
        (shiftUp (P ++ Fa).length)^[Fb.length] (levelOf (place (P ++ Fa ++ As) 0) y) := fun y hy =>
    (levelOf_insert (L₁ := P ++ Fa) (L₂ := Fb) (L₃ := As) nd₁ (hmem₀ y hy)).1
  have hlt₀ : ∀ y, mentionsLocal y e = true → levelOf (place (P ++ Fa ++ As) 0) y < n := fun y hy =>
    levelOf_place_lt nd₀ (hmen y hy)
  have hlt₁ : ∀ y, mentionsLocal y e = true → levelOf (place (P ++ Fa ++ Fb ++ As) 0) y < n + Fb.length := by
    intro y hy
    rw [hins₁ y hy]
    have := shiftUp_iterate_le (P ++ Fa).length Fb.length (levelOf (place (P ++ Fa ++ As) 0) y)
    have := hlt₀ y hy
    omega
  have hins₂ : ∀ y, mentionsLocal y e = true →
      levelOf (place (P ++ MN ++ (Fa ++ Fb) ++ As) 0) y =
        (shiftUp P.length)^[MN.length] (levelOf (place (P ++ Fa ++ Fb ++ As) 0) y) := fun y hy => by
    have h := levelOf_insert (L₁ := P) (L₂ := MN) (L₃ := Fa ++ Fb ++ As) (by simpa [List.append_assoc] using hnd)
      (y := y) (by have := hmem₀ y hy; simp only [List.map_append, List.mem_append] at this ⊢; tauto)
    simpa [List.append_assoc] using h.1
  have hA : ∀ y ∈ ((P ++ Fa ++ As).take n).map Local.id, ∃ lv,
      (place (P ++ Fa ++ Fb ++ As) 0).lookup y = some lv ∧ lv < n + Fb.length := by
    intro y hy
    have hy₀ : y ∈ (P ++ Fa ++ As).map Local.id := by
      rw [List.map_take] at hy; exact List.mem_of_mem_take hy
    have hy₁ : y ∈ (P ++ Fa ++ Fb ++ As).map Local.id := by
      simp only [List.map_append, List.mem_append] at hy₀ ⊢; tauto
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy₁
    obtain ⟨b, hb⟩ := List.getElem?_of_mem hz
    refine ⟨b, by simpa using lookup_place (base := 0) nd₁ hb, ?_⟩
    have h1 := (levelOf_insert (L₁ := P ++ Fa) (L₂ := Fb) (L₃ := As) nd₁ hy₀).1
    rw [levelOf_place nd₁ hb] at h1
    have := shiftUp_iterate_le (P ++ Fa).length Fb.length (levelOf (place (P ++ Fa ++ As) 0) z.id)
    have := levelOf_place_lt nd₀ hy
    omega
  have hT₁ := denote_good (acval := acval) hA hgood ψ
  have step1 := interp_readAt_shift (V := V) (E := E) (ψ := ψ) hacl (pairs₁ := place (P ++ Fa ++ As) 0)
    (pairs₂ := place (P ++ Fa ++ Fb ++ As) 0) (p := (P ++ Fa).length) (d := n) (K := Fb.length)
    (by simp [n]) (e := e) (fun y hy => ⟨hlt₀ y hy, hins₁ y hy⟩) (denote_good_place nd₀ hgood ψ)
  have step2 := interp_readAt_shift (V := V) (E := E) (ψ := ψ) hacl (pairs₁ := place (P ++ Fa ++ Fb ++ As) 0)
    (pairs₂ := place (P ++ MN ++ (Fa ++ Fb) ++ As) 0) (p := P.length) (d := n + Fb.length) (K := MN.length)
    (by omega) (e := e) (fun y hy => ⟨hlt₁ y hy, hins₂ y hy⟩) hT₁
  have frame₁ : shiftE MN.length (n + Fb.length - P.length) (consList zs (consList (xsP ++ xsMN ++ (fsA ++ fsB)) ρ))
      = consList zs (consList (xsP ++ fsA ++ fsB) ρ) := by
    rw [show consList zs (consList (xsP ++ xsMN ++ (fsA ++ fsB)) ρ) =
        consList (fsA ++ fsB ++ zs) (consList (xsP ++ xsMN) ρ) by simp only [consList_append, List.append_assoc],
      show n + Fb.length - P.length = (fsA ++ fsB ++ zs).length by simp [n, hFa, hFb, hzs]; omega,
      shiftE_consList_drop rfl hMN]
    simp only [consList_append, List.append_assoc]
  have frame₂ : shiftE Fb.length (n - (P ++ Fa).length) (consList zs (consList (xsP ++ fsA ++ fsB) ρ))
      = consList zs (consList (xsP ++ fsA) ρ) := by
    rw [show n - (P ++ Fa).length = a by simp [n]]
    exact shiftE_consList_drop hzs hFb ρ
  rw [show P.length + MN.length + (Fa.length + Fb.length) + a = n + Fb.length + MN.length by omega,
    step2, frame₁, step1, frame₂]

theorem lookup_append_of_none {xs ys : List (Nat × Nat)} {y : Nat} (h : xs.lookup y = none) :
    (xs ++ ys).lookup y = ys.lookup y := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hb : (y == p.1) = false ∨ (y == p.1) = true := by cases (y == p.1) <;> simp
    rcases hb with hb | hb
    · simp only [List.lookup, List.cons_append, hb] at h ⊢; exact ih h
    · simp only [List.lookup, hb] at h; exact nomatch h

/-- **From the hole layout to a field's context**: an expression over the parameters, the first `i` fields and the first `a` of the locals `ys` pushed after them reads in the hole layout — parameters, `K` holes, fields, pushed locals — as in the context layout at the frame without the hole values. -/
theorem interp_readAt_hole_bridge (hacl : ∀ n ψ k, (acval n ψ).liftN 1 k = acval n ψ) {V : Type v} [SetTheory V]
    {P F ys : List Local} {i K a : Nat} (hi : i ≤ F.length) (hndPF : ((P ++ F).map Local.id).Nodup)
    (hnd : ((P ++ F.take i ++ ys).map Local.id).Nodup) {e : ConLeche.Expr}
    (hgood : Good E (((P ++ F.take i ++ ys).take (P.length + i + a)).map Local.id) e)
    {xsP fsA hs zs : List V} (hzs : zs.length = a) (hfs : fsA.length = i) (hhs : hs.length = K)
    (ρ : Nat → V) (ψ : Name → Nat) :
    interp V (consList zs (consList fsA (consList hs (consList xsP ρ))))
        (readAt acval E (pushLocals ys (P.length + K + i) (place P 0 ++ place F (P.length + K)))
          (P.length + K + i + a) e ψ) =
      interp V (consList zs (consList (xsP ++ fsA) ρ))
        (readAt acval E (place (P ++ F.take i ++ ys) 0) (P.length + i + a) e ψ) := by
  set L := P ++ F.take i ++ ys
  have hFi : (F.take i).length = i := by simp; omega
  have hlev : ∀ y ∈ L.map Local.id,
      levelOf (pushLocals ys (P.length + K + i) (place P 0 ++ place F (P.length + K))) y =
        (shiftUp P.length)^[K] (levelOf (place L 0) y) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨b, hb⟩ := List.getElem?_of_mem hz
    have hblt := (List.getElem?_eq_some_iff.mp hb).1
    rw [levelOf_place hnd hb, shiftUp_iterate]
    have hndL := hnd
    simp only [L, List.map_append, List.nodup_append] at hndL
    by_cases hbP : b < P.length + i
    · -- a parameter or an earlier field: not pushed
      have hzys : z.id ∉ ys.map Local.id := by
        intro hmem
        have hzPF : z.id ∈ (P ++ F.take i).map Local.id := by
          have : (P ++ F.take i)[b]? = some z := by
            rw [show L = (P ++ F.take i) ++ ys by simp [L]] at hb
            rwa [List.getElem?_append_left (by simp; omega)] at hb
          exact List.mem_map_of_mem (List.mem_of_getElem? this)
        simp only [List.map_append] at hzPF
        exact hndL.2.2 _ hzPF _ hmem rfl
      simp only [levelOf, lookup_pushLocals_not ys _ _ hzys]
      by_cases hbP' : b < P.length
      · have hzP : P[b]? = some z := by
          rw [show L = P ++ (F.take i ++ ys) by simp [L]] at hb
          rwa [List.getElem?_append_left hbP'] at hb
        have hndP : (P.map Local.id).Nodup := (List.nodup_append.mp (by simpa using hndPF)).1
        rw [lookup_append_left (by simpa using lookup_place (base := 0) hndP hzP)]
        simp [if_neg (by omega : ¬ P.length ≤ b)]
      · have hzF : F[b - P.length]? = some z := by
          rw [show L = P ++ (F.take i ++ ys) by simp [L], List.getElem?_append_right (by omega),
            List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)] at hb
          exact hb
        have hPF := List.nodup_append.mp (by simpa using hndPF : (P.map Local.id ++ F.map Local.id).Nodup)
        have hzP : z.id ∉ P.map Local.id := fun hm =>
          hPF.2.2 _ hm _ (List.mem_map_of_mem (List.mem_of_getElem? hzF)) rfl
        rw [lookup_append_of_none (lookup_place_none hzP), lookup_place (base := P.length + K) hPF.2.1 hzF]
        simp only [Option.getD_some, if_pos (by omega : P.length ≤ b)]
        omega
    · -- a pushed local
      have hzys : ys[b - (P.length + i)]? = some z := by
        rw [show L = (P ++ F.take i) ++ ys by simp [L], List.getElem?_append_right (by simp; omega)] at hb
        simpa [hFi] using hb
      have hndys : (ys.map Local.id).Nodup := hndL.2.1
      simp only [levelOf, lookup_pushLocals_mem ys _ _ hndys _ z hzys, Option.getD_some,
        if_pos (by omega : P.length ≤ b)]
      omega
  have hmem : ∀ y, mentionsLocal y e = true → y ∈ L.map Local.id := fun y hy => by
    have := hgood.2.2 y hy; rw [List.map_take] at this; exact List.mem_of_mem_take this
  have step := interp_readAt_shift (V := V) (E := E) (ψ := ψ) hacl (pairs₁ := place L 0)
    (pairs₂ := pushLocals ys (P.length + K + i) (place P 0 ++ place F (P.length + K))) (p := P.length)
    (d := P.length + i + a) (K := K) (by omega) (e := e)
    (fun y hy => ⟨levelOf_place_lt hnd (hgood.2.2 y hy), hlev y (hmem y hy)⟩) (denote_good_place hnd hgood ψ)
  rw [show P.length + K + i + a = P.length + i + a + K by omega, step,
    show P.length + i + a - P.length = (fsA ++ zs).length by simp [hfs, hzs]; omega,
    show consList zs (consList fsA (consList hs (consList xsP ρ))) =
      consList (fsA ++ zs) (consList ([] ++ hs) (consList xsP ρ)) by simp [consList_append],
    shiftE_consList_drop rfl hhs]
  simp [consList_append]

end Kernel.Proof.ModelConstruction
