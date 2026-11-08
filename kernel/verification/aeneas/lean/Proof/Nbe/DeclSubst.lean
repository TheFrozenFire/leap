import Proof.Nbe.DeclRules

namespace Kernel.Proof.Nbe

/-! # The substitution theorem of the declarative layer

Renaming, then substitution, then functionality of substitution, context
conversion and validity (the typing of both sides of an equality), and the
typed substitution theorem: equal expressions under equal substitutions are
equal. Substitution builds expressions and never evaluates. -/

open SExpr

/-! ## Renaming -/

theorem RenOK.up {Δ Γ ρ A u} (h : RenOK Δ Γ ρ) (hA : Formed Δ (A.rename ρ) u) :
    RenOK (A.rename ρ :: Δ) (A :: Γ) (upRen ρ) := by
  refine ⟨.cons hA, fun i B hB => ?_⟩
  cases i with
  | zero =>
    simp only [Tele.lookup, Option.some.injEq] at hB
    subst hB
    simp only [upRen, Tele.lookup, Option.some.injEq]
    exact (rename_succ_upRen ρ A).symm
  | succ i =>
    simp only [Tele.lookup, Option.map_eq_some_iff] at hB
    obtain ⟨B', hB', rfl⟩ := hB
    simp only [upRen, Tele.lookup, h.2 i B' hB', Option.map_some, Option.some.injEq]
    exact (rename_succ_upRen ρ B').symm

theorem RenOK.weaken {Γ A} (h : DJ (.ctx (A :: Γ))) : RenOK (A :: Γ) Γ Nat.succ :=
  ⟨h, fun i B hB => by simp only [Tele.lookup, hB, Option.map_some]⟩

/-- What renaming preserves. -/
def DForm.RenMotive : DForm → Prop
  | .ctx _ => True
  | .typed Γ a A => ∀ Δ ρ, RenOK Δ Γ ρ → Typed Δ (a.rename ρ) (A.rename ρ)
  | .eq Γ a b A => ∀ Δ ρ, RenOK Δ Γ ρ → TmEq Δ (a.rename ρ) (b.rename ρ) (A.rename ρ)

theorem DJ.renMotive {f} (h : DJ f) : f.RenMotive := by
  induction h with
  | nil => trivial
  | cons => trivial
  | var _ hl => exact fun Δ ρ hR => .var hR.1 (hR.2 _ _ hl)
  | sort => exact fun Δ ρ hR => .sort hR.1
  | pi _ _ ihA ihB =>
    intro Δ ρ hR; have hA := ihA Δ ρ hR
    exact .pi hA (ihB _ _ (hR.up hA))
  | lam _ _ _ ihA ihB ihb =>
    intro Δ ρ hR; have hA := ihA Δ ρ hR
    exact .lam hA (ihB _ _ (hR.up hA)) (ihb _ _ (hR.up hA))
  | app _ _ _ _ ihA ihB ihf iha =>
    intro Δ ρ hR; have hA := ihA Δ ρ hR
    rw [inst1_rename]
    exact .app hA (ihB _ _ (hR.up hA)) (ihf Δ ρ hR) (iha Δ ρ hR)
  | conv _ _ iha ihAB => exact fun Δ ρ hR => .conv (iha Δ ρ hR) (ihAB Δ ρ hR)
  | refl _ ih => exact fun Δ ρ hR => .refl (ih Δ ρ hR)
  | symm _ ih => exact fun Δ ρ hR => .symm (ih Δ ρ hR)
  | trans _ _ ih ih' => exact fun Δ ρ hR => .trans (ih Δ ρ hR) (ih' Δ ρ hR)
  | eqConv _ _ ih ih' => exact fun Δ ρ hR => .eqConv (ih Δ ρ hR) (ih' Δ ρ hR)
  | piCong _ _ _ ihA ihAA ihBB =>
    intro Δ ρ hR; have hA := ihA Δ ρ hR
    exact .piCong hA (ihAA Δ ρ hR) (ihBB _ _ (hR.up hA))
  | lamCong _ _ _ _ ihA ihAA ihB ihbb =>
    intro Δ ρ hR; have hA := ihA Δ ρ hR
    exact .lamCong hA (ihAA Δ ρ hR) (ihB _ _ (hR.up hA)) (ihbb _ _ (hR.up hA))
  | appCong _ _ _ _ ihA ihB ihff ihaa =>
    intro Δ ρ hR; have hA := ihA Δ ρ hR
    rw [inst1_rename]
    exact .appCong hA (ihB _ _ (hR.up hA)) (ihff Δ ρ hR) (ihaa Δ ρ hR)
  | beta _ _ _ _ ihA ihB ihb iha =>
    intro Δ ρ hR; have hA := ihA Δ ρ hR
    rw [inst1_rename, inst1_rename]
    exact .beta hA (ihB _ _ (hR.up hA)) (ihb _ _ (hR.up hA)) (iha Δ ρ hR)

theorem Typed.rename {Γ a A Δ ρ} (h : Typed Γ a A) (hR : RenOK Δ Γ ρ) :
    Typed Δ (a.rename ρ) (A.rename ρ) := h.renMotive Δ ρ hR

theorem TmEq.rename {Γ a b A Δ ρ} (h : TmEq Γ a b A) (hR : RenOK Δ Γ ρ) :
    TmEq Δ (a.rename ρ) (b.rename ρ) (A.rename ρ) := h.renMotive Δ ρ hR

/-- Weakening by one binder. -/
theorem Typed.weaken {Γ a A B} (h : Typed Γ a A) (hc : DJ (.ctx (B :: Γ))) :
    Typed (B :: Γ) (a.rename Nat.succ) (A.rename Nat.succ) := h.rename (RenOK.weaken hc)

theorem TmEq.weaken {Γ a b A B} (h : TmEq Γ a b A) (hc : DJ (.ctx (B :: Γ))) :
    TmEq (B :: Γ) (a.rename Nat.succ) (b.rename Nat.succ) (A.rename Nat.succ) :=
  h.rename (RenOK.weaken hc)

/-! ## Substitution -/

theorem SubOK.up {Δ Γ σ A u} (h : SubOK Δ Γ σ) (hA : Formed Δ (A.subst σ) u) :
    SubOK (A.subst σ :: Δ) (A :: Γ) (upSub σ) := by
  have hc : DJ (.ctx (A.subst σ :: Δ)) := .cons hA
  refine ⟨hc, fun i B hB => ?_⟩
  cases i with
  | zero =>
    simp only [Tele.lookup, Option.some.injEq] at hB
    subst hB
    rw [rename_succ_upSub]
    exact .var hc rfl
  | succ i =>
    simp only [Tele.lookup, Option.map_eq_some_iff] at hB
    obtain ⟨B', hB', rfl⟩ := hB
    rw [rename_succ_upSub]
    exact Typed.weaken (h.2 i B' hB') hc

/-- What substitution preserves. -/
def DForm.SubMotive : DForm → Prop
  | .ctx _ => True
  | .typed Γ a A => ∀ Δ σ, SubOK Δ Γ σ → Typed Δ (a.subst σ) (A.subst σ)
  | .eq Γ a b A => ∀ Δ σ, SubOK Δ Γ σ → TmEq Δ (a.subst σ) (b.subst σ) (A.subst σ)

theorem DJ.subMotive {f} (h : DJ f) : f.SubMotive := by
  induction h with
  | nil => trivial
  | cons => trivial
  | var _ hl => exact fun Δ σ hS => hS.2 _ _ hl
  | sort => exact fun Δ σ hS => .sort hS.1
  | pi _ _ ihA ihB =>
    intro Δ σ hS; have hA := ihA Δ σ hS
    exact .pi hA (ihB _ _ (hS.up hA))
  | lam _ _ _ ihA ihB ihb =>
    intro Δ σ hS; have hA := ihA Δ σ hS
    exact .lam hA (ihB _ _ (hS.up hA)) (ihb _ _ (hS.up hA))
  | app _ _ _ _ ihA ihB ihf iha =>
    intro Δ σ hS; have hA := ihA Δ σ hS
    rw [inst1_subst]
    exact .app hA (ihB _ _ (hS.up hA)) (ihf Δ σ hS) (iha Δ σ hS)
  | conv _ _ iha ihAB => exact fun Δ σ hS => .conv (iha Δ σ hS) (ihAB Δ σ hS)
  | refl _ ih => exact fun Δ σ hS => .refl (ih Δ σ hS)
  | symm _ ih => exact fun Δ σ hS => .symm (ih Δ σ hS)
  | trans _ _ ih ih' => exact fun Δ σ hS => .trans (ih Δ σ hS) (ih' Δ σ hS)
  | eqConv _ _ ih ih' => exact fun Δ σ hS => .eqConv (ih Δ σ hS) (ih' Δ σ hS)
  | piCong _ _ _ ihA ihAA ihBB =>
    intro Δ σ hS; have hA := ihA Δ σ hS
    exact .piCong hA (ihAA Δ σ hS) (ihBB _ _ (hS.up hA))
  | lamCong _ _ _ _ ihA ihAA ihB ihbb =>
    intro Δ σ hS; have hA := ihA Δ σ hS
    exact .lamCong hA (ihAA Δ σ hS) (ihB _ _ (hS.up hA)) (ihbb _ _ (hS.up hA))
  | appCong _ _ _ _ ihA ihB ihff ihaa =>
    intro Δ σ hS; have hA := ihA Δ σ hS
    rw [inst1_subst]
    exact .appCong hA (ihB _ _ (hS.up hA)) (ihff Δ σ hS) (ihaa Δ σ hS)
  | beta _ _ _ _ ihA ihB ihb iha =>
    intro Δ σ hS; have hA := ihA Δ σ hS
    rw [inst1_subst, inst1_subst]
    exact .beta hA (ihB _ _ (hS.up hA)) (ihb _ _ (hS.up hA)) (iha Δ σ hS)

theorem Typed.subst {Γ a A Δ σ} (h : Typed Γ a A) (hS : SubOK Δ Γ σ) :
    Typed Δ (a.subst σ) (A.subst σ) := h.subMotive Δ σ hS

theorem TmEq.subst {Γ a b A Δ σ} (h : TmEq Γ a b A) (hS : SubOK Δ Γ σ) :
    TmEq Δ (a.subst σ) (b.subst σ) (A.subst σ) := h.subMotive Δ σ hS

/-- The substitution instantiating the outermost variable by a term of its type. -/
theorem SubOK.scons {Γ A a} (hc : DJ (.ctx Γ)) (ha : Typed Γ a A) :
    SubOK Γ (A :: Γ) (scons a var) := by
  refine ⟨hc, fun i B hB => ?_⟩
  cases i with
  | zero =>
    simp only [Tele.lookup, Option.some.injEq] at hB
    subst hB
    rw [← SExpr.inst1, inst1_rename_succ]; exact ha
  | succ i =>
    simp only [Tele.lookup, Option.map_eq_some_iff] at hB
    obtain ⟨B', hB', rfl⟩ := hB
    rw [← SExpr.inst1, inst1_rename_succ]; exact .var hc hB'

/-! ## Functionality of substitution -/

theorem SubEq.up {Δ Γ σ τ A u} (h : SubEq Δ Γ σ τ) (hA : Formed Δ (A.subst σ) u) :
    SubEq (A.subst σ :: Δ) (A :: Γ) (upSub σ) (upSub τ) := by
  have hc : DJ (.ctx (A.subst σ :: Δ)) := .cons hA
  refine ⟨h.1.up hA, fun i B hB => ?_⟩
  cases i with
  | zero =>
    simp only [Tele.lookup, Option.some.injEq] at hB
    subst hB
    rw [rename_succ_upSub]
    exact .refl (.var hc rfl)
  | succ i =>
    simp only [Tele.lookup, Option.map_eq_some_iff] at hB
    obtain ⟨B', hB', rfl⟩ := hB
    rw [rename_succ_upSub]
    exact TmEq.weaken (h.2 i B' hB') hc

/-- What equal substitutions preserve: a typed expression under them gives
equal expressions. -/
def DForm.FunMotive : DForm → Prop
  | .typed Γ a A => ∀ Δ σ τ, SubEq Δ Γ σ τ → TmEq Δ (a.subst σ) (a.subst τ) (A.subst σ)
  | _ => True

theorem DJ.funMotive {f} (h : DJ f) : f.FunMotive := by
  induction h with
  | var _ hl => exact fun Δ σ τ hS => hS.2 _ _ hl
  | sort => exact fun Δ σ τ hS => .refl (.sort hS.1.1)
  | pi hA hB ihA ihB =>
    intro Δ σ τ hS
    have hA' := Typed.subst hA hS.1
    exact .piCong hA' (ihA Δ σ τ hS) (ihB _ _ _ (hS.up hA'))
  | lam hA hB _ ihA _ ihb =>
    intro Δ σ τ hS
    have hA' := Typed.subst hA hS.1
    exact .lamCong hA' (ihA Δ σ τ hS) (Typed.subst hB (hS.1.up hA')) (ihb _ _ _ (hS.up hA'))
  | app hA hB _ _ _ _ ihf iha =>
    intro Δ σ τ hS
    have hA' := Typed.subst hA hS.1
    rw [inst1_subst]
    exact .appCong hA' (Typed.subst hB (hS.1.up hA')) (ihf Δ σ τ hS) (iha Δ σ τ hS)
  | conv _ hAB iha _ => exact fun Δ σ τ hS => .eqConv (iha Δ σ τ hS) (TmEq.subst hAB hS.1)
  | _ => trivial

/-- **Functionality**: a typed expression under equal substitutions. -/
theorem Typed.subst_eq {Γ a A Δ σ τ} (h : Typed Γ a A) (hS : SubEq Δ Γ σ τ) :
    TmEq Δ (a.subst σ) (a.subst τ) (A.subst σ) := h.funMotive Δ σ τ hS

/-! ## Context conversion and validity -/

/-- The identity substitution from a telescope into the same telescope with
its outermost binder's type converted. -/
theorem SubOK.ctxConv {Γ A A' u} (hA' : Formed Γ A' u) (hAA : TyEq Γ A A' u) :
    SubOK (A' :: Γ) (A :: Γ) var := by
  have hc : DJ (.ctx (A' :: Γ)) := .cons hA'
  refine ⟨hc, fun i B hB => ?_⟩
  rw [subst_var]
  cases i with
  | zero =>
    simp only [Tele.lookup, Option.some.injEq] at hB
    subst hB
    exact .conv (.var hc rfl) (TmEq.weaken (DJ.symm hAA) hc)
  | succ i =>
    simp only [Tele.lookup, Option.map_eq_some_iff] at hB
    obtain ⟨B', hB', rfl⟩ := hB
    exact .var hc (by simp only [Tele.lookup, hB', Option.map_some])

/-- **Context conversion** of a typing. -/
theorem Typed.ctxConv {Γ A A' b B u} (h : Typed (A :: Γ) b B) (hA' : Formed Γ A' u)
    (hAA : TyEq Γ A A' u) : Typed (A' :: Γ) b B := by
  simpa only [subst_var] using h.subst (SubOK.ctxConv hA' hAA)

/-- **Context conversion** of an equality. -/
theorem TmEq.ctxConv {Γ A A' b b' B u} (h : TmEq (A :: Γ) b b' B) (hA' : Formed Γ A' u)
    (hAA : TyEq Γ A A' u) : TmEq (A' :: Γ) b b' B := by
  simpa only [subst_var] using h.subst (SubOK.ctxConv hA' hAA)

/-- The judgments' presuppositions: contexts are well formed, and both sides
of an equality are typed. -/
def DForm.Valid : DForm → Prop
  | .ctx _ => True
  | .typed Γ _ _ => DJ (.ctx Γ)
  | .eq Γ a b A => DJ (.ctx Γ) ∧ Typed Γ a A ∧ Typed Γ b A

theorem DJ.valid {f} (h : DJ f) : f.Valid := by
  induction h with
  | nil => trivial
  | cons => trivial
  | var hc => exact hc
  | sort hc => exact hc
  | pi _ _ ihA => exact ihA
  | lam _ _ _ ihA => exact ihA
  | app _ _ _ _ ihA => exact ihA
  | conv _ _ iha => exact iha
  | refl ha iha => exact ⟨iha, ha, ha⟩
  | symm _ ih => exact ⟨ih.1, ih.2.2, ih.2.1⟩
  | trans _ _ ih ih' => exact ⟨ih.1, ih.2.1, ih'.2.2⟩
  | eqConv _ hAB ih => exact ⟨ih.1, .conv ih.2.1 hAB, .conv ih.2.2 hAB⟩
  | piCong hA hAA _ ihA ihAA ihBB =>
    refine ⟨ihA, .pi hA ihBB.2.1, .pi ihAA.2.2 (Typed.ctxConv ihBB.2.2 ihAA.2.2 hAA)⟩
  | lamCong hA hAA hB _ ihA ihAA _ ihbb =>
    have hA' := ihAA.2.2
    have hB' := Typed.ctxConv hB hA' hAA
    have hPi : TyEq _ (.pi _ _) (.pi _ _) _ :=
      .piCong hA' (.symm hAA) (.refl hB')
    exact ⟨ihA, .lam hA hB ihbb.2.1, .conv (.lam hA' hB' (Typed.ctxConv ihbb.2.2 hA' hAA)) hPi⟩
  | appCong hA hB _ haa ihA _ ihff ihaa =>
    have hc := ihA
    have hS : SubEq _ (_ :: _) (scons _ SExpr.var) (scons _ SExpr.var) :=
      ⟨SubOK.scons hc ihaa.2.2, fun i B' hB' => by
        cases i with
        | zero =>
          simp only [Tele.lookup, Option.some.injEq] at hB'
          subst hB'
          rw [← SExpr.inst1, inst1_rename_succ]; exact .symm haa
        | succ i =>
          simp only [Tele.lookup, Option.map_eq_some_iff] at hB'
          obtain ⟨B'', hB'', rfl⟩ := hB'
          rw [← SExpr.inst1, inst1_rename_succ]; exact .refl (.var hc hB'')⟩
    exact ⟨hc, .app hA hB ihff.2.1 ihaa.2.1, .conv (.app hA hB ihff.2.2 ihaa.2.2) (Typed.subst_eq hB hS)⟩
  | beta hA hB hb ha ihA =>
    exact ⟨ihA, .app hA hB (.lam hA hB hb) ha, Typed.subst hb (SubOK.scons ihA ha)⟩

theorem TmEq.left {Γ a b A} (h : TmEq Γ a b A) : Typed Γ a A := h.valid.2.1
theorem TmEq.right {Γ a b A} (h : TmEq Γ a b A) : Typed Γ b A := h.valid.2.2

/-! ## The typed substitution theorem -/

/-- **Typed substitution**: equal expressions under equal substitutions are equal. -/
theorem TmEq.subst_eq {Γ a b A Δ σ τ} (h : TmEq Γ a b A) (hS : SubEq Δ Γ σ τ) :
    TmEq Δ (a.subst σ) (b.subst τ) (A.subst σ) :=
  .trans (h.subst hS.1) (h.right.subst_eq hS)

/-- **Typed substitution for types**: equal types under equal substitutions are equal. -/
theorem TyEq.subst_eq {Γ A B u Δ σ τ} (h : TyEq Γ A B u) (hS : SubEq Δ Γ σ τ) :
    TyEq Δ (A.subst σ) (B.subst τ) u :=
  TmEq.subst_eq h hS

end Kernel.Proof.Nbe
