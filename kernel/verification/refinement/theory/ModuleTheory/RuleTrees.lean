module

public import SessionTheory.Block
public import SessionTheory.Tables

/-! # Exact structural readings of induction-hypothesis witnesses -/

@[expose] public section

namespace Leap.SessionTheory

open Leap.EndStatement

variable {H : Type} {index : H → Nat}

private theorem forall₂_transport {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (trans : ∀ a b c, R a b → S b c → T a c)
    {xs : List α} {ys : List β} {zs : List γ}
    (hxy : List.Forall₂ R xs ys) (hyz : List.Forall₂ S ys zs) : List.Forall₂ T xs zs := by
  induction hxy generalizing zs with
  | nil => cases hyz; exact .nil
  | cons hxy _ ih =>
    cases hyz with
    | cons hyz tail => exact .cons (trans _ _ _ hxy hyz) (ih tail)

theorem UnivTreeEq.read_left {a b : Cells H} {x y : H} {raw : RawUniv}
    (eq : UnivTreeEq index a b x y) (read : RawUnivTreeDenotes index b y raw) :
    RawUnivTreeDenotes index a x raw := by
  induction eq generalizing raw with
  | zero hx hy =>
    cases read <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact .zero hx
  | param hx hy names =>
    cases read with
    | param hy' name =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      obtain ⟨nm, left, right⟩ := names
      exact .param hx ((nameDenotes_det index right name) ▸ left)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | succ hx hy _ ih =>
    cases read with
    | succ hy' read =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .succ hx (ih read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | max hx hy _ _ ih₁ ih₂ =>
    cases read with
    | max hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := LevelView.max.inj (Option.some.inj hy')
      exact .max hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | imax hx hy _ _ ih₁ ih₂ =>
    cases read with
    | imax hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := LevelView.imax.inj (Option.some.inj hy')
      exact .imax hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

theorem ExprTreeEq.read_left {a b : Cells H} {x y : H} {raw : RawExpr}
    (eq : ExprTreeEq index a b x y) (read : RawExprTreeDenotes index b y raw) :
    RawExprTreeDenotes index a x raw := by
  induction eq generalizing raw with
  | free hx hy => cases read <;> simp_all only [Option.some.injEq, reduceCtorEq]
  | bound hx hy =>
    cases read with
    | bound hy' =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .bound hx
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | sort hx hy eq =>
    cases read with
    | sort hy' read =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .sort hx (eq.read_left read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | const hx hy names levels =>
    cases read with
    | const hy' name read =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.const.inj (Option.some.inj hy')
      obtain ⟨nm, left, right⟩ := names
      exact .const hx ((nameDenotes_det index right name) ▸ left)
        (forall₂_transport (fun _ _ _ => UnivTreeEq.read_left) levels read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | app hx hy _ _ ih₁ ih₂ =>
    cases read with
    | app hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.app.inj (Option.some.inj hy')
      exact .app hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | lam hx hy _ _ ih₁ ih₂ =>
    cases read with
    | lam hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.lam.inj (Option.some.inj hy')
      exact .lam hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | pi hx hy _ _ ih₁ ih₂ =>
    cases read with
    | pi hy' read₁ read₂ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl⟩ := NodeView.pi.inj (Option.some.inj hy')
      exact .pi hx (ih₁ read₁) (ih₂ read₂)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | letE hx hy _ _ _ ih₁ ih₂ ih₃ =>
    cases read with
    | letE hy' read₁ read₂ read₃ =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl, rfl⟩ := NodeView.letE.inj (Option.some.inj hy')
      exact .letE hx (ih₁ read₁) (ih₂ read₂) (ih₃ read₃)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | proj hx hy names _ ih =>
    cases read with
    | proj hy' name read =>
      rw [hy] at hy'
      obtain ⟨rfl, rfl, rfl⟩ := NodeView.proj.inj (Option.some.inj hy')
      obtain ⟨nm, left, right⟩ := names
      exact .proj hx ((nameDenotes_det index right name) ▸ left) (ih read)
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | natLit hx hy =>
    cases read with
    | natLit hy' =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .natLit hx
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | strLit hx hy =>
    cases read with
    | strLit hy' =>
      rw [hy] at hy'
      cases Option.some.inj hy'
      exact .strLit hx
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

theorem exprTrees_read_left {a b : Cells H} {xs ys : List H} {raw : List RawExpr}
    (eq : List.Forall₂ (ExprTreeEq index a b) xs ys)
    (read : List.Forall₂ (RawExprTreeDenotes index b) ys raw) :
    List.Forall₂ (RawExprTreeDenotes index a) xs raw :=
  forall₂_transport (fun _ _ _ => ExprTreeEq.read_left) eq read

end Leap.SessionTheory
