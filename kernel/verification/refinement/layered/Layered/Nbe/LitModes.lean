import Layered.Nbe.Judgments

/-!
# Literal-free modes of `Derives`

A gate selects the literal kinds (`Nat`, `String`) a derivation must not reach. `LitTerm`, `LitVal` and
`LitEnv` say a term DAG, a value or an environment holds no literal of a gated kind; `LitInputs` and
`LitOutputs` lift them to the inputs and outputs of each judgment form, with the same modes as the
strengthening (`Layered.Check.CleanInputs`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-- The literal kinds a derivation must not reach. -/
structure LitGate where
  nat : Bool
  str : Bool

/-- Term DAG `e` reaches a literal of a gated kind. -/
inductive TermHasLit (node : Std.U32 → Option expr_ast.Node) (g : LitGate) : Std.U32 → Prop where
  | nat {e k} : g.nat = true → node e = some (.Nat k) → TermHasLit node g e
  | str {e s} : g.str = true → node e = some (.Str s) → TermHasLit node g e
  | projRecv {e owner idx recv} : node e = some (.Proj owner idx recv) →
      TermHasLit node g recv → TermHasLit node g e
  | appL {e f a} : node e = some (.App f a) → TermHasLit node g f → TermHasLit node g e
  | appR {e f a} : node e = some (.App f a) → TermHasLit node g a → TermHasLit node g e
  | lamDom {e d b} : node e = some (.Lam d b) → TermHasLit node g d → TermHasLit node g e
  | lamBody {e d b} : node e = some (.Lam d b) → TermHasLit node g b → TermHasLit node g e
  | piDom {e d b} : node e = some (.Pi d b) → TermHasLit node g d → TermHasLit node g e
  | piBody {e d b} : node e = some (.Pi d b) → TermHasLit node g b → TermHasLit node g e
  | letTy {e t v b} : node e = some (.Let t v b) → TermHasLit node g t → TermHasLit node g e
  | letVal {e t v b} : node e = some (.Let t v b) → TermHasLit node g v → TermHasLit node g e
  | letBody {e t v b} : node e = some (.Let t v b) → TermHasLit node g b → TermHasLit node g e

/-- Term DAG `e` holds no literal of a gated kind. -/
def LitTerm (W : World) (g : LitGate) (e : Std.U32) : Prop := ¬ TermHasLit W.node g e

mutual
def LitHead (W : World) (g : LitGate) : CHead → Prop
  | .rigid _ ty => LitVal W g ty
  | .loc _ _ ty val => LitVal W g ty ∧ ∀ e, val = some e → LitTerm W g e
  | .const .. => True
  | .proj _ _ recv => LitVal W g recv

def LitVal (W : World) (g : LitGate) : CVal → Prop
  | .neutral h args => LitHead W g h ∧ LitSpine W g args
  | .lam d σ b => LitTerm W g d ∧ LitTerm W g b ∧ LitEnv W g σ
  | .pi d σ b => LitTerm W g d ∧ LitTerm W g b ∧ LitEnv W g σ
  | .lamType d σ b => LitVal W g d ∧ LitTerm W g b ∧ LitEnv W g σ
  | .sort _ => True
  | .nat _ => g.nat = false
  | .str _ => g.str = false
  | .unused => True

def LitSpine (W : World) (g : LitGate) : List CVal → Prop
  | [] => True
  | a :: rest => LitVal W g a ∧ LitSpine W g rest

def LitCells (W : World) (g : LitGate) : List (Option CVal) → Prop
  | [] => True
  | none :: cs => LitCells W g cs
  | some a :: cs => LitVal W g a ∧ LitCells W g cs

/-- Every cell of `σ` holds no literal of a gated kind. -/
def LitEnv (W : World) (g : LitGate) : CEnv → Prop
  | .mk _ cs => LitCells W g cs
end

/-- Every row's type, definition value and recursor rule right-hand sides hold no literal of a gated kind. -/
def LitWorld (W : World) (g : LitGate) : Prop :=
  ∀ n d, W.decl n = some d → LitTerm W g d.ty ∧ (∀ v hints, d.kind = .Definition v hints → LitTerm W g v) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, LitTerm W g r.rhs

/-- The locals of a frame hold no literal of a gated kind. -/
def LitCtx (W : World) (g : LitGate) (Δ : Ctx) : Prop :=
  ∀ lid l, Δ.locals lid = some l → LitVal W g l.ty ∧ ∀ e, l.value = some e → LitTerm W g e

/-- The literal-free precondition on the inputs of a `Derives` judgment form. -/
def LitInputs (W : World) (g : LitGate) : Form → Prop
  | .eval σ e _ => LitEnv W g σ ∧ LitTerm W g e
  | .apply fn a _ => LitVal W g fn ∧ LitVal W g a
  | .applySpine fn args _ => LitVal W g fn ∧ LitSpine W g args
  | .project s _ _ _ => LitVal W g s
  | .strList _ _ _ => g.str = false
  | .strCtor s _ => LitVal W g s
  | .stringType _ s _ => LitVal W g s
  | .asNat v _ => LitVal W g v
  | .whnf v _ => LitVal W g v
  | .step v _ => LitVal W g v
  | .iotaK _ _ _ m _ => LitVal W g m
  | .iotaEta _ m _ => LitVal W g m
  | .iotaLit m _ => LitVal W g m
  | .iotaCheck _ _ _ _ pre m => LitSpine W g pre ∧ LitVal W g m
  | .quotCheck _ _ pre m => LitSpine W g pre ∧ LitVal W g m
  | .kCtor _ _ m _ => LitVal W g m
  | .structEta _ m _ => LitVal W g m
  | .etaProp ty _ _ targs _ => LitVal W g ty ∧ LitSpine W g targs
  | .etaFields m _ _ _ acc _ => LitVal W g m ∧ LitVal W g acc
  | .proofOnly _ _ targs => LitSpine W g targs
  | .fieldsProofs T => LitVal W g T
  | .instMany T args _ => LitVal W g T ∧ LitSpine W g args
  | .majorPremise _ _ pre _ => LitSpine W g pre
  | .sameFamily a e => LitVal W g a ∧ LitVal W g e
  | .convArgs xs ys => LitSpine W g xs ∧ LitSpine W g ys
  | .conv x y => LitVal W g x ∧ LitVal W g y
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
      LitTerm W g d₁ ∧ LitTerm W g b₁ ∧ LitEnv W g σ₁ ∧
      LitTerm W g d₂ ∧ LitTerm W g b₂ ∧ LitEnv W g σ₂ ∧
      LitVal W g dx
  | .cong x y => LitVal W g x ∧ LitVal W g y
  | .congBody x y => LitVal W g x ∧ LitVal W g y
  | .congArgs xs ys => LitSpine W g xs ∧ LitSpine W g ys
  | .spines h xs ys => LitHead W g h ∧ LitSpine W g xs ∧ LitSpine W g ys
  | .sigArg _ _ => True
  | .teleArg T _ _ => LitVal W g T
  | .etaConv x y => LitVal W g x ∧ LitVal W g y
  | .etaConvFields x _ _ args => LitVal W g x ∧ LitSpine W g args
  | .dom v _ => LitVal W g v
  | .constType _ _ _ => True
  | .headTy _ h _ => LitHead W g h
  | .infer _ σ e _ => LitEnv W g σ ∧ LitTerm W g e
  | .vtype _ v _ => LitVal W g v
  | .inst p a _ => LitVal W g p ∧ LitVal W g a
  | .spine _ c T args _ => LitVal W g c ∧ LitVal W g T ∧ LitSpine W g args
  | .level T _ => LitVal W g T
  | .isProp T _ => LitVal W g T
  | .propGuard _ D => LitVal W g D
  | .projProp _ st _ => LitVal W g st
  | .projType _ s st _ _ _ => LitVal W g s ∧ LitVal W g st
  | .projFields s _ _ _ _ T _ => LitVal W g s ∧ LitVal W g T
  | .checkValue _ σ v t =>
      LitEnv W g σ ∧ LitEnv W g σ ∧
      LitTerm W g v ∧ LitTerm W g t

/-- The literal-free postcondition on the outputs of a `Derives` judgment form. -/
def LitOutputs (W : World) (g : LitGate) : Form → Prop
  | .eval _ _ v => LitVal W g v
  | .apply _ _ r => LitVal W g r
  | .applySpine _ _ r => LitVal W g r
  | .project _ _ _ r => LitVal W g r
  | .strList _ _ r => LitVal W g r
  | .strCtor _ r => LitVal W g r
  | .stringType _ _ τ => LitVal W g τ
  | .asNat _ _ => g.nat = false
  | .whnf _ r => LitVal W g r
  | .step _ r => LitVal W g r
  | .iotaK _ _ _ _ m' => LitVal W g m'
  | .iotaEta _ _ m' => LitVal W g m'
  | .iotaLit _ m' => LitVal W g m'
  | .iotaCheck .. => True
  | .quotCheck .. => True
  | .kCtor _ _ _ c => LitVal W g c
  | .structEta _ _ r => LitVal W g r
  | .etaProp .. => True
  | .etaFields _ _ _ _ _ r => LitVal W g r
  | .proofOnly .. => True
  | .fieldsProofs .. => True
  | .instMany _ _ R => LitVal W g R
  | .majorPremise _ _ _ D => LitVal W g D
  | .sameFamily .. => True
  | .convArgs .. => True
  | .conv .. => True
  | .bodiesTyped .. => True
  | .cong .. => True
  | .congBody .. => True
  | .congArgs .. => True
  | .spines .. => True
  | .sigArg .. => True
  | .teleArg .. => True
  | .etaConv .. => True
  | .etaConvFields .. => True
  | .dom _ D => LitVal W g D
  | .constType _ _ T => LitVal W g T
  | .headTy _ _ τ => LitVal W g τ
  | .infer _ _ _ τ => LitVal W g τ
  | .vtype _ _ τ => LitVal W g τ
  | .inst _ _ τ => LitVal W g τ
  | .spine _ _ _ _ τ => LitVal W g τ
  | .level .. => True
  | .isProp .. => True
  | .propGuard .. => True
  | .projProp .. => True
  | .projType _ _ _ _ _ τ => LitVal W g τ
  | .projFields _ _ _ _ _ _ R => LitVal W g R
  | .checkValue .. => True

section Lemmas
variable {W : World} {g : LitGate}

theorem litCells_iff : ∀ {cs : List (Option CVal)}, LitCells W g cs ↔ ∀ (i : Nat) (a : CVal), (cs[i]?).join = some a → LitVal W g a
  | [] => by simp [LitCells]
  | none :: cs => by
    rw [LitCells, litCells_iff]
    constructor
    · intro h i a hi
      cases i with
      | zero => simp at hi
      | succ i => exact h i a (by simpa using hi)
    · intro h i a hi
      exact h (i + 1) a (by simpa using hi)
  | some x :: cs => by
    rw [LitCells, litCells_iff]
    constructor
    · rintro ⟨hx, h⟩ i a hi
      cases i with
      | zero => simp at hi; exact hi ▸ hx
      | succ i => exact h i a (by simpa using hi)
    · intro h
      exact ⟨h 0 x (by simp), fun i a hi => h (i + 1) a (by simpa using hi)⟩

theorem litEnv_iff {σ : CEnv} : LitEnv W g σ ↔ ∀ i a, σ.cell i = some a → LitVal W g a := by
  cases σ with
  | mk s cs => rw [LitEnv, litCells_iff]; rfl

theorem LitEnv.cell {σ : CEnv} {i : Nat} {a : CVal} (h : LitEnv W g σ) (hc : σ.cell i = some a) : LitVal W g a :=
  litEnv_iff.mp h i a hc

theorem LitEnv.push {σ : CEnv} {a : CVal} (h : LitEnv W g σ) (ha : LitVal W g a) : LitEnv W g (σ.push a) := by
  rw [litEnv_iff] at h ⊢
  intro i x hx
  cases i with
  | zero => simp at hx; exact hx ▸ ha
  | succ i => exact h i x (by simpa using hx)

theorem LitEnv.restricts {σ σ' : CEnv} (h : LitEnv W g σ) (hr : σ'.Restricts σ) : LitEnv W g σ' := by
  rw [litEnv_iff] at h ⊢
  exact fun i x hx => h i x (hr.2 i x hx)

theorem litEnv_empty : LitEnv W g CEnv.empty := by simp [CEnv.empty, LitEnv, LitCells]

theorem litSpine_iff : ∀ {xs : List CVal}, LitSpine W g xs ↔ ∀ x ∈ xs, LitVal W g x
  | [] => by simp [LitSpine]
  | x :: xs => by rw [LitSpine, litSpine_iff]; simp

theorem LitTerm.app {e f a : Std.U32} (h : W.node e = some (.App f a)) (hl : LitTerm W g e) :
    LitTerm W g f ∧ LitTerm W g a :=
  ⟨fun h' => hl (.appL h h'), fun h' => hl (.appR h h')⟩

theorem LitTerm.lam {e d b : Std.U32} (h : W.node e = some (.Lam d b)) (hl : LitTerm W g e) :
    LitTerm W g d ∧ LitTerm W g b :=
  ⟨fun h' => hl (.lamDom h h'), fun h' => hl (.lamBody h h')⟩

theorem LitTerm.pi {e d b : Std.U32} (h : W.node e = some (.Pi d b)) (hl : LitTerm W g e) :
    LitTerm W g d ∧ LitTerm W g b :=
  ⟨fun h' => hl (.piDom h h'), fun h' => hl (.piBody h h')⟩

theorem LitTerm.letE {e t v b : Std.U32} (h : W.node e = some (.Let t v b)) (hl : LitTerm W g e) :
    LitTerm W g t ∧ LitTerm W g v ∧ LitTerm W g b :=
  ⟨fun h' => hl (.letTy h h'), fun h' => hl (.letVal h h'), fun h' => hl (.letBody h h')⟩

theorem LitTerm.proj {e s : Std.U32} {n i : Std.U32} (h : W.node e = some (.Proj n i s)) (hl : LitTerm W g e) :
    LitTerm W g s :=
  fun h' => hl (.projRecv h h')

theorem LitTerm.nat {e : Std.U32} {k : alloc.sync.Arc num_bigint.biguint.BigUint} (h : W.node e = some (.Nat k)) (hl : LitTerm W g e) : g.nat = false := by
  cases hg : g.nat
  · rfl
  · exact absurd (.nat hg h) hl

theorem LitTerm.str {e : Std.U32} {s : alloc.sync.Arc String} (h : W.node e = some (.Str s)) (hl : LitTerm W g e) : g.str = false := by
  cases hg : g.str
  · rfl
  · exact absurd (.str hg h) hl

end Lemmas

end Layered.Nbe
