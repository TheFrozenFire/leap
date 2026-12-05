import Layered.Nbe.KnownTransport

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
  | .lam d σ b => LitTerm W g d ∧ LitTerm W g b ∧ LitEnvFor W g d σ ∧ LitEnvForBody W g b σ
  | .pi d σ b => LitTerm W g d ∧ LitTerm W g b ∧ LitEnvFor W g d σ ∧ LitEnvForBody W g b σ
  | .lamType d σ b => LitVal W g d ∧ LitTerm W g b ∧ LitEnvForBody W g b σ
  | .sort _ => True
  | .nat _ => g.nat = false
  | .str _ => g.str = false
  | .unused => True

def LitSpine (W : World) (g : LitGate) : List CVal → Prop
  | [] => True
  | a :: rest => LitVal W g a ∧ LitSpine W g rest

def LitCellsFor (W : World) (g : LitGate) (P : Nat → Prop) : Nat → List (Option CVal) → Prop
  | _, [] => True
  | k, none :: cs => LitCellsFor W g P (k + 1) cs
  | k, some a :: cs => (P k → LitVal W g a) ∧ LitCellsFor W g P (k + 1) cs

/-- The cells of `σ` that term `e` reads hold no literal of a gated kind. -/
def LitEnvFor (W : World) (g : LitGate) (e : Std.U32) : CEnv → Prop
  | .mk _ cs => LitCellsFor W g (fun i => ¬ Avoids W e i) 0 cs

/-- The cells of `σ` that the body `b` of a binder reads hold no literal of a gated kind. -/
def LitEnvForBody (W : World) (g : LitGate) (b : Std.U32) : CEnv → Prop
  | .mk _ cs => LitCellsFor W g (fun i => ¬ Avoids W b (i + 1)) 0 cs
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
  | .eval σ e _ => LitEnvFor W g e σ ∧ LitTerm W g e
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
      LitTerm W g d₁ ∧ LitTerm W g b₁ ∧ LitEnvForBody W g b₁ σ₁ ∧
      LitTerm W g d₂ ∧ LitTerm W g b₂ ∧ LitEnvForBody W g b₂ σ₂ ∧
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
  | .infer _ σ e _ => LitEnvFor W g e σ ∧ LitTerm W g e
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
      LitEnvFor W g v σ ∧ LitEnvFor W g t σ ∧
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

/-- Every cell of `σ` holds no literal of a gated kind. -/
def LitEnv (W : World) (g : LitGate) : CEnv → Prop
  | .mk _ cs => LitCellsFor W g (fun _ => True) 0 cs

theorem avoids_world_eq_lit {W₁ W₂ : World} (hn : W₁.node = W₂.node) {e : Std.U32} {i : Nat} :
    Avoids W₁ e i ↔ Avoids W₂ e i :=
  ⟨Avoids.of_node hn.symm, Avoids.of_node hn⟩

theorem litCellsFor_iff {W : World} {g : LitGate}
    {P : Nat → Prop} : ∀ {k : Nat} {cs : List (Option CVal)},
    LitCellsFor W g P k cs ↔
      ∀ i v, cs[i]? = some (some v) → P (k + i) → LitVal W g v
  | k, [] => by simp [LitCellsFor]
  | k, none :: cs => by
    simp only [LitCellsFor, litCellsFor_iff]
    constructor
    · intro h i v hg hp
      cases i with
      | zero => simp at hg
      | succ i => exact h i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h i v hg hp
      exact h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
  | k, some a :: cs => by
    simp only [LitCellsFor, litCellsFor_iff]
    constructor
    · rintro ⟨ha, hcs⟩ i v hg hp
      cases i with
      | zero => simp at hg; subst hg; exact ha (by simpa using hp)
      | succ i => exact hcs i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h
      refine ⟨fun hp => h 0 a rfl (by simpa using hp), fun i v hg hp =>
        h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)⟩

theorem litEnvFor_iff {W : World} {g : LitGate}
    {e : Std.U32} {σ : CEnv} :
    LitEnvFor W g e σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W e i → LitVal W g v := by
  cases σ with | mk s cs =>
  simp only [LitEnvFor, litCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

theorem litEnvForBody_iff {W : World} {g : LitGate}
    {b : Std.U32} {σ : CEnv} :
    LitEnvForBody W g b σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W b (i + 1) → LitVal W g v := by
  cases σ with | mk s cs =>
  simp only [LitEnvForBody, litCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

theorem litEnv_empty (W : World) (g : LitGate) :
    LitEnv W g CEnv.empty := trivial

theorem litEnvFor_empty (W : World) (g : LitGate) (e : Std.U32) :
    LitEnvFor W g e CEnv.empty := trivial

theorem litEnvFor_of_isRoot {W : World} {g : LitGate}
    {e : Std.U32} {σ : CEnv} {ps : List Std.U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    LitEnvFor W g e σ := by
  cases σ with | mk s cs =>
  have : cs = [] := h.1
  subst this; trivial

theorem litEnvFor_of_litEnv {W : World} {g : LitGate}
    {e : Std.U32} {σ : CEnv} (h : LitEnv W g σ) :
    LitEnvFor W g e σ := by
  cases σ with | mk s cs =>
  rw [LitEnv, litCellsFor_iff] at h
  rw [LitEnvFor, litCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem litEnvForBody_of_litEnv {W : World} {g : LitGate}
    {b : Std.U32} {σ : CEnv} (h : LitEnv W g σ) :
    LitEnvForBody W g b σ := by
  cases σ with | mk s cs =>
  rw [LitEnv, litCellsFor_iff] at h
  rw [LitEnvForBody, litCellsFor_iff]
  intro i v hg _; exact h i v hg trivial

theorem litEnvFor_bound {W : World} {g : LitGate}
    {e idx : Std.U32} {σ : CEnv} {v : CVal}
    (h1 : W.node e = some (.Bound idx)) (h2 : σ.cell idx.val = some v)
    (hσ : LitEnvFor W g e σ) :
    LitVal W g v :=
  (litEnvFor_iff.mp hσ) idx.val v h2 fun hav => by
    cases hav with
    | bound hb hne => rw [h1] at hb; cases hb; exact hne rfl
    | _ => simp_all

theorem litEnvFor_appL {W : World} {g : LitGate}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : LitEnvFor W g e σ) : LitEnvFor W g f σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb hf _ => rw [h1] at hb; cases hb; exact hf
      | _ => simp_all)

theorem litEnvFor_appR {W : World} {g : LitGate}
    {e f a : Std.U32} {σ : CEnv} (h1 : W.node e = some (.App f a))
    (hσ : LitEnvFor W g e σ) : LitEnvFor W g a σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | app hb _ ha => rw [h1] at hb; cases hb; exact ha
      | _ => simp_all)

theorem litEnvFor_lamDom {W : World} {g : LitGate}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : LitEnvFor W g e σ) : LitEnvFor W g d σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem litEnvFor_lamBody {W : World} {g : LitGate}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Lam d b))
    (hσ : LitEnvFor W g e σ) : LitEnvForBody W g b σ :=
  litEnvForBody_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | lam hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem litEnvFor_piDom {W : World} {g : LitGate}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : LitEnvFor W g e σ) : LitEnvFor W g d σ :=
  litEnvFor_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb hd _ => rw [h1] at hb; cases hb; exact hd
      | _ => simp_all)

theorem litEnvFor_piBody {W : World} {g : LitGate}
    {e d b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Pi d b))
    (hσ : LitEnvFor W g e σ) : LitEnvForBody W g b σ :=
  litEnvForBody_iff.mpr fun i v hc hna =>
    (litEnvFor_iff.mp hσ) i v hc fun hav => hna (by
      cases hav with
      | pi hb _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem litEnvFor_letTy {W : World} {g : LitGate}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : LitEnvFor W g e σ) : LitEnvFor W g t σ :=
  litEnvFor_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb ht _ _ => rw [h1] at hb; cases hb; exact ht
      | _ => simp_all)

theorem litEnvFor_letVal {W : World} {g : LitGate}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : LitEnvFor W g e σ) : LitEnvFor W g v σ :=
  litEnvFor_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ hv _ => rw [h1] at hb; cases hb; exact hv
      | _ => simp_all)

theorem litEnvFor_letBody {W : World} {g : LitGate}
    {e t v b : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Let t v b))
    (hσ : LitEnvFor W g e σ) : LitEnvForBody W g b σ :=
  litEnvForBody_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | letE hb _ _ hbd => rw [h1] at hb; cases hb; exact hbd
      | _ => simp_all)

theorem litEnvFor_projRecv {W : World} {g : LitGate}
    {e owner idx s : Std.U32} {σ : CEnv} (h1 : W.node e = some (.Proj owner idx s))
    (hσ : LitEnvFor W g e σ) : LitEnvFor W g s σ :=
  litEnvFor_iff.mpr fun i x hc hna =>
    (litEnvFor_iff.mp hσ) i x hc fun hav => hna (by
      cases hav with
      | proj hb hs => rw [h1] at hb; cases hb; exact hs
      | _ => simp_all)

theorem litEnvFor_push {W : World} {g : LitGate}
    {b : Std.U32} {σ : CEnv} {a : CVal}
    (hσ : LitEnvForBody W g b σ) (ha : LitVal W g a) :
    LitEnvFor W g b (σ.push a) :=
  litEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero =>
      cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hc; subst hc; exact ha
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (litEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

theorem litEnvFor_agree {W₀ W : World} {g : LitGate}
    (hn : W₀.node = W.node) {e : Std.U32} {σ' σ : CEnv}
    (ha : Agree W e σ' σ) (hσ : LitEnvFor W₀ g e σ) :
    LitEnvFor W₀ g e σ' :=
  litEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq_lit hn).mpr hav))
    exact (litEnvFor_iff.mp hσ) i v (heq.symm.trans hc) hna

theorem litEnvFor_agree_symm {W₀ W : World} {g : LitGate}
    (hn : W₀.node = W.node) {e : Std.U32} {σ σ' : CEnv}
    (ha : Agree W e σ σ') (hσ : LitEnvFor W₀ g e σ) :
    LitEnvFor W₀ g e σ' :=
  litEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i (fun hav => hna ((avoids_world_eq_lit hn).mpr hav))
    exact (litEnvFor_iff.mp hσ) i v (heq.trans hc) hna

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
