import Proof.Nbe.SemanticSupport
import Proof.Nbe.FrozenJudgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Term-level locals a computation reaches

`LocOcc W a j`: the term-level local `j` occurs in code `a` where a computation
can reach it: as a local head, in a head's type or a local head's let-value
term, in a spine argument, in a closure's terms, in a captured cell its
closure's terms mention, or in a lambda's type's domain. `FreeMentions W e j`:
the stored term `e` contains the `Free j` node.

Every local a judgment's results reach lies in a set `S` when every local its
inputs reach does, provided the frame's locals in `S` carry types and values
within `S` and installed declaration terms contain no locals
(`Derives.locIn`). -/

/-- A stored term contains the free local `j`. Binders do not shift free locals. -/
inductive FreeMentions (W : World) : Std.U32 → Nat → Prop
  | free {e i} : W.node e = some (.Free i) → FreeMentions W e i.val
  | appF {e f a j} : W.node e = some (.App f a) → FreeMentions W f j → FreeMentions W e j
  | appA {e f a j} : W.node e = some (.App f a) → FreeMentions W a j → FreeMentions W e j
  | lamD {e d b j} : W.node e = some (.Lam d b) → FreeMentions W d j → FreeMentions W e j
  | lamB {e d b j} : W.node e = some (.Lam d b) → FreeMentions W b j → FreeMentions W e j
  | piD {e d b j} : W.node e = some (.Pi d b) → FreeMentions W d j → FreeMentions W e j
  | piB {e d b j} : W.node e = some (.Pi d b) → FreeMentions W b j → FreeMentions W e j
  | letT {e t v b j} : W.node e = some (.Let t v b) → FreeMentions W t j → FreeMentions W e j
  | letV {e t v b j} : W.node e = some (.Let t v b) → FreeMentions W v j → FreeMentions W e j
  | letB {e t v b j} : W.node e = some (.Let t v b) → FreeMentions W b j → FreeMentions W e j
  | proj {e n f s j} : W.node e = some (.Proj n f s) → FreeMentions W s j → FreeMentions W e j

mutual

inductive LocOcc (W : World) : CVal → Nat → Prop
  | head {id i ty v es} : LocOcc W (.neutral (.loc id i ty v) es) i
  | headTy {h es j} : LocOccHead W h j → LocOcc W (.neutral h es) j
  | arg {h es a j} : CElim.app a ∈ es → LocOcc W a j → LocOcc W (.neutral h es) j
  | lamTerm {d σ b j} : FreeMentions W d j ∨ FreeMentions W b j → LocOcc W (.lam d σ b) j
  | lam {d σ b i a j} : ClosureMentions W d b i → σ.cell i = some a → LocOcc W a j →
      LocOcc W (.lam d σ b) j
  | piTerm {d σ b j} : FreeMentions W d j ∨ FreeMentions W b j → LocOcc W (.pi d σ b) j
  | pi {d σ b i a j} : ClosureMentions W d b i → σ.cell i = some a → LocOcc W a j →
      LocOcc W (.pi d σ b) j
  | lamTypeDom {d σ b j} : LocOcc W d j → LocOcc W (.lamType d σ b) j
  | lamTypeTerm {d σ b j} : FreeMentions W b j → LocOcc W (.lamType d σ b) j
  | lamTypeEnv {d σ b i a j} : Mentions W b (i + 1) → σ.cell i = some a → LocOcc W a j →
      LocOcc W (.lamType d σ b) j

inductive LocOccHead (W : World) : CHead → Nat → Prop
  | rigid {k ty j} : LocOcc W ty j → LocOccHead W (.rigid k ty) j
  | locTy {id i ty v j} : LocOcc W ty j → LocOccHead W (.loc id i ty v) j
  | locValue {id i ty t j} : FreeMentions W t j → LocOccHead W (.loc id i ty (some t)) j

end

section Within

variable (W : World) (S : Nat → Prop)

/-- Every local a code reaches lies in `S`. -/
def LocIn (a : CVal) : Prop := ∀ j, LocOcc W a j → S j

/-- Every local a head reaches lies in `S`. -/
def HeadLocIn (h : CHead) : Prop := ∀ j, LocOccHead W h j → S j

/-- Every local a term and the cells it mentions reach lies in `S`. -/
def TermLocIn (σ : CEnv) (e : Std.U32) : Prop :=
  (∀ j, FreeMentions W e j → S j) ∧ ∀ i a, Mentions W e i → σ.cell i = some a → LocIn W S a

/-- Every application argument of a spine reaches only locals in `S`. -/
def ElimsLocIn (es : List CElim) : Prop := ∀ a, CElim.app a ∈ es → LocIn W S a

/-- Every member of a list reaches only locals in `S`. -/
def ListLocIn (xs : List CVal) : Prop := ∀ a ∈ xs, LocIn W S a

/-- The frame's locals in `S` carry types and let-values reaching only `S`. -/
def FrameLocIn (Δ : Ctx) : Prop :=
  ∀ i l, S i → Δ.locals i = some l → HeadLocIn W S (.loc l.id i l.ty l.value)

/-- Installed declaration terms contain no term-level locals. -/
def DeclarationsFrozen : Prop :=
  ∀ n d, W.decl n = some d → FrozenTerm W d.ty ∧
    (∀ value hints, d.kind = .Definition value hints → FrozenTerm W value) ∧
    (∀ np ni nm minors rules k parent, d.kind = .Recursor np ni nm minors rules k parent →
      ∀ rule ∈ rules.val, FrozenTerm W rule.rhs)

/-- Judgments whose inputs reach only locals in `S` produce results reaching only locals in `S`. -/
def Form.LocOK : Form → Prop
  | .eval σ e v => TermLocIn W S σ e → LocIn W S v
  | .apply f a r => LocIn W S f → LocIn W S a → LocIn W S r
  | .applyElims f es r => LocIn W S f → ElimsLocIn W S es → LocIn W S r
  | .project s _ _ r => LocIn W S s → LocIn W S r
  | .strList _ _ r => LocIn W S r
  | .strCtor s r => LocIn W S s → LocIn W S r
  | .stringType _ s τ => LocIn W S s → LocIn W S τ
  | .whnf v r => LocIn W S v → LocIn W S r
  | .step v r => LocIn W S v → LocIn W S r
  | .iotaK _ _ _ m m' => LocIn W S m → LocIn W S m'
  | .iotaEta _ m m' => LocIn W S m → LocIn W S m'
  | .iotaLit m m' => LocIn W S m → LocIn W S m'
  | .kCtor _ _ m c => LocIn W S m → LocIn W S c
  | .structEta _ m r => LocIn W S m → LocIn W S r
  | .etaFields m _ _ _ acc r => LocIn W S m → LocIn W S acc → LocIn W S r
  | .instMany T args R => LocIn W S T → ListLocIn W S args → LocIn W S R
  | .majorPremise _ _ pre D => ListLocIn W S pre → LocIn W S D
  | .dom v D => LocIn W S v → LocIn W S D
  | .constType _ _ T => LocIn W S T
  | .headTy _ h τ => HeadLocIn W S h → LocIn W S τ
  | .infer _ σ e τ => TermLocIn W S σ e → LocIn W S τ
  | .vtype _ v τ => LocIn W S v → LocIn W S τ
  | .inst p a τ => LocIn W S p → LocIn W S a → LocIn W S τ
  | .spine _ c T es τ => LocIn W S c → LocIn W S T → ElimsLocIn W S es → LocIn W S τ
  | .projType _ s st _ _ τ => LocIn W S s → LocIn W S st → LocIn W S τ
  | .projFields s _ _ _ _ T R => LocIn W S s → LocIn W S T → LocIn W S R
  | _ => True

end Within

section Shapes

variable {W : World} {S : Nat → Prop}

theorem FrozenTerm.no_free {e j} (term : FrozenTerm W e) : ¬ FreeMentions W e j := by
  intro mentions
  induction mentions with
  | free node => exact term.not_free node
  | appF node _ ih | appA node _ ih | lamD node _ ih | lamB node _ ih | piD node _ ih | piB node _ ih
    | letT node _ ih | letV node _ ih | letB node _ ih | proj node _ ih =>
    exact ih (term.child node (by simp [nodeChildren]))

theorem termLocIn_root_frozen {ps us e} (term : FrozenTerm W e) : TermLocIn W S (CEnv.root ps us) e :=
  ⟨fun _ mentions => (term.no_free mentions).elim, fun i a _ found => by
    simp [CEnv.root, CEnv.cell, CEnv.cells] at found⟩

theorem termLocIn_empty_cells {s e} (free : ∀ j, FreeMentions W e j → S j) : TermLocIn W S (.mk s []) e :=
  ⟨free, fun i a _ found => by simp [CEnv.cell, CEnv.cells] at found⟩

theorem locIn_const_nil {n us c} : LocIn W S (.neutral (.const n us c) []) := by
  intro j h
  cases h with
  | headTy hh => cases hh
  | arg hm => simp at hm

theorem locIn_named {n us c} (h : W.Named n us c) : LocIn W S c := by
  obtain ⟨_, _, rfl⟩ := h
  exact locIn_const_nil

theorem locIn_sort {u} : LocIn W S (.sort u) := by intro j h; cases h
theorem locIn_nat {k} : LocIn W S (.nat k) := by intro j h; cases h
theorem locIn_str {e} : LocIn W S (.str e) := by intro j h; cases h
theorem locIn_unused : LocIn W S .unused := by intro j h; cases h

theorem locIn_natCtor {k c} (h : NatCtor W k c) : LocIn W S c := by
  cases k with
  | zero => obtain ⟨_, _, hn⟩ := h; exact locIn_named hn
  | succ k =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    intro j ho
    cases ho with
    | headTy hh => cases hh
    | arg hm ho =>
      simp only [List.mem_singleton, CElim.app.injEq] at hm
      subst hm; exact locIn_nat j ho

theorem locIn_nativeResult {op a b r} (h : NativeResult W op a b r) : LocIn W S r := by
  cases op <;> simp only [NativeResult] at h
  case ShiftLeft => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (subst h; exact locIn_nat)
  all_goals first
    | (subst h; exact locIn_nat)
    | (obtain ⟨_, rfl⟩ := h; exact locIn_nat)
    | (obtain ⟨_, _, hn⟩ := h; exact locIn_named hn)

theorem locIn_neutral_head {h es} (v : LocIn W S (.neutral h es)) : LocIn W S (.neutral h []) := by
  intro j ho
  cases ho with
  | head => exact v j .head
  | headTy hh => exact v j (.headTy hh)
  | arg hm => simp at hm

theorem locIn_neutral_elims {h es} (v : LocIn W S (.neutral h es)) : ElimsLocIn W S es :=
  fun a hm j ho => v j (.arg hm ho)

theorem locIn_neutral_headIn {h es} (v : LocIn W S (.neutral h es)) : HeadLocIn W S h :=
  fun j ho => v j (.headTy ho)

theorem locIn_neutral {h es} (head : LocIn W S (.neutral h [])) (elims : ElimsLocIn W S es) :
    LocIn W S (.neutral h es) := by
  intro j ho
  cases ho with
  | head => exact head j .head
  | headTy hh => exact head j (.headTy hh)
  | arg hm ho => exact elims _ hm j ho

theorem elimsLocIn_append {es es'} (left : ElimsLocIn W S es) (right : ElimsLocIn W S es') : ElimsLocIn W S (es ++ es') := by
  intro a hm
  rcases List.mem_append.mp hm with hm | hm
  · exact left a hm
  · exact right a hm

theorem elimsLocIn_app {a} (v : LocIn W S a) : ElimsLocIn W S [.app a] := by
  intro b hm
  simp only [List.mem_singleton, CElim.app.injEq] at hm
  subst hm; exact v

theorem elimsLocIn_proj {n i} : ElimsLocIn W S [.proj n i] := by
  intro b hm; simp at hm

theorem elimsLocIn_cons_app {a es} (v : ElimsLocIn W S (.app a :: es)) : LocIn W S a ∧ ElimsLocIn W S es :=
  ⟨v a List.mem_cons_self, fun b hm => v b (List.mem_cons_of_mem _ hm)⟩

theorem elimsLocIn_cons_proj {n i es} (v : ElimsLocIn W S (.proj n i :: es)) : ElimsLocIn W S es :=
  fun b hm => v b (List.mem_cons_of_mem _ hm)

theorem elimsLocIn_of_appElims {args} (v : ListLocIn W S args) : ElimsLocIn W S (appElims args) := by
  intro b hm
  simp only [appElims, List.mem_map, CElim.app.injEq] at hm
  obtain ⟨a, ha, rfl⟩ := hm
  exact v a ha

theorem listLocIn_append {xs ys} (left : ListLocIn W S xs) (right : ListLocIn W S ys) : ListLocIn W S (xs ++ ys) := by
  intro a hm
  rcases List.mem_append.mp hm with hm | hm
  · exact left a hm
  · exact right a hm

theorem listLocIn_leading {es} (v : ElimsLocIn W S es) : ListLocIn W S (leadingArgs es).1 :=
  fun a hm => v a (leadingArgs_fst_mem hm)

theorem elimsLocIn_leading_rest {es} (v : ElimsLocIn W S es) : ElimsLocIn W S (leadingArgs es).2 :=
  fun a hm => v a (leadingArgs_snd_mem hm)

theorem listLocIn_appArgs {es args} (h : appArgs es = some args) (v : ElimsLocIn W S es) : ListLocIn W S args :=
  fun a hm => v a (appArgs_mem h hm)

theorem locIn_snoc_app {c a} (vc : LocIn W S c) (va : LocIn W S a) : LocIn W S (c.snoc (.app a)) := by
  cases c with
  | neutral h es =>
    exact locIn_neutral (locIn_neutral_head vc) (elimsLocIn_append (locIn_neutral_elims vc) (elimsLocIn_app va))
  | _ => exact vc

theorem locIn_snoc_proj {c n i} (vc : LocIn W S c) : LocIn W S (c.snoc (.proj n i)) := by
  cases c with
  | neutral h es =>
    exact locIn_neutral (locIn_neutral_head vc) (elimsLocIn_append (locIn_neutral_elims vc) elimsLocIn_proj)
  | _ => exact vc

theorem termLocIn_sub {σ e c} (v : TermLocIn W S σ e) (free : ∀ j, FreeMentions W c j → FreeMentions W e j)
    (mentions : ∀ i, Mentions W c i → Mentions W e i) : TermLocIn W S σ c :=
  ⟨fun j h => v.1 j (free j h), fun i a h found => v.2 i a (mentions i h) found⟩

theorem termLocIn_push {σ : CEnv} {x : CVal} {e b : Std.U32} (v : TermLocIn W S σ e) (vx : LocIn W S x)
    (free : ∀ j, FreeMentions W b j → FreeMentions W e j)
    (mentions : ∀ i, Mentions W b (i + 1) → Mentions W e i) : TermLocIn W S (σ.push x) b := by
  refine ⟨fun j h => v.1 j (free j h), ?_⟩
  intro i a h found
  cases i with
  | zero =>
    simp only [CEnv.cell_push_zero, Option.some.injEq] at found
    subst found; exact vx
  | succ i => exact v.2 i a (mentions i h) (by simpa using found)

/-- A closure built from a term under an agreeing environment reaches only what the term and its cells reach. -/
theorem locIn_lam_of {σ σ' e d b} (v : TermLocIn W S σ e) (agree : Agree W e σ σ')
    (free : ∀ j, FreeMentions W d j ∨ FreeMentions W b j → FreeMentions W e j)
    (mentions : ∀ i, ClosureMentions W d b i → Mentions W e i) : LocIn W S (.lam d σ' b) := by
  intro j ho
  cases ho with
  | lamTerm h => exact v.1 j (free j h)
  | lam hi hc ha => exact v.2 _ _ (mentions _ hi) (by rw [agree.2 _ (mentions _ hi)]; exact hc) j ha

theorem locIn_pi_of {σ σ' e d b} (v : TermLocIn W S σ e) (agree : Agree W e σ σ')
    (free : ∀ j, FreeMentions W d j ∨ FreeMentions W b j → FreeMentions W e j)
    (mentions : ∀ i, ClosureMentions W d b i → Mentions W e i) : LocIn W S (.pi d σ' b) := by
  intro j ho
  cases ho with
  | piTerm h => exact v.1 j (free j h)
  | pi hi hc ha => exact v.2 _ _ (mentions _ hi) (by rw [agree.2 _ (mentions _ hi)]; exact hc) j ha

theorem termLocIn_lam_body {d σ b a} (v : LocIn W S (.lam d σ b)) (va : LocIn W S a) :
    TermLocIn W S (σ.push a) b := by
  refine ⟨fun j h => v j (.lamTerm (.inr h)), ?_⟩
  intro i c h found
  cases i with
  | zero =>
    simp only [CEnv.cell_push_zero, Option.some.injEq] at found
    subst found; exact va
  | succ i => exact fun j ho => v j (.lam (.inr h) (by simpa using found) ho)

theorem termLocIn_lam_dom {d σ b} (v : LocIn W S (.lam d σ b)) : TermLocIn W S σ d :=
  ⟨fun j h => v j (.lamTerm (.inl h)), fun _ _ h found j ho => v j (.lam (.inl h) found ho)⟩

theorem termLocIn_pi_body {d σ b a} (v : LocIn W S (.pi d σ b)) (va : LocIn W S a) :
    TermLocIn W S (σ.push a) b := by
  refine ⟨fun j h => v j (.piTerm (.inr h)), ?_⟩
  intro i c h found
  cases i with
  | zero =>
    simp only [CEnv.cell_push_zero, Option.some.injEq] at found
    subst found; exact va
  | succ i => exact fun j ho => v j (.pi (.inr h) (by simpa using found) ho)

theorem termLocIn_pi_dom {d σ b} (v : LocIn W S (.pi d σ b)) : TermLocIn W S σ d :=
  ⟨fun j h => v j (.piTerm (.inl h)), fun _ _ h found j ho => v j (.pi (.inl h) found ho)⟩

theorem termLocIn_lamType_body {d σ b a} (v : LocIn W S (.lamType d σ b)) (va : LocIn W S a) :
    TermLocIn W S (σ.push a) b := by
  refine ⟨fun j h => v j (.lamTypeTerm h), ?_⟩
  intro i c h found
  cases i with
  | zero =>
    simp only [CEnv.cell_push_zero, Option.some.injEq] at found
    subst found; exact va
  | succ i => exact fun j ho => v j (.lamTypeEnv h (by simpa using found) ho)

theorem locIn_lamType_dom {d σ b} (v : LocIn W S (.lamType d σ b)) : LocIn W S d :=
  fun j ho => v j (.lamTypeDom ho)

theorem locIn_rigidVar {k D} (v : LocIn W S D) : LocIn W S (.rigidVar k D) := by
  intro j ho
  cases ho with
  | headTy hh => cases hh with | rigid ho => exact v j ho
  | arg hm => simp at hm

end Shapes

mutual

/-- A local reached in a tag variant is reached in the code: variation keeps heads, head types, terms and shape. -/
theorem LocOcc.tagBack {W : World} :
    ∀ {c c' : CVal} {j : Nat}, TagVariant W.ClassFits c c' → LocOcc W c' j → LocOcc W c j
  | _, _, _, hv, .head => by
    cases hv with
    | neutral hh _ => cases hh; exact .head
  | _, _, _, hv, .headTy ho => by
    cases hv with
    | neutral hh _ => exact .headTy (LocOccHead.tagBack hh ho)
  | _, _, _, hv, .arg hm ho => by
    cases hv with
    | neutral _ hs =>
      obtain ⟨a, ha, hva⟩ := CElim.TagVariants.app_rev hs _ hm
      exact .arg ha (LocOcc.tagBack hva ho)
  | _, _, _, hv, .lamTerm h => by cases hv; exact .lamTerm h
  | _, _, _, hv, .lam hcm hcell ho => by
    cases hv with
    | lam hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact .lam hcm ha (LocOcc.tagBack hva ho)
  | _, _, _, hv, .piTerm h => by cases hv; exact .piTerm h
  | _, _, _, hv, .pi hcm hcell ho => by
    cases hv with
    | pi hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact .pi hcm ha (LocOcc.tagBack hva ho)
  | _, _, _, hv, .lamTypeDom ho => by
    cases hv with
    | lamType hd _ => exact .lamTypeDom (LocOcc.tagBack hd ho)
  | _, _, _, hv, .lamTypeTerm h => by cases hv; exact .lamTypeTerm h
  | _, _, _, hv, .lamTypeEnv hm hcell ho => by
    cases hv with
    | lamType _ hσ =>
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ hcell
      exact .lamTypeEnv hm ha (LocOcc.tagBack hva ho)

theorem LocOccHead.tagBack {W : World} :
    ∀ {h h' : CHead} {j : Nat}, CHead.TagVariant W.ClassFits h h' → LocOccHead W h' j → LocOccHead W h j
  | _, _, _, hh, .rigid ho => by cases hh; exact .rigid ho
  | _, _, _, hh, .locTy ho => by cases hh; exact .locTy ho
  | _, _, _, hh, .locValue h => by cases hh; exact .locValue h

end

theorem locIn_tagVariant {W : World} {S : Nat → Prop} {c c'} (hv : TagVariant W.ClassFits c c')
    (v : LocIn W S c) : LocIn W S c' := fun j ho => v j (LocOcc.tagBack hv ho)

end Kernel.Proof.Nbe
