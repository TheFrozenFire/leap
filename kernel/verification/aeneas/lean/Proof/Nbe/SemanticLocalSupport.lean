import Proof.Nbe.SemanticSupport
import Proof.Nbe.FrozenJudgments
import Proof.Nbe.Readback
import Proof.Inductive.LocalRenamingSupport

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
  | strTerm {e j} : FreeMentions W e j → LocOcc W (.str e) j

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
theorem locIn_str {e s} (node : W.node e = some (.Str s)) : LocIn W S (.str e) := by
  intro j h
  cases h with
  | strTerm h => cases h <;> simp_all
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
  fun _ hm j ho => v j (.arg hm ho)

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
  | _, _, _, hv, .strTerm h => by cases hv; exact .strTerm h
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

section Closures

variable {W : World} {S : Nat → Prop}

theorem locIn_localCode {Δ : Ctx} {e : Std.U32} {σ : CEnv} {i : Std.U32} {l : LocalCode}
    (frame : FrameLocIn W S Δ) (node : W.node e = some (.Free i)) (local_ : Δ.locals i.val = some l)
    (inputs : TermLocIn W S σ e) : LocIn W S (l.code i.val) := by
  intro j ho
  simp only [LocalCode.code] at ho
  cases ho with
  | head => exact inputs.1 _ (.free node)
  | headTy hh => exact frame _ l (inputs.1 _ (.free node)) local_ j hh
  | arg hm => simp at hm

theorem headLocIn_const {n us c} : HeadLocIn W S (.const n us c) := by
  intro j h; cases h

theorem listLocIn_take {xs} (v : ListLocIn W S xs) (n : Nat) : ListLocIn W S (xs.take n) :=
  fun a hm => v a (List.mem_of_mem_take hm)

theorem listLocIn_drop {xs} (v : ListLocIn W S xs) (n : Nat) : ListLocIn W S (xs.drop n) :=
  fun a hm => v a (List.mem_of_mem_drop hm)

theorem listLocIn_cons {a xs} (v : ListLocIn W S (a :: xs)) : LocIn W S a ∧ ListLocIn W S xs :=
  ⟨v a List.mem_cons_self, fun b hm => v b (List.mem_cons_of_mem _ hm)⟩

/-- A lambda's inferred type reaches only what its evaluated domain and its term with agreeing cells reach. -/
theorem locIn_lamType_of {σ σ' e dom body d} (inputs : TermLocIn W S σ e) (agree : Agree W e σ σ')
    (node : W.node e = some (.Lam dom body)) (vd : LocIn W S d) : LocIn W S (.lamType d σ' body) := by
  intro j ho
  cases ho with
  | lamTypeDom h => exact vd j h
  | lamTypeTerm h => exact inputs.1 j (.lamB node h)
  | lamTypeEnv hm hc ha =>
    exact inputs.2 _ _ (.lamB node hm) (by rw [agree.2 _ (.lamB node hm)]; exact hc) j ha

/-- A lambda value's type reaches only what its domain value and the lambda reach. -/
theorem locIn_lamType_of_lam {d σ b D} (v : LocIn W S (.lam d σ b)) (vD : LocIn W S D) :
    LocIn W S (.lamType D σ b) := by
  intro j ho
  cases ho with
  | lamTypeDom h => exact vD j h
  | lamTypeTerm h => exact v j (.lamTerm (.inr h))
  | lamTypeEnv hm hc ha => exact v j (.lam (.inr hm) hc ha)

end Closures

/-- **Every local a judgment's results reach lies in `S` when its inputs' locals do**, in a frame whose locals in `S` have types and let-values within `S`, over a world whose declaration terms contain no locals. -/
theorem Derives.locIn {W Δ f} (h : Derives W Δ f) (frozen : DeclarationsFrozen W) (S : Nat → Prop) :
    FrameLocIn W S Δ → f.LocOK W S := by
  induction h with
  | bound hn hc => intro _ inputs; exact inputs.2 _ _ (.bound hn) hc
  | free hn hl => intro frame inputs; exact locIn_localCode frame hn hl inputs
  | sort _ _ hv => intro _ _; subst hv; exact locIn_sort
  | const _ _ _ hv => intro _ _; subst hv; exact locIn_const_nil
  | nat => intro _ _; exact locIn_nat
  | str hn => intro _ _; exact locIn_str hn
  | lam hn hA =>
    intro _ inputs
    exact locIn_lam_of inputs hA (fun _ h => h.elim (.lamD hn) (.lamB hn)) (fun _ h => h.elim (.lamD hn) (.lamB hn))
  | pi hn hA =>
    intro _ inputs
    exact locIn_pi_of inputs hA (fun _ h => h.elim (.piD hn) (.piB hn)) (fun _ h => h.elim (.piD hn) (.piB hn))
  | app hn _ _ _ ihf iha ihr =>
    intro frame inputs
    exact ihr frame (ihf frame (termLocIn_sub inputs (fun _ h => .appF hn h) (fun _ h => .appF hn h)))
      (iha frame (termLocIn_sub inputs (fun _ h => .appA hn h) (fun _ h => .appA hn h)))
  | letE hn _ _ ihv ihb =>
    intro frame inputs
    have vx := ihv frame (termLocIn_sub inputs (fun _ h => .letV hn h) (fun _ h => .letV hn h))
    exact ihb frame (termLocIn_push inputs vx (fun _ h => .letB hn h) (fun _ h => .letB hn h))
  | proj hn _ _ ihs ihp =>
    intro frame inputs
    exact ihp frame (ihs frame (termLocIn_sub inputs (fun _ h => .proj hn h) (fun _ h => .proj hn h)))
  | beta _ ihb => intro frame vf va; exact ihb frame (termLocIn_lam_body vf va)
  | succLit => intro _ _ _; exact locIn_nat
  | neutralApp =>
    intro _ vf va
    exact locIn_neutral (locIn_neutral_head vf) (elimsLocIn_append (locIn_neutral_elims vf) (elimsLocIn_app va))
  | elimsNil => intro _ vf _; exact vf
  | elimsApp _ _ iha ihes =>
    intro frame vf ves
    obtain ⟨va, vrest⟩ := elimsLocIn_cons_app ves
    exact ihes frame (iha frame vf va) vrest
  | elimsProjRed _ _ _ _ ihw ihp ihes =>
    intro frame vf ves
    exact ihes frame (ihp frame (ihw frame vf)) (elimsLocIn_cons_proj ves)
  | elimsProj _ _ _ ihp ihes =>
    intro frame vf ves
    exact ihes frame (ihp frame vf) (elimsLocIn_cons_proj ves)
  | ctorProj _ _ _ hget => intro _ vs; exact locIn_neutral_elims vs _ (List.mem_of_getElem? hget)
  | neutralProj =>
    intro _ vs
    exact locIn_neutral (locIn_neutral_head vs) (elimsLocIn_append (locIn_neutral_elims vs) elimsLocIn_proj)
  | strProj _ _ _ ihsc ihw ihp => intro frame vs; exact ihp frame (ihw frame (ihsc frame vs))
  | strNil _ _ _ _ _ hchC hniC _ _ iha _ =>
    intro frame; exact iha frame (locIn_named hniC) (locIn_named hchC)
  | strCons _ _ _ _ hchC hcoC hcnC _ _ _ _ _ ihL ih1 ih2 ih3 ih4 _ =>
    intro frame
    exact ih4 frame (ih3 frame (ih1 frame (locIn_named hcoC) (locIn_named hchC))
      (ih2 frame (locIn_named hcnC) locIn_nat)) (ihL frame)
  | strCtor _ _ _ holC _ ihL iha => intro frame _; exact iha frame (locIn_named holC) (ihL frame)
  | stringIO _ hn => intro _ _; exact locIn_named hn
  | stringFull _ hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ => intro _ _; exact locIn_named hn
  | whnfRefl => intro _ v; exact v
  | whnfStep _ _ ihs ihw => intro frame v; exact ihw frame (ihs frame v)
  | stepLocal _ _ ihev ihel =>
    intro frame v
    have value := ihev frame (termLocIn_empty_cells fun j h => locIn_neutral_headIn v j (.locValue h))
    exact ihel frame value (locIn_neutral_elims v)
  | stepNative _ _ _ _ _ hr _ _ => intro _ _; exact locIn_nativeResult hr
  | stepDelta hdecl hkind _ _ _ _ ihev ihel =>
    intro frame v
    exact ihel frame (ihev frame (termLocIn_root_frozen ((frozen _ _ hdecl).2.1 _ _ hkind)))
      (locIn_neutral_elims v)
  | stepIota hdecl hkind _ hm0 _ _ _ _ hca hrule _ _ _ _ _ _ _ _ ihK ihE ihW ihL _ ihrhs ihapp ihrest =>
    intro frame v
    have ves := locIn_neutral_elims v
    have leading := listLocIn_leading ves
    have vm3 := ihW frame (ihE frame (ihK frame (leading _ (List.mem_of_getElem? hm0))))
    have cargs := listLocIn_appArgs hca (locIn_neutral_elims (ihL frame vm3))
    have rhs := ihrhs frame (termLocIn_root_frozen
      ((frozen _ _ hdecl).2.2 _ _ _ _ _ _ _ hkind _ (List.mem_of_find?_eq_some hrule)))
    have r1 := ihapp frame rhs (elimsLocIn_of_appElims (listLocIn_append (listLocIn_append
      (listLocIn_take leading _) (listLocIn_drop cargs _)) (listLocIn_drop leading _)))
    exact ihrest frame r1 (elimsLocIn_leading_rest ves)
  | stepQuot _ _ hm0 _ _ hf _ _ _ ihW _ ih1 ih2 ih3 =>
    intro frame v
    have ves := locIn_neutral_elims v
    have leading := listLocIn_leading ves
    have major := locIn_neutral_elims (ihW frame (leading _ (List.mem_of_getElem? hm0)))
    have r1 := ih1 frame (leading _ (List.mem_of_getElem? hf)) (major _ (by simp))
    have r2 := ih2 frame r1 (elimsLocIn_of_appElims (listLocIn_drop leading _))
    exact ih3 frame r2 (elimsLocIn_leading_rest ves)
  | iotaPlain => intro _ v; exact v
  | iotaKLike _ ihk => intro frame v; exact ihk frame v
  | etaSame => intro _ v; exact v
  | etaExpand _ _ ihs => intro frame v; exact ihs frame v
  | litSame => intro _ v; exact v
  | litNat hc => intro _ _; exact locIn_natCtor hc
  | litStr _ _ ihsc ihw => intro frame v; exact ihw frame (ihsc frame v)
  | kCtor _ _ _ hta _ _ _ _ hcc _ _ _ _ ihv ihw ihel _ _ _ =>
    intro frame vm
    have targs := listLocIn_appArgs hta (locIn_neutral_elims (ihw frame (ihv frame vm)))
    exact ihel frame (locIn_named hcc) (elimsLocIn_of_appElims (listLocIn_take targs _))
  | structEta _ _ _ _ hta _ _ _ _ _ _ _ hcc _ _ ihv ihw _ ihel ihef =>
    intro frame vm
    have targs := listLocIn_appArgs hta (locIn_neutral_elims (ihw frame (ihv frame vm)))
    exact ihef frame vm (ihel frame (locIn_named hcc) (elimsLocIn_of_appElims (listLocIn_take targs _)))
  | etaFieldsDone => intro _ _ vacc; exact vacc
  | etaFieldsNext _ _ _ _ ihp iha ihr =>
    intro frame vm vacc
    exact ihr frame vm (iha frame vacc (ihp frame vm))
  | instNil => intro _ vT _; exact vT
  | instCons _ _ _ _ ihw ihinst ihmany =>
    intro frame vT vargs
    obtain ⟨va, vrest⟩ := listLocIn_cons vargs
    exact ihmany frame (ihinst frame (ihw frame vT) va) vrest
  | majorPremise _ _ _ _ _ ihct ihmany ihw ihdom =>
    intro frame vpre
    exact ihdom frame (ihw frame (ihmany frame (ihct frame) vpre))
  | domLam _ ihev => intro frame v; exact ihev frame (termLocIn_lam_dom v)
  | domPi _ ihev => intro frame v; exact ihev frame (termLocIn_pi_dom v)
  | domLamType => intro _ v; exact locIn_lamType_dom v
  | constType hdecl _ _ ihev => intro frame; exact ihev frame (termLocIn_root_frozen (frozen _ _ hdecl).1)
  | headRigid => intro _ vh j ho; exact vh j (.rigid ho)
  | headLoc => intro _ vh j ho; exact vh j (.locTy ho)
  | headConst _ _ _ _ ihct => intro frame _; exact ihct frame
  | inferBound hn hc _ ihv => intro frame inputs; exact ihv frame (inputs.2 _ _ (.bound hn) hc)
  | inferFree hn hl _ ihv => intro frame inputs; exact ihv frame (locIn_localCode frame hn hl inputs)
  | inferSort _ _ _ hτ => intro _ _; subst hτ; exact locIn_sort
  | inferConst _ _ _ ihh => intro frame _; exact ihh frame headLocIn_const
  | inferNat _ _ hnm => intro _ _; exact locIn_named hnm
  | inferStr hn _ ihst => intro frame _; exact ihst frame (locIn_str hn)
  | appIOUses hn _ _ _ _ _ _ ihf ihw iha ihinst =>
    intro frame inputs
    exact ihinst frame (ihw frame (ihf frame (termLocIn_sub inputs (fun _ h => .appF hn h) (fun _ h => .appF hn h))))
      (iha frame (termLocIn_sub inputs (fun _ h => .appA hn h) (fun _ h => .appA hn h)))
  | appIOAvoids hn _ _ _ _ _ ihf ihw ihinst =>
    intro frame inputs
    exact ihinst frame (ihw frame (ihf frame (termLocIn_sub inputs (fun _ h => .appF hn h) (fun _ h => .appF hn h))))
      locIn_unused
  | appFullUses hn _ _ _ _ _ _ _ _ _ _ ihf ihw _ _ _ _ iha ihinst =>
    intro frame inputs
    exact ihinst frame (ihw frame (ihf frame (termLocIn_sub inputs (fun _ h => .appF hn h) (fun _ h => .appF hn h))))
      (iha frame (termLocIn_sub inputs (fun _ h => .appA hn h) (fun _ h => .appA hn h)))
  | appFullAvoids hn _ _ _ _ _ _ _ _ _ ihf ihw _ _ _ _ ihinst =>
    intro frame inputs
    exact ihinst frame (ihw frame (ihf frame (termLocIn_sub inputs (fun _ h => .appF hn h) (fun _ h => .appF hn h))))
      locIn_unused
  | lamIO hn _ hA ihd =>
    intro frame inputs
    exact locIn_lamType_of inputs hA hn (ihd frame (termLocIn_sub inputs (fun _ h => .lamD hn h) (fun _ h => .lamD hn h)))
  | lamFull hn _ _ _ _ _ _ hA _ _ ihd _ =>
    intro frame inputs
    exact locIn_lamType_of inputs hA hn (ihd frame (termLocIn_sub inputs (fun _ h => .lamD hn h) (fun _ h => .lamD hn h)))
  | inferPi => intro _ _; exact locIn_sort
  | letIO hn _ _ ihv ihb =>
    intro frame inputs
    have vx := ihv frame (termLocIn_sub inputs (fun _ h => .letV hn h) (fun _ h => .letV hn h))
    exact ihb frame (termLocIn_push inputs vx (fun _ h => .letB hn h) (fun _ h => .letB hn h))
  | letFull hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihv ihb =>
    intro frame inputs
    have vx := ihv frame (termLocIn_sub inputs (fun _ h => .letV hn h) (fun _ h => .letV hn h))
    exact ihb frame (termLocIn_push inputs vx (fun _ h => .letB hn h) (fun _ h => .letB hn h))
  | inferProj hn _ _ _ ihs ihsv ihpt =>
    intro frame inputs
    have sub := termLocIn_sub inputs (fun _ h => .proj hn h) (fun _ h => .proj hn h)
    exact ihpt frame (ihsv frame sub) (ihs frame sub)
  | ioOfFull _ ih => intro frame inputs; exact ih frame inputs
  | vSortIO => intro _ _; exact locIn_sort
  | vSortFull _ => intro _ _; exact locIn_sort
  | vNat _ hn => intro _ _; exact locIn_named hn
  | vStr _ ihst => intro frame v; exact ihst frame v
  | vLamIO _ ihdom => intro frame v; exact locIn_lamType_of_lam v (ihdom frame v)
  | vLamFull _ _ _ _ _ _ _ _ ihdom _ => intro frame v; exact locIn_lamType_of_lam v (ihdom frame v)
  | vPiIO => intro _ _; exact locIn_sort
  | vPiFull => intro _ _; exact locIn_sort
  | vLamTypeFull => intro _ _; exact locIn_sort
  | vNeutral _ _ ihh ihsp =>
    intro frame v
    exact ihsp frame (locIn_neutral_head v) (ihh frame (locIn_neutral_headIn v)) (locIn_neutral_elims v)
  | vtypeVariant hv _ ih => intro frame v; exact ih frame (locIn_tagVariant hv v)
  | spineNil => intro _ _ vT _; exact vT
  | spineAppIO _ _ _ _ ihw ihinst ihsp =>
    intro frame vc vT ves
    obtain ⟨va, vrest⟩ := elimsLocIn_cons_app ves
    exact ihsp frame (locIn_snoc_app vc va) (ihinst frame (ihw frame vT) va) vrest
  | spineAppFull _ _ _ _ _ _ _ _ ihw _ _ _ _ ihinst ihsp =>
    intro frame vc vT ves
    obtain ⟨va, vrest⟩ := elimsLocIn_cons_app ves
    exact ihsp frame (locIn_snoc_app vc va) (ihinst frame (ihw frame vT) va) vrest
  | spineProj _ _ ihpt ihsp =>
    intro frame vc vT ves
    exact ihsp frame (locIn_snoc_proj vc) (ihpt frame vc vT) (elimsLocIn_cons_proj ves)
  | instPi _ ihev => intro frame vp va; exact ihev frame (termLocIn_pi_body vp va)
  | instLamType _ ihinf => intro frame vp va; exact ihinf frame (termLocIn_lamType_body vp va)
  | projType _ hsa _ _ _ _ _ _ _ _ _ _ _ _ ihw _ ihct ihmany ihfields ihw2 ihdom _ =>
    intro frame vs vst
    have sargs := listLocIn_appArgs hsa (locIn_neutral_elims (ihw frame vst))
    exact ihdom frame (ihw2 frame (ihfields frame vs (ihmany frame (ihct frame) (listLocIn_take sargs _))))
  | projFieldsDone => intro _ _ vT; exact vT
  | projFieldsUses _ _ _ _ _ _ _ _ _ ihw _ _ ihproj ihinst ihrest =>
    intro frame vs vT
    exact ihrest frame vs (ihinst frame (ihw frame vT) (ihproj frame vs))
  | projFieldsAvoids _ _ _ _ _ _ ihw ihinst ihrest =>
    intro frame vs vT
    exact ihrest frame vs (ihinst frame (ihw frame vT) locIn_unused)
  | _ => intro _; trivial

open Kernel.Proof.Inductive (LocalSupport)

/-- The free local `j` occurs in an expression outside local annotations. -/
def LocalFreeIn (j : Nat) : ConLeche.Expr → Prop
  | .fvar i _ => j = i
  | .app a b | .lam a b | .forallE a b => LocalFreeIn j a ∨ LocalFreeIn j b
  | .letE a v b => LocalFreeIn j a ∨ LocalFreeIn j v ∨ LocalFreeIn j b
  | .proj _ _ a => LocalFreeIn j a
  | _ => False

theorem LocalSupport.freeIn {allowed : List Nat} {j : Nat} {x : ConLeche.Expr}
    (support : LocalSupport allowed x) (free : LocalFreeIn j x) : j ∈ allowed := by
  induction x with
  | fvar _ _ => simp only [LocalFreeIn] at free; subst free; exact support.1
  | app _ _ iha ihb | lam _ _ iha ihb | forallE _ _ iha ihb =>
    rcases free with free | free
    · exact iha support.1 free
    · exact ihb support.2 free
  | letE _ _ _ iha ihv ihb =>
    rcases free with free | free | free
    · exact iha support.1 free
    · exact ihv support.2.1 free
    · exact ihb support.2.2 free
  | proj _ _ _ ih => exact ih support free
  | _ => exact free.elim

theorem Spec.LocallyScoped.freeIn {bound j : Nat} {x : ConLeche.Expr}
    (bounded : Spec.LocallyScoped bound x) (free : LocalFreeIn j x) : j < bound := by
  induction x with
  | fvar _ _ => simp only [LocalFreeIn] at free; subst free; exact bounded.1
  | app _ _ iha ihb | lam _ _ iha ihb | forallE _ _ iha ihb =>
    rcases free with free | free
    · exact iha bounded.1 free
    · exact ihb bounded.2 free
  | letE _ _ _ iha ihv ihb =>
    rcases free with free | free | free
    · exact iha bounded.1 free
    · exact ihv bounded.2.1 free
    · exact ihb bounded.2.2 free
  | proj _ _ _ ih => exact ih bounded free
  | _ => exact free.elim

/-- A stored term's free locals are free in its reading, when the reading's arena agrees with the world's syntax. -/
theorem FreeMentions.reads {W : World} {t : term.Terms} {environment locals}
    (nodes : ∀ (e : Std.U32) n, (Spec.arenaData t.scope.nodes)[e.val]? = some n → W.node e = some n) :
    ∀ {e j x}, FreeMentions W e j → Spec.ExprReads t environment locals e x → LocalFreeIn j x := by
  intro e j x mentions reading
  induction mentions generalizing x with
  | free node =>
    obtain ⟨_, stored, shape⟩ := Terms.exprReads_node reading
    cases (nodes _ _ stored).symm.trans node
    cases shape; rfl
  | appF node _ ih | appA node _ ih | lamD node _ ih | lamB node _ ih | piD node _ ih | piB node _ ih
    | letT node _ ih | letV node _ ih | letB node _ ih | proj node _ ih =>
    obtain ⟨_, stored, shape⟩ := Terms.exprReads_node reading
    cases (nodes _ _ stored).symm.trans node
    cases shape <;> simp only [LocalFreeIn] <;> first
      | exact .inl (ih ‹_›)
      | exact .inr (ih ‹_›)
      | exact .inr (.inl (ih ‹_›))
      | exact .inr (.inr (ih ‹_›))
      | exact ih ‹_›

/-- A reading supported locals-wise exactly when its stored term's free locals are. -/
theorem Spec.ExprReads.localSupport {W : World} {t : term.Terms} {environment locals} {allowed : List Nat}
    (nodes : ∀ (e : Std.U32) n, (Spec.arenaData t.scope.nodes)[e.val]? = some n → W.node e = some n)
    (types : ∀ (raw : Std.U32) type, raw.val ∈ allowed → locals raw = some type → LocalSupport allowed type) :
    ∀ {e x}, Spec.ExprReads t environment locals e x → (∀ j, FreeMentions W e j → j ∈ allowed) →
      LocalSupport allowed x := by
  intro e x reading free
  induction reading with
  | free node local_ =>
    have member := free _ (.free (nodes _ _ node))
    exact ⟨member, types _ _ member local_⟩
  | app node _ _ ihf iha =>
    exact ⟨ihf fun j h => free j (.appF (nodes _ _ node) h), iha fun j h => free j (.appA (nodes _ _ node) h)⟩
  | lam node _ _ ihd ihb =>
    exact ⟨ihd fun j h => free j (.lamD (nodes _ _ node) h), ihb fun j h => free j (.lamB (nodes _ _ node) h)⟩
  | pi node _ _ ihd ihb =>
    exact ⟨ihd fun j h => free j (.piD (nodes _ _ node) h), ihb fun j h => free j (.piB (nodes _ _ node) h)⟩
  | letE node _ _ _ iht ihv ihb =>
    exact ⟨iht fun j h => free j (.letT (nodes _ _ node) h), ihv fun j h => free j (.letV (nodes _ _ node) h),
      ihb fun j h => free j (.letB (nodes _ _ node) h)⟩
  | proj node _ _ ih => exact ih fun j h => free j (.proj (nodes _ _ node) h)
  | _ => trivial

section Readback

variable {W : World} {t : term.Terms} {environment : env.Environment} {locals : U32 → Option ConLeche.Expr}
  {allowed : List Nat}

mutual

/-- **Read-back reaches only reached locals**: the read-back of a code reaching only locals in `allowed` is supported in `allowed`, when the locals' annotation types are. -/
theorem CodeReadback.localSupport (frozen : DeclarationsFrozen W)
    (nodes : ∀ (e : Std.U32) n, (Spec.arenaData t.scope.nodes)[e.val]? = some n → W.node e = some n)
    (types : ∀ (raw : Std.U32) type, raw.val ∈ allowed → locals raw = some type → LocalSupport allowed type) :
    ∀ {Δ v x}, CodeReadback W t environment locals Δ v x → FrameLocIn W (· ∈ allowed) Δ →
      LocIn W (· ∈ allowed) v → LocalSupport allowed x
  | _, _, _, .neutral hh hs, frame, v =>
    SpineReadback.localSupport frozen nodes types hs frame (HeadReadback.localSupport types hh v)
      (locIn_neutral_elims v)
  | _, _, _, .sort _, _, _ => trivial
  | _, _, _, .nat, _, _ => trivial
  | _, _, _, .str read, _, v => Spec.ExprReads.localSupport nodes types read fun j h => v j (.strTerm h)
  | _, _, _, .lam hdom hA happ hB, frame, v => by
    have vD := Derives.locIn hdom frozen _ frame v
    have vR := Derives.locIn happ frozen _ frame v (locIn_rigidVar vD)
    exact ⟨CodeReadback.localSupport frozen nodes types hA frame vD,
      CodeReadback.localSupport frozen nodes types hB frame vR⟩
  | _, _, _, .pi hdom hA hinst hB, frame, v => by
    have vD := Derives.locIn hdom frozen _ frame v
    have vR := Derives.locIn hinst frozen _ frame v (locIn_rigidVar vD)
    exact ⟨CodeReadback.localSupport frozen nodes types hA frame vD,
      CodeReadback.localSupport frozen nodes types hB frame vR⟩
  | _, _, _, .lamType hdom hA hinst hB, frame, v => by
    have vD := Derives.locIn hdom frozen _ frame v
    have vR := Derives.locIn hinst frozen _ frame v (locIn_rigidVar vD)
    exact ⟨CodeReadback.localSupport frozen nodes types hA frame vD,
      CodeReadback.localSupport frozen nodes types hB frame vR⟩

theorem HeadReadback.localSupport
    (types : ∀ (raw : Std.U32) type, raw.val ∈ allowed → locals raw = some type → LocalSupport allowed type) :
    ∀ {Δ head es x}, HeadReadback W t environment locals Δ head x → LocIn W (· ∈ allowed) (.neutral head es) →
      LocalSupport allowed x
  | _, _, _, _, .rigid _, _ => trivial
  | _, _, _, _, .local raw type, v => by
    have member := v _ .head
    exact ⟨member, types _ _ (by rw [raw]; exact member) type⟩
  | _, _, _, _, .constant _ _, _ => trivial

theorem SpineReadback.localSupport (frozen : DeclarationsFrozen W)
    (nodes : ∀ (e : Std.U32) n, (Spec.arenaData t.scope.nodes)[e.val]? = some n → W.node e = some n)
    (types : ∀ (raw : Std.U32) type, raw.val ∈ allowed → locals raw = some type → LocalSupport allowed type) :
    ∀ {Δ head spine x}, SpineReadback W t environment locals Δ head spine x → FrameLocIn W (· ∈ allowed) Δ →
      LocalSupport allowed head → ElimsLocIn W (· ∈ allowed) spine → LocalSupport allowed x
  | _, _, _, _, .nil, _, head, _ => head
  | _, _, _, _, .app hA rest, frame, head, elims => by
    obtain ⟨va, vrest⟩ := elimsLocIn_cons_app elims
    exact SpineReadback.localSupport frozen nodes types rest frame
      ⟨head, CodeReadback.localSupport frozen nodes types hA frame va⟩ vrest
  | _, _, _, _, .proj _ rest, frame, head, elims =>
    SpineReadback.localSupport frozen nodes types rest frame head (elimsLocIn_cons_proj elims)

end

end Readback

end Kernel.Proof.Nbe
