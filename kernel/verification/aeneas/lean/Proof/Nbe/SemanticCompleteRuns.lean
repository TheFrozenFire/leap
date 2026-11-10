import Proof.Nbe.SemanticComplete
import Proof.Nbe.Sized

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! # Supplied derivations preserve capture completeness

From well-scoped inputs every supplied derivation produces capture-complete
codes, and every value it produces (evaluation, application, projection,
reduction and iota results) is not a λ type (`DerivesS.complete`,
`ValComplete`). Its inputs are well-scoped when the environment
of an evaluated or inferred term has the cells the term mentions, complete
(`EnvComplete`), its input codes are complete, and the frame's local types are
complete with closed let values (`FrameComplete`). The world's definition
values, declaration types and recursor rule right-hand sides mention no index
(`WorldComplete`): they are evaluated under environments without cells. Raw
`DerivesS` is unchanged; completeness is carried by the codes. -/

/-- A term mentions no de Bruijn index. -/
def TermClosed (W : World) (t : Std.U32) : Prop := ∀ i, ¬ Mentions W t i

/-- A complete value: complete, and not a λ type. -/
def ValComplete (W : World) (v : CVal) : Prop := CVal.Complete W v ∧ ¬ v.IsLamType

/-- The spine arguments are complete values. -/
def ElimsComplete (W : World) (es : List CElim) : Prop := ∀ a, CElim.app a ∈ es → ValComplete W a

/-- The environment has the cells `m` selects, complete values. -/
def EnvComplete (W : World) (m : Nat → Prop) (σ : CEnv) : Prop :=
  (∀ i, m i → (σ.cell i).isSome) ∧ ∀ i a, m i → σ.cell i = some a → ValComplete W a

/-- The frame's local types are complete and not λ types, and its let values
closed. -/
def FrameComplete (W : World) (Δ : Ctx) : Prop :=
  ∀ i l, Δ.locals i = some l → ValComplete W l.ty ∧ ∀ t, l.value = some t → TermClosed W t

/-- The world's stored declaration terms evaluated under cell-free
environments mention no index. -/
structure WorldComplete (W : World) : Prop where
  value : ∀ n d value hints, W.decl n = some d → d.kind = .Definition value hints → TermClosed W value
  ty : ∀ n d, W.decl n = some d → TermClosed W d.ty
  rhs : ∀ n d np ni nm nmin rules k induct rule, W.decl n = some d →
    d.kind = .Recursor np ni nm nmin rules k induct → rule ∈ rules.val → TermClosed W rule.rhs

/-- What a judgment produces is complete when its inputs are, and a value it
produces is not a λ type. -/
def Form.CompleteOut (W : World) : Form → Prop
  | .eval σ e v => EnvComplete W (Mentions W e) σ → ValComplete W v
  | .apply f a r => ValComplete W f → ValComplete W a → ValComplete W r
  | .applyElims f es r => ValComplete W f → ElimsComplete W es → ValComplete W r
  | .project s _ _ r => ValComplete W s → ValComplete W r
  | .strList _ _ r => ValComplete W r
  | .strCtor _ r => ValComplete W r
  | .stringType _ _ τ => ValComplete W τ
  | .whnf v r => CVal.Complete W v → CVal.Complete W r ∧ (¬ v.IsLamType → ¬ r.IsLamType)
  | .step v r => CVal.Complete W v → ValComplete W r
  | .iotaK _ _ _ m m' => ValComplete W m → ValComplete W m'
  | .iotaEta _ m m' => ValComplete W m → ValComplete W m'
  | .iotaLit m m' => ValComplete W m → ValComplete W m'
  | .kCtor _ _ m c => ValComplete W m → ValComplete W c
  | .structEta _ m r => ValComplete W m → ValComplete W r
  | .etaFields m _ _ _ acc r => ValComplete W m → ValComplete W acc → ValComplete W r
  | .instMany T args R => CVal.Complete W T → (∀ a ∈ args, ValComplete W a) → CVal.Complete W R
  | .majorPremise _ _ pre D => (∀ a ∈ pre, ValComplete W a) → CVal.Complete W D
  | .dom v D => CVal.Complete W v → ValComplete W D
  | .constType _ _ T => ValComplete W T
  | .headTy _ h τ => CVal.Complete W (.neutral h []) → ValComplete W τ
  | .infer _ σ e τ => EnvComplete W (Mentions W e) σ → CVal.Complete W τ
  | .vtype _ v τ => CVal.Complete W v → CVal.Complete W τ
  | .inst p a τ => CVal.Complete W p → ValComplete W a → CVal.Complete W τ ∧ (¬ p.IsLamType → ¬ τ.IsLamType)
  | .spine _ c T es τ => ValComplete W c → ValComplete W T → ElimsComplete W es → ValComplete W τ
  | .projType _ s st _ _ τ => ValComplete W s → CVal.Complete W st → ValComplete W τ
  | .projFields s _ _ _ _ T R => ValComplete W s → CVal.Complete W T → CVal.Complete W R
  | _ => True

section Lemmas

variable {W : World}

theorem CVal.Complete.neutral_inv {h : CHead} {es : List CElim} (hc : CVal.Complete W (.neutral h es)) :
    CVal.Complete W (.neutral h []) ∧ ElimsComplete W es := by
  cases hc with
  | rigid hty hl hes hnl => exact ⟨.rigid hty hl (by simp) (by simp), fun a ha => ⟨hes a ha, hnl a ha⟩⟩
  | loc hty hl hv hes hnl => exact ⟨.loc hty hl hv (by simp) (by simp), fun a ha => ⟨hes a ha, hnl a ha⟩⟩
  | const hes hnl => exact ⟨.const (by simp) (by simp), fun a ha => ⟨hes a ha, hnl a ha⟩⟩

theorem CVal.Complete.of_neutral {h : CHead} {es : List CElim} (hh : CVal.Complete W (.neutral h []))
    (hes : ElimsComplete W es) : CVal.Complete W (.neutral h es) := by
  cases hh with
  | rigid hty hl _ _ => exact .rigid hty hl (fun a ha => (hes a ha).1) fun a ha => (hes a ha).2
  | loc hty hl hv _ _ => exact .loc hty hl hv (fun a ha => (hes a ha).1) fun a ha => (hes a ha).2
  | const _ _ => exact .const (fun a ha => (hes a ha).1) fun a ha => (hes a ha).2

/-- A variant is a λ type exactly when the code is. -/
theorem TagVariant.isLamType_iff {fits} {c c' : CVal} (h : TagVariant fits c c') :
    c.IsLamType ↔ c'.IsLamType := by
  cases h <;> exact Iff.rfl

/-- **Tag variants of complete codes are complete**: variation keeps the
shape, the captured cells and the head types. -/
theorem CVal.Complete.tagVariant {c : CVal} (h : CVal.Complete W c) :
    ∀ {c'}, TagVariant W.ClassFits c c' → CVal.Complete W c' := by
  induction h with
  | rigid hty hl _ hnl _ ihes =>
    intro c' hv
    obtain ⟨_, _, rfl, hh, hs⟩ := hv.neutral_inv
    obtain rfl := hh.rigid_inv
    refine .rigid hty hl (fun a' ha' => ?_) (fun a' ha' => ?_) <;> obtain ⟨a, ha, hva⟩ := hs.app_rev a' ha'
    · exact ihes a ha hva
    · exact (TagVariant.isLamType_iff hva).not.mp (hnl a ha)
  | loc hty hl hval _ hnl _ ihes =>
    intro c' hv
    obtain ⟨_, _, rfl, hh, hs⟩ := hv.neutral_inv
    obtain rfl := hh.loc_inv
    refine .loc hty hl hval (fun a' ha' => ?_) (fun a' ha' => ?_) <;> obtain ⟨a, ha, hva⟩ := hs.app_rev a' ha'
    · exact ihes a ha hva
    · exact (TagVariant.isLamType_iff hva).not.mp (hnl a ha)
  | const _ hnl ihes =>
    intro c' hv
    obtain ⟨_, _, rfl, hh, hs⟩ := hv.neutral_inv
    obtain ⟨_, rfl, -, -⟩ := hh.const_inv
    refine .const (fun a' ha' => ?_) (fun a' ha' => ?_) <;> obtain ⟨a, ha, hva⟩ := hs.app_rev a' ha'
    · exact ihes a ha hva
    · exact (TagVariant.isLamType_iff hva).not.mp (hnl a ha)
  | lam hs _ hnl ihc =>
    intro c' hv
    cases hv with
    | lam hσ =>
      refine .lam (fun i hi => CEnv.TagVariant.cell_isSome hσ (hs i hi)) (fun i a' hi ha' => ?_) (fun i a' hi ha' => ?_) <;>
        obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      · exact ihc i a hi ha hva
      · exact (TagVariant.isLamType_iff hva).not.mp (hnl i a hi ha)
  | pi hs _ hnl ihc =>
    intro c' hv
    cases hv with
    | pi hσ =>
      refine .pi (fun i hi => CEnv.TagVariant.cell_isSome hσ (hs i hi)) (fun i a' hi ha' => ?_) (fun i a' hi ha' => ?_) <;>
        obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      · exact ihc i a hi ha hva
      · exact (TagVariant.isLamType_iff hva).not.mp (hnl i a hi ha)
  | lamType _ hdl hs _ hnl ihd ihc =>
    intro c' hv
    cases hv with
    | lamType hd hσ =>
      refine .lamType (ihd hd) ((TagVariant.isLamType_iff hd).not.mp hdl) (fun i hi => CEnv.TagVariant.cell_isSome hσ (hs i hi))
        (fun i a' hi ha' => ?_) (fun i a' hi ha' => ?_) <;> obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      · exact ihc i a hi ha hva
      · exact (TagVariant.isLamType_iff hva).not.mp (hnl i a hi ha)
  | sort => intro c' hv; rw [hv.sort_inv]; exact .sort
  | nat => intro c' hv; rw [hv.nat_inv]; exact .nat
  | str => intro c' hv; rw [hv.str_inv]; exact .str
  | unused => intro c' hv; cases hv; exact .unused

/-- A complete neutral code is a complete value. -/
theorem CVal.Complete.val_neutral {h : CHead} {es : List CElim} (hc : CVal.Complete W (.neutral h es)) :
    ValComplete W (.neutral h es) := ⟨hc, fun h => h⟩

theorem ValComplete.snoc {c : CVal} {e : CElim} (hc : ValComplete W c)
    (he : ∀ a, e = .app a → ValComplete W a) : ValComplete W (c.snoc e) := by
  cases c with
  | neutral h es =>
    obtain ⟨hh, hes⟩ := hc.1.neutral_inv
    refine CVal.Complete.val_neutral (.of_neutral hh fun a ha => ?_)
    rcases List.mem_append.mp ha with ha | ha
    · exact hes a ha
    · exact he a (List.mem_singleton.mp ha).symm
  | _ => exact hc

theorem CVal.Complete.snoc {c : CVal} {e : CElim} (hc : CVal.Complete W c)
    (he : ∀ a, e = .app a → ValComplete W a) : CVal.Complete W (c.snoc e) := by
  cases c with
  | neutral h es =>
    obtain ⟨hh, hes⟩ := hc.neutral_inv
    refine .of_neutral hh fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact hes a ha
    · exact he a (List.mem_singleton.mp ha).symm
  | _ => exact hc

theorem ElimsComplete.tail {e : CElim} {es : List CElim} (h : ElimsComplete W (e :: es)) :
    ElimsComplete W es := fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem ElimsComplete.head {a : CVal} {es : List CElim} (h : ElimsComplete W (.app a :: es)) :
    ValComplete W a := h a List.mem_cons_self

theorem ElimsComplete.appElims {args : List CVal} (h : ∀ a ∈ args, ValComplete W a) :
    ElimsComplete W (appElims args) := fun a ha => by
  simp only [Kernel.Proof.Nbe.appElims, List.mem_map, CElim.app.injEq] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact h b hb

theorem ElimsComplete.appArgs : ∀ {es : List CElim} {args : List CVal}, appArgs es = some args →
    ElimsComplete W es → ∀ a ∈ args, ValComplete W a
  | [], args, h, _ => by simp [Kernel.Proof.Nbe.appArgs] at h; subst h; simp
  | .app b :: es, args, h, hes => by
    simp only [Kernel.Proof.Nbe.appArgs, Option.map_eq_some_iff] at h
    obtain ⟨rest, hr, rfl⟩ := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hes.head
    · exact ElimsComplete.appArgs hr hes.tail a ha
  | .proj .. :: _, _, h, _ => by simp [Kernel.Proof.Nbe.appArgs] at h

theorem ElimsComplete.leading : ∀ {es : List CElim}, ElimsComplete W es →
    (∀ a ∈ (leadingArgs es).1, ValComplete W a) ∧ ElimsComplete W (leadingArgs es).2
  | [], _ => ⟨by simp [leadingArgs], by simp [leadingArgs, ElimsComplete]⟩
  | .app b :: es, hes => by
    obtain ⟨h₁, h₂⟩ := ElimsComplete.leading hes.tail
    refine ⟨fun a ha => ?_, by simpa [leadingArgs] using h₂⟩
    simp only [leadingArgs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hes.head
    · exact h₁ a ha
  | .proj .. :: es, hes => ⟨by simp [leadingArgs], by simpa [leadingArgs] using hes⟩

theorem EnvComplete.mono {m m' : Nat → Prop} {σ : CEnv} (h : EnvComplete W m σ) (hm : ∀ i, m' i → m i) :
    EnvComplete W m' σ :=
  ⟨fun i hi => h.1 i (hm i hi), fun i a hi ha => h.2 i a (hm i hi) ha⟩

theorem EnvComplete.push {m : Nat → Prop} {σ : CEnv} {a : CVal} (h : EnvComplete W (fun i => m (i + 1)) σ)
    (ha : ValComplete W a) : EnvComplete W m (σ.push a) := by
  refine ⟨fun i hi => ?_, fun i c hi hc => ?_⟩
  · cases i with
    | zero => simp
    | succ i => simpa using h.1 i hi
  · cases i with
    | zero => simp only [CEnv.cell_push_zero, Option.some.injEq] at hc; subst hc; exact ha
    | succ i => exact h.2 i c hi (by simpa using hc)

theorem EnvComplete.closed {t : Std.U32} {σ : CEnv} (h : TermClosed W t) : EnvComplete W (Mentions W t) σ :=
  ⟨fun i hi => (h i hi).elim, fun i _ hi => (h i hi).elim⟩

theorem CVal.Complete.lam_env {d b : Std.U32} {σ : CEnv} (h : CVal.Complete W (.lam d σ b)) :
    EnvComplete W (ClosureMentions W d b) σ := by
  cases h with
  | lam hs hc hl => exact ⟨hs, fun i a hi ha => ⟨hc i a hi ha, hl i a hi ha⟩⟩

theorem CVal.Complete.pi_env {d b : Std.U32} {σ : CEnv} (h : CVal.Complete W (.pi d σ b)) :
    EnvComplete W (ClosureMentions W d b) σ := by
  cases h with
  | pi hs hc hl => exact ⟨hs, fun i a hi ha => ⟨hc i a hi ha, hl i a hi ha⟩⟩

theorem CVal.Complete.lamType_inv {d : CVal} {σ : CEnv} {b : Std.U32} (h : CVal.Complete W (.lamType d σ b)) :
    ValComplete W d ∧ EnvComplete W (fun i => Mentions W b (i + 1)) σ := by
  cases h with
  | lamType hd hdl hs hc hl => exact ⟨⟨hd, hdl⟩, hs, fun i a hi ha => ⟨hc i a hi ha, hl i a hi ha⟩⟩

theorem EnvComplete.agree {e : Std.U32} {σ σ' : CEnv} {m : Nat → Prop} (h : EnvComplete W (Mentions W e) σ)
    (hag : Agree W e σ σ') (hm : ∀ i, m i → Mentions W e i) : EnvComplete W m σ' :=
  ⟨fun i hi => by rw [← hag.2 i (hm i hi)]; exact h.1 i (hm i hi),
   fun i a hi ha => h.2 i a (hm i hi) (by rw [hag.2 i (hm i hi)]; exact ha)⟩

theorem CVal.Complete.lam_of {e d b : Std.U32} {σ σ' : CEnv} (hn : W.node e = some (.Lam d b))
    (hag : Agree W e σ σ') (h : EnvComplete W (Mentions W e) σ) : ValComplete W (.lam d σ' b) :=
  have h' := h.agree hag fun i hi => hi.elim (fun h => .lamD hn h) (fun h => .lamB hn h)
  ⟨.lam h'.1 (fun i a hi ha => (h'.2 i a hi ha).1) (fun i a hi ha => (h'.2 i a hi ha).2), fun h => h⟩

theorem CVal.Complete.pi_of {e d b : Std.U32} {σ σ' : CEnv} (hn : W.node e = some (.Pi d b))
    (hag : Agree W e σ σ') (h : EnvComplete W (Mentions W e) σ) : ValComplete W (.pi d σ' b) :=
  have h' := h.agree hag fun i hi => hi.elim (fun h => .piD hn h) (fun h => .piB hn h)
  ⟨.pi h'.1 (fun i a hi ha => (h'.2 i a hi ha).1) (fun i a hi ha => (h'.2 i a hi ha).2), fun h => h⟩

theorem CVal.Complete.lamType_of {e dom body : Std.U32} {σ σ' : CEnv} {d : CVal}
    (hn : W.node e = some (.Lam dom body)) (hag : Agree W e σ σ') (h : EnvComplete W (Mentions W e) σ)
    (hd : ValComplete W d) : CVal.Complete W (.lamType d σ' body) :=
  have h' := h.agree hag fun i hi => .lamB hn hi
  .lamType hd.1 hd.2 h'.1 (fun i a hi ha => (h'.2 i a hi ha).1) (fun i a hi ha => (h'.2 i a hi ha).2)

theorem CVal.Complete.lamType_of_lam {d b : Std.U32} {σ : CEnv} {D : CVal} (h : CVal.Complete W (.lam d σ b))
    (hD : ValComplete W D) : CVal.Complete W (.lamType D σ b) :=
  have h' := h.lam_env.mono fun _ hi => Or.inr hi
  .lamType hD.1 hD.2 h'.1 (fun i a hi ha => (h'.2 i a hi ha).1) (fun i a hi ha => (h'.2 i a hi ha).2)

theorem ValComplete.named {n : Std.U32} {us : List Lvl} {v : CVal} (h : W.Named n us v) : ValComplete W v := by
  obtain ⟨c, -, rfl⟩ := h
  exact ⟨.const (by simp) (by simp), fun h => h⟩

theorem ValComplete.nat {k : Nat} : ValComplete W (.nat k) := ⟨.nat, fun h => h⟩

theorem ValComplete.natCtor {k : Nat} {c : CVal} (h : NatCtor W k c) : ValComplete W c := by
  cases k with
  | zero => obtain ⟨z, -, hz⟩ := h; exact .named hz
  | succ k =>
    obtain ⟨s, cl, -, -, rfl⟩ := h
    exact ⟨.const (fun a ha => by simp at ha; subst ha; exact .nat) (fun a ha => by simp at ha; subst ha; exact fun h => h),
      fun h => h⟩

theorem ValComplete.native {op : nbe.NatOp} {x y : Nat} {r : CVal} (h : NativeResult W op x y r) :
    ValComplete W r := by
  cases op <;> simp only [NativeResult] at h
  case ShiftLeft => rcases h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> exact .nat
  all_goals first
    | (subst h; exact .nat)
    | (obtain ⟨-, rfl⟩ := h; exact .nat)
    | (obtain ⟨k, -, hk⟩ := h; exact .named hk)

theorem ValComplete.local {Δ : Ctx} {i : Nat} {l : LocalCode} (hΔ : FrameComplete W Δ)
    (hl : Δ.locals i = some l) : ValComplete W (l.code i) :=
  ⟨.loc (hΔ i l hl).1.1 (hΔ i l hl).1.2 (fun t ht => (hΔ i l hl).2 t ht) (by simp) (by simp), fun h => h⟩

theorem CVal.Complete.loc_value {lid i : Nat} {ty : CVal} {value : Std.U32} {es : List CElim}
    (h : CVal.Complete W (.neutral (.loc lid i ty (some value)) es)) : TermClosed W value := by
  cases h with
  | loc _ _ hv _ _ => exact hv value rfl

theorem CVal.Complete.head_ty {h : CHead} {ty : CVal} (hh : CVal.Complete W (.neutral h []))
    (hty : (∃ k, h = .rigid k ty) ∨ ∃ id i v, h = .loc id i ty v) : CVal.Complete W ty := by
  rcases hty with ⟨k, rfl⟩ | ⟨id, i, v, rfl⟩
  · cases hh with | rigid hty _ _ _ => exact hty
  · cases hh with | loc hty _ _ _ _ => exact hty

end Lemmas

/-- **Supplied derivations preserve capture completeness** from well-scoped
inputs, in a complete frame of a world whose stored declaration terms are
closed; the values they produce are not λ types. -/
theorem DerivesS.complete {W : World} (hW : WorldComplete W) {Δ f s} (h : DerivesS W Δ f s) :
    FrameComplete W Δ → f.CompleteOut W := by
  induction h with
  | bound h0 h1 => intro _ henv; exact henv.2 _ _ (.bound h0) h1
  | free h0 h1 => intro hΔ _; exact .local hΔ h1
  | sort h0 h1 h2 => intro _ _; subst h2; exact ⟨.sort, fun h => h⟩
  | const h0 h1 h2 h3 => intro _ _; subst h3; exact ⟨.const (by simp) (by simp), fun h => h⟩
  | nat h0 h1 => intro _ _; exact .nat
  | str h0 => intro _ _; exact ⟨.str, fun h => h⟩
  | lam h0 h1 => intro _ henv; exact CVal.Complete.lam_of h0 h1 henv
  | pi h0 h1 => intro _ henv; exact CVal.Complete.pi_of h0 h1 henv
  | app h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro hΔ henv
    exact ih3 hΔ (ih1 hΔ (henv.mono fun _ hi => .appF h0 hi)) (ih2 hΔ (henv.mono fun _ hi => .appA h0 hi))
  | letE h0 h1 h2 ih1 ih2 =>
    intro hΔ henv
    exact ih2 hΔ (.push (henv.mono fun _ hi => .letB h0 hi) (ih1 hΔ (henv.mono fun _ hi => .letV h0 hi)))
  | proj h0 h1 h2 ih1 ih2 => intro hΔ henv; exact ih2 hΔ (ih1 hΔ (henv.mono fun _ hi => .proj h0 hi))
  | beta h0 ih0 =>
    intro hΔ hf ha
    exact ih0 hΔ (.push (hf.1.lam_env.mono fun _ hi => Or.inr hi) ha)
  | succLit h0 => intro _ _ _; exact .nat
  | neutralApp h0 =>
    intro _ hf ha
    exact hf.snoc (e := .app _) fun a he => by cases he; exact ha
  | elimsNil => intro _ hf _; exact hf
  | elimsApp h0 h1 ih0 ih1 => intro hΔ hf hes; exact ih1 hΔ (ih0 hΔ hf hes.head) hes.tail
  | elimsProjRed h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro hΔ hf hes
    have h₁ := ih1 hΔ hf.1
    exact ih3 hΔ (ih2 hΔ ⟨h₁.1, h₁.2 hf.2⟩) hes.tail
  | elimsProj h0 h1 h2 ih1 ih2 => intro hΔ hf hes; exact ih2 hΔ (ih1 hΔ hf) hes.tail
  | ctorProj h0 h1 h2 h3 => intro _ hs; exact hs.1.neutral_inv.2 _ (List.mem_of_getElem? h3)
  | neutralProj h0 => intro _ hs; exact hs.snoc (e := .proj _ _) fun a he => by cases he
  | strProj h0 h1 h2 ih0 ih1 ih2 =>
    intro hΔ _
    have hc := ih0 hΔ
    have h₁ := ih1 hΔ hc.1
    exact ih2 hΔ ⟨h₁.1, h₁.2 hc.2⟩
  | strNil h0 h1 h2 h3 h4 h5 h6 h7 h8 ih7 ih8 => intro hΔ; exact ih7 hΔ (.named h6) (.named h5)
  | strCons h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih0 ih7 ih8 ih9 ih10 ih11 =>
    intro hΔ
    exact ih10 hΔ (ih9 hΔ (ih7 hΔ (.named h5) (.named h4)) (ih8 hΔ (.named h6) .nat)) (ih0 hΔ)
  | strCtor h0 h1 h2 h3 h4 ih1 ih4 => intro hΔ; exact ih4 hΔ (.named h3) (ih1 hΔ)
  | stringIO h0 h1 => intro _; exact ValComplete.named h1
  | stringFull h0 h1 h2 h3 h4 h5 h6 h7 h8 h8' h9 ih3 ih6 ih7 ih8 ih8' => intro _; exact ValComplete.named h1
  | whnfRefl => intro _ hv; exact ⟨hv, id⟩
  | whnfStep h0 h1 ih0 ih1 =>
    intro hΔ hv
    have h₀ := ih0 hΔ hv
    exact ⟨(ih1 hΔ h₀.1).1, fun _ => (ih1 hΔ h₀.1).2 h₀.2⟩
  | stepLocal h0 h1 ih0 ih1 =>
    intro hΔ hv
    exact ih1 hΔ (ih0 hΔ (.closed hv.loc_value)) hv.neutral_inv.2
  | stepNative h0 h1 h2 h3 h4 h5 ih3 ih4 => intro _ _; exact .native h5
  | stepDelta h0 h1 h2 h3 h4 h5 ih4 ih5 =>
    intro hΔ hv
    exact ih5 hΔ (ih4 hΔ (.closed (hW.value _ _ _ _ h0 h1))) hv.neutral_inv.2
  | stepIota h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 ih4 ih5 ih6 ih7 ih14 ih15 ih16 ih17 =>
    intro hΔ hv
    obtain ⟨hlead, hrest⟩ := hv.neutral_inv.2.leading
    have hm0 := hlead _ (List.mem_of_getElem? h3)
    have hm2 := ih5 hΔ (ih4 hΔ hm0)
    have hm3 := ih6 hΔ hm2.1
    have hc := ih7 hΔ ⟨hm3.1, hm3.2 hm2.2⟩
    have hcargs := ElimsComplete.appArgs h8 hc.1.neutral_inv.2
    have hrhs := ih15 hΔ (.closed (hW.rhs _ _ _ _ _ _ _ _ _ _ h0 h1 (List.mem_of_find?_eq_some h9)))
    refine ih17 hΔ (ih16 hΔ hrhs (.appElims fun a ha => ?_)) hrest
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact hlead a (List.mem_of_mem_take ha)
    · exact hcargs a (List.mem_of_mem_drop ha)
    · exact hlead a (List.mem_of_mem_drop ha)
  | stepQuot h0 h1 h2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih6 ih7 ih8 =>
    intro hΔ hv
    obtain ⟨hlead, hrest⟩ := hv.neutral_inv.2.leading
    have hq := (ih3 hΔ (hlead _ (List.mem_of_getElem? h2)).1).1
    exact ih8 hΔ (ih7 hΔ (ih6 hΔ (hlead _ (List.mem_of_getElem? h5))
      (hq.neutral_inv.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (.appElims fun a ha => hlead a (List.mem_of_mem_drop ha))) hrest
  | iotaPlain => intro _ hm; exact hm
  | iotaKLike h0 ih0 => intro hΔ hm; exact ih0 hΔ hm
  | etaSame => intro _ hm; exact hm
  | etaExpand h0 h1 ih1 => intro hΔ hm; exact ih1 hΔ hm
  | litSame => intro _ hm; exact hm
  | litNat h0 => intro _ _; exact .natCtor h0
  | litStr h0 h1 ih0 ih1 =>
    intro hΔ _
    have hc := ih0 hΔ
    have h₁ := ih1 hΔ hc.1
    exact ⟨h₁.1, h₁.2 hc.2⟩
  | kCtor h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h11' ih0 ih1 ih9 ih10 ih11 ih11' =>
    intro hΔ hm
    have ht := (ih1 hΔ (ih0 hΔ hm.1)).1
    exact ih9 hΔ (.named h8) (.appElims fun a ha =>
      ElimsComplete.appArgs h3 ht.neutral_inv.2 a (List.mem_of_mem_take ha))
  | structEta h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih2 ih3 ih5 ih13 ih14 =>
    intro hΔ hm
    have ht := (ih3 hΔ (ih2 hΔ hm.1)).1
    exact ih14 hΔ hm (ih13 hΔ (.named h12) (.appElims fun a ha =>
      ElimsComplete.appArgs h4 ht.neutral_inv.2 a (List.mem_of_mem_take ha)))
  | etaFieldsDone => intro _ _ hacc; exact hacc
  | etaFieldsNext h0 h1 h2 h3 ih1 ih2 ih3 => intro hΔ hm hacc; exact ih3 hΔ hm (ih2 hΔ hacc (ih1 hΔ hm))
  | instNil => intro _ hT _; exact hT
  | instCons h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro hΔ hT hargs
    exact ih3 hΔ (ih2 hΔ (ih0 hΔ hT).1 (hargs _ List.mem_cons_self)).1
      fun b hb => hargs b (List.mem_cons_of_mem _ hb)
  | majorPremise h0 h1 h2 h3 h4 ih0 ih1 ih2 ih4 =>
    intro hΔ hpre; exact (ih4 hΔ (ih2 hΔ (ih1 hΔ (ih0 hΔ).1 hpre)).1).1
  | domLam h0 ih0 => intro hΔ hl; exact ih0 hΔ (hl.lam_env.mono fun _ hi => Or.inl hi)
  | domPi h0 ih0 => intro hΔ hl; exact ih0 hΔ (hl.pi_env.mono fun _ hi => Or.inl hi)
  | domLamType => intro _ hl; exact hl.lamType_inv.1
  | constType h0 h1 h2 ih2 => intro hΔ; exact ih2 hΔ (.closed (hW.ty _ _ h0))
  | headRigid => intro _ hh; cases hh with | rigid hty hl _ _ => exact ⟨hty, hl⟩
  | headLoc => intro _ hh; cases hh with | loc hty hl _ _ _ => exact ⟨hty, hl⟩
  | headConst h0 h1 h2 h3 ih3 => intro hΔ _; exact ih3 hΔ
  | inferBound h0 h1 h2 ih2 => intro hΔ henv; exact ih2 hΔ (henv.2 _ _ (.bound h0) h1).1
  | inferFree h0 h1 h2 ih2 => intro hΔ _; exact ih2 hΔ (ValComplete.local hΔ h1).1
  | inferSort h0 h1 h2 h3 => intro _ _; subst h3; exact .sort
  | inferConst h0 h1 h2 ih2 => intro hΔ _; exact (ih2 hΔ (.const (by simp) (by simp))).1
  | inferNat h0 h1 h2 => intro _ _; exact (ValComplete.named h2).1
  | inferStr h0 h1 ih1 => intro hΔ _; exact (ih1 hΔ).1
  | appIOUses h0 h1 h2 h3 h4 h5 h6 ih1 ih2 ih5 ih6 =>
    intro hΔ henv
    exact (ih6 hΔ (ih2 hΔ (ih1 hΔ (henv.mono fun _ hi => .appF h0 hi))).1 (ih5 hΔ (henv.mono fun _ hi => .appA h0 hi))).1
  | appIOAvoids h0 h1 h2 h3 h4 h5 ih1 ih2 ih5 =>
    intro hΔ henv
    exact (ih5 hΔ (ih2 hΔ (ih1 hΔ (henv.mono fun _ hi => .appF h0 hi))).1 ⟨.unused, fun h => h⟩).1
  | appFullUses h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih1 ih2 ih4 ih5 ih6 ih7 ih9 ih10 =>
    intro hΔ henv
    exact (ih10 hΔ (ih2 hΔ (ih1 hΔ (henv.mono fun _ hi => .appF h0 hi))).1 (ih9 hΔ (henv.mono fun _ hi => .appA h0 hi))).1
  | appFullAvoids h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ih1 ih2 ih4 ih5 ih6 ih7 ih9 =>
    intro hΔ henv
    exact (ih9 hΔ (ih2 hΔ (ih1 hΔ (henv.mono fun _ hi => .appF h0 hi))).1 ⟨.unused, fun h => h⟩).1
  | lamIO h0 h1 h2 ih1 =>
    intro hΔ henv
    exact .lamType_of h0 h2 henv (ih1 hΔ (henv.mono fun _ hi => .lamD h0 hi))
  | lamFull h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 =>
    intro hΔ henv
    exact .lamType_of h0 h7 henv (ih3 hΔ (henv.mono fun _ hi => .lamD h0 hi))
  | inferPi h0 h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih6 ih7 => intro _ _; exact .sort
  | letIO h0 h1 h2 ih1 ih2 =>
    intro hΔ henv
    exact ih2 hΔ (.push (henv.mono fun _ hi => .letB h0 hi) (ih1 hΔ (henv.mono fun _ hi => .letV h0 hi)))
  | letFull h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro hΔ henv
    exact ih8 hΔ (.push (henv.mono fun _ hi => .letB h0 hi) (ih7 hΔ (henv.mono fun _ hi => .letV h0 hi)))
  | inferProj h0 h1 h2 h3 ih1 ih2 ih3 =>
    intro hΔ henv
    exact (ih3 hΔ (ih2 hΔ (henv.mono fun _ hi => .proj h0 hi)) (ih1 hΔ (henv.mono fun _ hi => .proj h0 hi))).1
  | ioOfFull h0 ih0 => intro hΔ henv; exact ih0 hΔ henv
  | vSortIO => intro _ _; exact .sort
  | vSortFull h0 => intro _ _; exact .sort
  | vNat h0 h1 => intro _ _; exact (ValComplete.named h1).1
  | vStr h0 ih0 => intro hΔ _; exact (ih0 hΔ).1
  | vLamIO h0 ih0 => intro hΔ hl; exact hl.lamType_of_lam (ih0 hΔ hl)
  | vLamFull h0 h1 h2 h3 h4 h5 ih0 ih1 ih2 ih5 => intro hΔ hl; exact hl.lamType_of_lam (ih2 hΔ hl)
  | vPiIO h0 h1 ih1 => intro _ _; exact .sort
  | vPiFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih2 ih5 ih6 => intro _ _; exact .sort
  | vLamTypeFull h0 h1 h2 h3 h4 h5 h6 ih0 ih1 ih4 ih5 ih6 => intro _ _; exact .sort
  | vNeutral h0 h1 ih0 ih1 =>
    intro hΔ hv
    obtain ⟨hh, hes⟩ := hv.neutral_inv
    exact (ih1 hΔ hh.val_neutral (ih0 hΔ hh) hes).1
  | vtypeVariant h0 h1 ih1 => intro hΔ hc; exact ih1 hΔ (hc.tagVariant h0)
  | spineNil => intro _ _ hT _; exact hT
  | spineAppIO h0 h1 h2 h3 ih0 ih2 ih3 =>
    intro hΔ hc hT hes
    have hP := ih0 hΔ hT.1
    have hT' := ih2 hΔ hP.1 hes.head
    exact ih3 hΔ (hc.snoc fun a he => by cases he; exact hes.head) ⟨hT'.1, hT'.2 (hP.2 hT.2)⟩ hes.tail
  | spineAppFull h0 h1 h2 h3 h4 h5 h6 h7 ih0 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hΔ hc hT hes
    have hP := ih0 hΔ hT.1
    have hT' := ih6 hΔ hP.1 hes.head
    exact ih7 hΔ (hc.snoc fun a he => by cases he; exact hes.head) ⟨hT'.1, hT'.2 (hP.2 hT.2)⟩ hes.tail
  | spineProj h0 h1 ih0 ih1 =>
    intro hΔ hc hT hes
    exact ih1 hΔ (hc.snoc fun a he => by cases he) (ih0 hΔ hc hT.1) hes.tail
  | instPi h0 ih0 =>
    intro hΔ hp ha
    have h := ih0 hΔ (.push (hp.pi_env.mono fun _ hi => Or.inr hi) ha)
    exact ⟨h.1, fun _ => h.2⟩
  | instLamType h0 ih0 => intro hΔ hp ha; exact ⟨ih0 hΔ (.push hp.lamType_inv.2 ha), fun h => absurd trivial h⟩
  | projType h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih0 ih6 ih7 ih8 ih9 ih10 ih12 ih13 =>
    intro hΔ hs hst
    have hargs := ElimsComplete.appArgs h1 (ih0 hΔ hst).1.neutral_inv.2
    exact ih12 hΔ (ih10 hΔ (ih9 hΔ hs (ih8 hΔ (ih7 hΔ).1 fun a ha => hargs a (List.mem_of_mem_take ha)))).1
  | projFieldsDone => intro _ _ hT; exact hT
  | projFieldsUses h0 h1 h2 h3 h4 h5 h6 h7 h8 ih1 ih4 ih5 ih6 ih7 ih8 =>
    intro hΔ hs hT
    exact ih8 hΔ hs (ih7 hΔ (ih1 hΔ hT).1 (ih6 hΔ hs)).1
  | projFieldsAvoids h0 h1 h2 h3 h4 h5 ih1 ih4 ih5 =>
    intro hΔ hs hT
    exact ih5 hΔ hs (ih4 hΔ (ih1 hΔ hT).1 ⟨.unused, fun h => h⟩).1
  | _ => intro _; trivial

/-! ## Tag variants denote equally

A constant denotes independently of its class tag, and tag variation keeps
rigid and local heads, sorts and literals, so a complete code that is not a λ
type denotes what its tag variants denote: closures through the same terms
under cells that denote equally, spines through the same eliminations. A λ
type denotes through realizations its body's inference picks, which variation
of its captures can change; links interpret only codes that are not λ types. -/

section Variants

universe v

variable {V : Type v} [ConLeche.SetTheory V]

/-- **A tag variant of a complete code that is not a λ type has its
denotations.** -/
theorem ValDenotes.tagVariant {W : World} {R : Reading V} {Δ θ c c' X}
    (h : ValDenotes W R Δ θ c X) (hc : CVal.Complete W c) (hl : ¬ c.IsLamType)
    (hv : TagVariant W.ClassFits c c') : ValDenotes W R Δ θ c' X := by
  unfold ValDenotes at h ⊢
  suffices H : ∀ f, Sem W R f → match f with
      | .val Δ θ c X => ∀ c', CVal.Complete W c → ¬ c.IsLamType → TagVariant W.ClassFits c c' →
          Sem W R (.val Δ θ c' X)
      | _ => True from H _ h c' hc hl hv
  intro f hf
  induction hf with
  | rigid => intro c' _ _ hv; rw [hv.var_inv fun _ hh => hh.rigid_inv]; exact .rigid
  | loc => intro c' _ _ hv; rw [hv.var_inv fun _ hh => hh.loc_inv]; exact .loc
  | const hX =>
    intro c' _ _ hv
    obtain ⟨_, _, rfl, hh, hs⟩ := hv.neutral_inv
    obtain ⟨_, rfl, -, -⟩ := hh.const_inv
    obtain rfl := hs.nil_inv
    exact .const hX
  | spineApp _ _ ihf iha =>
    intro c' hc _ hv
    obtain ⟨_, _, rfl, hh, hs⟩ := hv.neutral_inv
    obtain ⟨es₁, last, rfl, hes, hlast⟩ := hs.append_inv
    obtain ⟨a', rest, rfl, ha, hrest⟩ := hlast.app_inv
    obtain rfl := hrest.nil_inv
    obtain ⟨hhc, hesc⟩ := hc.neutral_inv
    have hprefix : CVal.Complete W (.neutral _ _) :=
      hhc.of_neutral fun x hx => hesc x (List.mem_append_left _ hx)
    have harg := hesc _ (List.mem_append_right _ List.mem_cons_self)
    exact .spineApp (ihf _ hprefix (fun h => h) (.neutral hh hes)) (iha a' harg.1 harg.2 ha)
  | spineProj _ hp ihf =>
    intro c' hc _ hv
    obtain ⟨_, _, rfl, hh, hs⟩ := hv.neutral_inv
    obtain ⟨es₁, last, rfl, hes, hlast⟩ := hs.append_inv
    cases hlast with
    | proj hrest =>
      cases hrest
      obtain ⟨hhc, hesc⟩ := hc.neutral_inv
      exact .spineProj (ihf _ (hhc.of_neutral fun x hx => hesc x (List.mem_append_left _ hx)) (fun h => h)
        (.neutral hh hes)) hp
  | lam _ hD hF ihc =>
    intro c' hc _ hv
    cases hv with
    | lam hσ =>
      have hs := CEnv.TagVariant.subst_eq hσ
      refine .lam (fun i a' hm ha' => ?_) (hs ▸ hD) (fun x hx => hs ▸ hF x hx)
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      exact ihc i a hm ha a' (hc.lam_env.2 i a hm ha).1 (hc.lam_env.2 i a hm ha).2 hva
  | pi _ hD hF ihc =>
    intro c' hc _ hv
    cases hv with
    | pi hσ =>
      have hs := CEnv.TagVariant.subst_eq hσ
      refine .pi (fun i a' hm ha' => ?_) (hs ▸ hD) (fun x hx => hs ▸ hF x hx)
      obtain ⟨a, ha, hva⟩ := CEnv.TagVariant.cell_rev hσ ha'
      exact ihc i a hm ha a' (hc.pi_env.2 i a hm ha).1 (hc.pi_env.2 i a hm ha).2 hva
  | lamType => intro _ _ hl; exact absurd trivial hl
  | sort => intro c' _ _ hv; rw [hv.sort_inv]; exact .sort
  | nat hX => intro c' _ _ hv; rw [hv.nat_inv]; exact .nat hX
  | str hX => intro c' _ _ hv; rw [hv.str_inv]; exact .str hX
  | _ => trivial

end Variants

end Kernel.Proof.Nbe
