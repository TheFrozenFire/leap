import Proof.Nbe.Cache

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A declaration is retained exactly, or its empty recursor rule list is activated without changing its signature or other metadata. -/
inductive DeclarationActivation (before : DeclInfo) : DeclInfo → Prop
  | same : DeclarationActivation before before
  | rules {np ni nm minors k parent} (empty : before.kind = .Recursor np ni nm minors ⟨Slice.from [] (by simp)⟩ k parent)
      (rules : alloc.vec.Vec env.Rule) :
      DeclarationActivation before {before with kind := .Recursor np ni nm minors rules k parent}

namespace DeclarationActivation

theorem params {before after} (activation : DeclarationActivation before after) :
    after.params = before.params := by cases activation <;> rfl

theorem ty {before after} (activation : DeclarationActivation before after) :
    after.ty = before.ty := by cases activation <;> rfl

theorem safe {before after} (activation : DeclarationActivation before after) :
    after.Safe ↔ before.Safe := by cases activation <;> rfl

theorem classOf {before after} (activation : DeclarationActivation before after) :
    Nbe.classOf (some after) = Nbe.classOf (some before) := by
  cases activation with
  | same => rfl
  | rules empty rules => simp only [Nbe.classOf, empty]

/-- Any declaration that already supports a rule lookup, or has a different kind, is unchanged by activation. -/
theorem unchanged {before after} (activation : DeclarationActivation before after)
    (stable : ∀ np ni nm minors k parent,
      before.kind ≠ .Recursor np ni nm minors ⟨Slice.from [] (by simp)⟩ k parent) : after = before := by
  cases activation with
  | same => rfl
  | rules empty rules => exact False.elim (stable _ _ _ _ _ _ empty)

end DeclarationActivation

/-- A proposed rule belongs to the full declaration being checked; the active checking declaration has the same header and an empty rule list. -/
structure ProposedRecursorRule (W : World) (handle : U32) (proposed : DeclInfo) (rule : env.Rule) where
  active : DeclInfo
  declared : W.decl handle = some active
  params : proposed.params = active.params
  ty : proposed.ty = active.ty
  unsafe_ : proposed.unsafe_ = active.unsafe_
  partial_ : proposed.partial_ = active.partial_
  recursor : ∃ np ni nm minors rules k parent,
    active.kind = .Recursor np ni nm minors ⟨Slice.from [] (by simp)⟩ k parent ∧
    proposed.kind = .Recursor np ni nm minors rules k parent ∧ rule ∈ rules.val

/-- Syntax and declarations grow by appending declarations or activating empty recursor rule lists. -/
structure WorldActivates (before after : World) : Prop where
  node : ∀ e n, before.node e = some n → after.node e = some n
  level : ∀ j u, before.level j = some u → after.level j = some u
  decl : ∀ n d, before.decl n = some d →
    ∃ activated, after.decl n = some activated ∧ DeclarationActivation d activated
  known : after.known = before.known
  natOp : ∀ n, before.ClassIs n .Definition → after.natOp n = before.natOp n
  authorized : ∀ n, before.authorized n → after.authorized n

namespace WorldActivates

variable {W W' : World}

/-- Ordinary world extension is an activation with no changed declarations. -/
theorem of_extends (extension : WorldExtends W W') : WorldActivates W W' :=
  ⟨extension.node, extension.level, fun n d h => ⟨d, extension.decl n d h, .same⟩,
    extension.known, extension.natOp, extension.authorized⟩

theorem unchanged (activation : WorldActivates W W') {n d} (declared : W.decl n = some d)
    (stable : ∀ np ni nm minors k parent,
      d.kind ≠ .Recursor np ni nm minors ⟨Slice.from [] (by simp)⟩ k parent) : W'.decl n = some d := by
  obtain ⟨next, found, change⟩ := activation.decl n d declared
  rw [change.unchanged stable] at found
  exact found

theorem cls (activation : WorldActivates W W') {n d} (declared : W.decl n = some d) :
    W'.cls n = W.cls n := by
  obtain ⟨next, found, change⟩ := activation.decl n d declared
  simpa only [World.cls, declared, found] using change.classOf

theorem classFits (activation : WorldActivates W W') {n c} (fits : W.ClassFits n c) :
    W'.ClassFits n c := by
  rcases fits with fits | opaqueClass
  · cases found : W.decl n with
    | none => exact .inr (by simpa only [World.cls, found, Nbe.classOf] using fits)
    | some declaration => exact .inl (fits.trans (activation.cls found).symm)
  · exact .inr opaqueClass

theorem tagVariant (activation : WorldActivates W W') {a a'} (h : TagVariant W.ClassFits a a') :
    TagVariant W'.ClassFits a a' :=
  TagRel.mono (fun _ _ => activation.classFits) h

theorem classIs (activation : WorldActivates W W') {n c} (isClass : W.ClassIs n c) :
    W'.ClassIs n c := by
  obtain ⟨isClass, opaqueClass⟩ := isClass
  cases found : W.decl n with
  | none => exact False.elim (opaqueClass (by simpa only [World.cls, found, Nbe.classOf] using isClass.symm))
  | some declaration => exact ⟨(activation.cls found).trans isClass, opaqueClass⟩

theorem known' (activation : WorldActivates W W') {k n} (known : W.Known k n) : W'.Known k n := by
  obtain ⟨declaration, found⟩ := Option.isSome_iff_exists.mp known.2
  obtain ⟨next, found', _⟩ := activation.decl n declaration found
  exact ⟨known.1, by rw [found']; rfl⟩

theorem named (activation : WorldActivates W W') {n us value} (named : W.Named n us value) :
    W'.Named n us value := by
  obtain ⟨kind, fits, rfl⟩ := named
  exact ⟨kind, activation.classFits fits, rfl⟩

theorem natCtor (activation : WorldActivates W W') {k value} (ctor : NatCtor W k value) :
    NatCtor W' k value := by
  cases k with
  | zero =>
    obtain ⟨zero, known, named⟩ := ctor
    exact ⟨zero, by rw [activation.known]; exact activation.known' known, activation.named named⟩
  | succ k =>
    obtain ⟨succ, kind, known, fits, rfl⟩ := ctor
    exact ⟨succ, kind, by rw [activation.known]; exact activation.known' known, activation.classFits fits, rfl⟩

theorem nativeResult (activation : WorldActivates W W') {op a b result}
    (native : NativeResult W op a b result) : NativeResult W' op a b result := by
  cases op <;> try exact native
  all_goals
    obtain ⟨constant, known, named⟩ := native
    exact ⟨constant, by rw [activation.known]; exact activation.known' known, activation.named named⟩

theorem args (hx : WorldActivates W W') {us ls} (h : W.args us = some ls) : W'.args us = some ls :=
  WorldExtends.mapM_mono hx.level h

theorem mentions (hx : WorldActivates W W') {e i} (h : Mentions W e i) : Mentions W' e i := by
  induction h with
  | bound hn => exact .bound (hx.node _ _ hn)
  | appF hn _ ih => exact .appF (hx.node _ _ hn) ih
  | appA hn _ ih => exact .appA (hx.node _ _ hn) ih
  | lamD hn _ ih => exact .lamD (hx.node _ _ hn) ih
  | lamB hn _ ih => exact .lamB (hx.node _ _ hn) ih
  | piD hn _ ih => exact .piD (hx.node _ _ hn) ih
  | piB hn _ ih => exact .piB (hx.node _ _ hn) ih
  | letT hn _ ih => exact .letT (hx.node _ _ hn) ih
  | letV hn _ ih => exact .letV (hx.node _ _ hn) ih
  | letB hn _ ih => exact .letB (hx.node _ _ hn) ih
  | proj hn _ ih => exact .proj (hx.node _ _ hn) ih

theorem mentions_back (hx : WorldActivates W W') (hc : W.Closed) {e i} (h : Mentions W' e i)
    (he : (W.node e).isSome) : Mentions W e i := by
  induction h with
  | bound hn =>
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp he
    rw [hx.node _ _ hn'] at hn; cases hn; exact .bound hn'
  | appF hn _ ih | appA hn _ ih | lamD hn _ ih | lamB hn _ ih | piD hn _ ih | piB hn _ ih
  | letT hn _ ih | letV hn _ ih | letB hn _ ih | proj hn _ ih =>
    obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.mp he
    rw [hx.node _ _ hn'] at hn; cases hn
    first
    | exact .appF hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .appA hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .lamD hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .lamB hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .piD hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .piB hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .letT hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .letV hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .letB hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))
    | exact .proj hn' (ih (hc _ _ hn' _ (by simp [nodeChildren])))

theorem avoids (hx : WorldActivates W W') {e i} (h : Avoids W e i) : Avoids W' e i := by
  induction h with
  | bound hn hj => exact .bound (hx.node _ _ hn) hj
  | free hn => exact .free (hx.node _ _ hn)
  | sort hn => exact .sort (hx.node _ _ hn)
  | const hn => exact .const (hx.node _ _ hn)
  | nat hn => exact .nat (hx.node _ _ hn)
  | str hn => exact .str (hx.node _ _ hn)
  | app hn _ _ ih ih' => exact .app (hx.node _ _ hn) ih ih'
  | lam hn _ _ ih ih' => exact .lam (hx.node _ _ hn) ih ih'
  | pi hn _ _ ih ih' => exact .pi (hx.node _ _ hn) ih ih'
  | letE hn _ _ _ ih ih' ih'' => exact .letE (hx.node _ _ hn) ih ih' ih''
  | proj hn _ ih => exact .proj (hx.node _ _ hn) ih

theorem agree (hx : WorldActivates W W') (hc : W.Closed) {e σ σ'} (h : Agree W e σ σ')
    (he : (W.node e).isSome) : Agree W' e σ σ' :=
  ⟨h.1, fun i hi => h.2 i (hx.mentions_back hc hi he)⟩

theorem agree_node (hx : WorldActivates W W') (hc : W.Closed) {e σ σ' n} (h : Agree W e σ σ')
    (he : W.node e = some n) : Agree W' e σ σ' :=
  hx.agree hc h (by rw [he]; rfl)

theorem sameClosure (hx : WorldActivates W W') (hc : W.Closed) {x y} (h : SameClosure W x y) :
    SameClosure W' x y := by
  obtain ⟨d, b, σ, σ', hxy, hd, hb, hs, hmd, hmb⟩ := h
  obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨nb, hnb⟩ := Option.isSome_iff_exists.mp hb
  exact ⟨d, b, σ, σ', hxy, by rw [hx.node _ _ hnd]; rfl, by rw [hx.node _ _ hnb]; rfl, hs,
    fun i hi => hmd i (hx.mentions_back hc hi hd), fun i hi => hmb i (hx.mentions_back hc hi hb)⟩

theorem lamsTo (hx : WorldActivates W W') {e k b} (h : LamsTo W e k b) : LamsTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ hn _ ih => exact .succ (hx.node _ _ hn) ih

theorem pisTo (hx : WorldActivates W W') {e k b} (h : PisTo W e k b) : PisTo W' e k b := by
  induction h with
  | zero => exact .zero
  | succ hn _ ih => exact .succ (hx.node _ _ hn) ih

theorem variableMask (hx : WorldActivates W W') {e m} (h : VariableMask W e m) :
    VariableMask W' e m := by
  induction h <;> first
    | exact .bound (hx.node _ _ ‹_›)
    | exact .free (hx.node _ _ ‹_›)
    | exact .sort (hx.node _ _ ‹_›)
    | exact .const (hx.node _ _ ‹_›)
    | exact .nat (hx.node _ _ ‹_›)
    | exact .str (hx.node _ _ ‹_›)
    | exact .app (hx.node _ _ ‹_›) ‹_› ‹_›
    | exact .lam (hx.node _ _ ‹_›) ‹_› ‹_›
    | exact .pi (hx.node _ _ ‹_›) ‹_› ‹_›
    | exact .letE (hx.node _ _ ‹_›) ‹_› ‹_› ‹_›
    | exact .proj (hx.node _ _ ‹_›) ‹_›

theorem piUses (hx : WorldActivates W W') {P} (h : PiUses W P) : PiUses W' P := by
  cases P <;> simp only [PiUses] at h ⊢
  all_goals obtain ⟨m, hm, hs | hu⟩ := h
  all_goals first
    | exact ⟨m, hx.variableMask hm, .inl hs⟩
    | exact ⟨m, hx.variableMask hm, .inr (hx.mentions hu)⟩

theorem piAvoids (hx : WorldActivates W W') {P} (h : PiAvoids W P) : PiAvoids W' P := by
  cases P <;> simp only [PiAvoids] at h ⊢ <;> exact hx.avoids h

theorem notSuccLit (hx : WorldActivates W W') {h es a} (hs : ¬ SuccLit W h es a) :
    ¬ SuccLit W' h es a := by
  simpa only [SuccLit, hx.known] using hs

theorem natPred_eq (hx : WorldActivates W W') : natPred W' = natPred W := by
  funext v; unfold natPred; rw [hx.known]

theorem natZero (hx : WorldActivates W W') {v} (h : NatZero W v) : NatZero W' v := by
  unfold NatZero at *; rw [hx.known]; exact h

theorem natOp' (hx : WorldActivates W W') {n op} (defined : W.ClassIs n .Definition) (h : W.natOp n = some op) : W'.natOp n = some op := by
  rw [hx.natOp n defined]; exact h

theorem nat_succ (hx : WorldActivates W W') {n} (h : W.known.nat_succ = some n) :
    W'.known.nat_succ = some n := by rw [hx.known]; exact h

theorem nat_zero (hx : WorldActivates W W') {n} (h : W.known.nat_zero = some n) :
    W'.known.nat_zero = some n := by rw [hx.known]; exact h

theorem absentArg (activation : WorldActivates W W') {n i} (absent : AbsentArg W n i) :
    AbsentArg W' n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, declared, kind, safe, lams, index, avoids, pis, node, unused⟩ := absent
  have found := activation.unchanged declared (by intro np ni nm minors k parent empty; rw [kind] at empty; cases empty)
  exact ⟨d, value, hints, k, body, t, dom, rest, found, kind, safe,
    activation.lamsTo lams, index, activation.avoids avoids,
    activation.pisTo pis, activation.node _ _ node, activation.avoids unused⟩

theorem nonrecStructure (activation : WorldActivates W W') {n} (structure_ : NonrecStructure W n) :
    NonrecStructure W' n := by
  obtain ⟨d, np, ctors, reflexive, nested, all, declared, kind, fields⟩ := structure_
  exact ⟨d, np, ctors, reflexive, nested, all, activation.unchanged declared (by
    intro np ni nm minors k parent empty; rw [kind] at empty; cases empty), kind, fields⟩

theorem projStuck (activation : WorldActivates W W') {h es n i} (stuck : ProjStuck W h es n i) :
    ProjStuck W' h es n i := by
  rcases stuck with stuck | stuck | ⟨c, us, d, rfl, declared, kind⟩
  · exact .inl stuck
  · exact .inr (.inl stuck)
  · obtain ⟨next, found, change⟩ := activation.decl c d declared
    refine .inr (.inr ⟨c, us, next, rfl, found, ?_⟩)
    cases change with
    | same => exact kind
    | rules empty rules => intro n p f impossible; cases impossible

/-- Earlier evaluation, conversion and checking derivations persist after empty rule lists are activated. An earlier iota derivation necessarily selected an already active rule and its declaration is unchanged. -/
theorem derives (activation : WorldActivates W W') (closed : W.Closed) {frame form}
    (derivation : Derives W frame form) : Derives W' frame form := by
  induction derivation with
  | @sigArg frame n k d T declared _ _ checked telescope =>
    obtain ⟨next, found, change⟩ := activation.decl n d declared
    exact .sigArg found (by simpa only [change.params] using checked) telescope
  | @constType frame n us d T declared arity _ checked =>
    obtain ⟨next, found, change⟩ := activation.decl n d declared
    exact .constType found (by simpa only [change.params] using arity)
      (by simpa only [change.params, change.ty] using checked)
  | @headConst frame g n us c d type declared arity safe _ checked =>
    obtain ⟨next, found, change⟩ := activation.decl n d declared
    exact .headConst found (by simpa only [change.params] using arity)
      (fun full => ⟨change.safe.mpr (safe full).1, (safe full).2⟩) checked
  | _ =>
    apply_case_rule Derives
    all_goals first
    | assumption
    | exact activation.node _ _ ‹_›
    | exact activation.unchanged ‹_› (by
        intro np ni nm minors k parent empty
        simp_all
        all_goals
          obtain ⟨_, _, _, _, rfl, _, _⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
          simp_all [alloc.vec.Vec.val, Slice.from_val])
    | exact activation.level _ _ ‹_›
    | exact activation.args ‹_›
    | exact activation.classFits ‹_›
    | exact activation.classIs ‹_›
    | exact activation.named ‹_›
    | exact activation.natCtor ‹_›
    | exact activation.nativeResult ‹_›
    | exact activation.natOp' ‹_› ‹_›
    | exact activation.authorized _ ‹_›
    | exact activation.agree_node closed ‹_› ‹_›
    | exact activation.sameClosure closed ‹_›
    | exact activation.absentArg ‹_›
    | exact activation.nonrecStructure ‹_›
    | exact activation.piUses ‹_›
    | exact activation.piAvoids ‹_›
    | exact activation.projStuck ‹_›
    | exact activation.notSuccLit ‹_›
    | exact activation.natZero ‹_›
    | exact activation.nat_succ ‹_›
    | exact activation.nat_zero ‹_›
    | rwa [activation.natPred_eq]
    | exact activation.tagVariant ‹_›
    | (rw [activation.known]; exact activation.known' ‹_›)

end WorldActivates
end Kernel.Proof.Nbe
