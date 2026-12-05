module

public import ModuleTheory.Transport
public import ModuleTheory.ConstantStep
public import ModuleTheory.CouplingTransport

/-!
# Transporting a certified step (X2)

A constant step at the home transports along the morphism from the home's predecessor to the
receiver's predecessor: X0 builds the receiver's world with the mapped entry, the signature and
value readings move by `ClosedReadAt.placed`, and the receiver binds the new head at the placed
occurrence. The universe parameters are renamed, so every reading is cast to the placed arity.
-/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

/-- The head a one-entry extension adds is the only head outside the prefix. -/
theorem snoc_new_head {ζ ζ₁ : Sigs} {sig sig' : Sig} (hζ : ζ₁ = ζ.snoc sig) (p : ζ ⟶ ζ₁)
    (η : Head ζ₁ sig') (new : ∀ η₀ : Head ζ sig', η ≠ η₀.map p) :
    ∃ _ : sig' = sig, HEq η (hζ ▸ (Head.here : Head (ζ.snoc sig) sig)) := by
  subst hζ
  cases η with
  | here => exact ⟨rfl, HEq.rfl⟩
  | there η₀ =>
    refine (new η₀ ?_).elim
    rw [sigsPrefix_eq p (.step .refl)]
    rfl

/-- The placed signature of a relocation. -/
def SignatureView.reloc (ρ : Reloc) (sig : SignatureView Nat) : SignatureView Nat :=
  ⟨ρ.decl sig.name, sig.params.map ρ.name, ρ.node sig.ty⟩

section Arity

variable {ζ : Sigs}

def entryArity {k : ConstKind} {n n' : Nat} (h : n = n') (e : Entry ζ (.const k n)) :
    Entry ζ (.const k n') :=
  h ▸ e

theorem sort_arity {u v : Nat} (h : u = v) (l : Level u) :
    (arityExpr h (Expr.sort l : Expr ζ u 0)) = .sort (arityLevel h l) := by
  subst h; rfl

theorem entryArity_axiom {u v : Nat} (h : u = v) (A : Expr ζ u 0) :
    entryArity h (Entry.axiom A) = Entry.axiom (arityExpr h A) := by
  subst h; rfl

theorem entryArity_def {u v : Nat} (h : u = v) (A t : Expr ζ u 0) :
    entryArity h (Entry.def A t) = Entry.def (arityExpr h A) (arityExpr h t) := by
  subst h; rfl

theorem entryArity_opaque {u v : Nat} (h : u = v) (A : Expr ζ u 0) :
    entryArity h (Entry.opaque A) = Entry.opaque (arityExpr h A) := by
  subst h; rfl

theorem snoc_arity {E : Env ζ} {k : ConstKind} {u v : Nat} (h : u = v) (e : Entry ζ (.const k u)) :
    HEq (E.snoc e) (E.snoc (entryArity h e)) := by
  subst h; rfl

theorem const_here_arity {ζ' : Sigs} {k : ConstKind} {u v : Nat} (h : u = v)
    (hζ : ζ' = ζ.snoc (.const k u)) (hζ' : ζ' = ζ.snoc (.const k v)) (η : Head ζ' (.const k u))
    (hη : HEq η (hζ ▸ (Head.here : Head (ζ.snoc (.const k u)) (.const k u)))) :
    RoleCoord.const k u η = RoleCoord.const k v (hζ' ▸ (Head.here : Head (ζ.snoc (.const k v)) (.const k v))) := by
  subst h
  cases hζ
  cases hη
  rfl

end Arity

/-- A placed head added by a one-entry receiver step is the receiver's new head. -/
theorem receiver_new_head {t₀ : ModuleCut Nat} {Wt₀ Wt₁ : TWorld} (catT₀ : CatOKM t₀ Wt₀)
    {extt : Wt₀.E.as ⟶ Wt₁.E.as} {l : List (Placement × RoleCoord (ζ := Wt₁.ζ))}
    (hb : BindingsExtendT Wt₀ Wt₁ extt l) {o : Placement} {k : ConstKind} {n : Nat}
    {η : Head Wt₁.ζ (.const k n)} (hmem : (o, RoleCoord.const k n η) ∈ l) :
    ∀ η₀ : Head Wt₀.ζ (.const k n), η ≠ η₀.map extt.sigs := by
  intro η₀ heq
  obtain ⟨vacant, bound⟩ := hb.2.2.2.2.2.1 _ hmem
  obtain ⟨p, hp⟩ := catT₀.roles _ η₀
  have moved := hb.2.2.2.1 p _ hp
  have same := Wt₁.coordInj p o _ moved (by rw [bound, heq]; rfl)
  rw [same, vacant] at hp
  cases hp

/-- X2 for a constant step: the receiver's world binds the placed head with the mapped entry and the
placed readings. -/
theorem const_transported {C : CaptureData Nat} {s₀ t₀ : ModuleCut Nat} {Ws₀ Ws₁ Wt₀ : TWorld}
    {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E) (wf₁ : EnvWF Ws₁.E)
    (catT₀ : CatOKM t₀ Wt₀)
    {o : Placement} {sigS valS sigT valT : ReadSite Nat} {sig : SignatureView Nat}
    {value : Option Nat} {isThm : Bool} {kind : ConstKind}
    (src : StepConstAt C s₀ o sigS valS sig value isThm kind Ws₀ Ws₁)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : Wt₀.coord (φ o) = none)
    {ρ : Reloc} (nd' : (sig.params.map ρ.name).Nodup)
    (sigTree : TreePlaced (capAt id C s₀ o sigS).cells (capAt id C t₀ (φ o) sigT).cells ρ sig.ty)
    (sigRefs : TreeRefsPlaced φ ρ (capAt id C s₀ o sigS) (capAt id C t₀ (φ o) sigT) sig.ty)
    (valPlaced : ∀ v, value = some v →
      TreePlaced (capAt id C s₀ o valS).cells (capAt id C t₀ (φ o) valT).cells ρ v ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ o valS) (capAt id C t₀ (φ o) valT) v) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
      StepConstAt C t₀ (φ o) sigT valT (SignatureView.reloc ρ sig) (value.map ρ.node) isThm kind
        Wt₀ Wt₁ := by
  obtain ⟨nd, A, u, entry, hread, htyp, hthm, hkind, hζ, hE, ext, hb'⟩ := src
  have same := bindings_members hb hb'
  have atO : ∀ p ∈ addeds, p.1 = o := fun p hp => by
    have := (same p).mp hp
    rw [List.mem_singleton] at this
    rw [this]
  obtain ⟨Wt₁, hext, hwf, hζt, hEt⟩ := ext_exists_snoc m hζ hE hb
    (fun p hp => by
      have := (same p).mp hp
      rw [List.mem_singleton] at this
      subst this
      exact cast_here_position hζ)
    reflect (fun p hp => by rw [atO p hp]; exact vacant)
    (fun hp hq _ => (atO _ hp).trans (atO _ hq).symm) wf (entryWF_of_snoc (envWF_of_heq hζ hE wf₁))
  have len : sig.params.length = (sig.params.map ρ.name).length := (List.length_map _).symm
  refine ⟨Wt₁, hext, hwf, nd', arityExpr len (A.mapHead m.ρ), arityLevel len u,
    entryArity len (entryMapHead m.ρ entry), ?_, ?_, ?_, ?_, ?_⟩
  · have := ClosedReadAt.placed m wf sigTree sigRefs nd' hread
    dsimp only at this
    rw [show (Expr.sort u : Expr Ws₀.ζ sig.params.length 0).mapHead m.ρ = .sort u from rfl,
      sort_arity] at this
    exact this
  · exact typed_arity len (by simpa [Expr.mapHead] using defeq_mapHead m.env htyp)
  · intro h
    rw [hthm h]
    exact zero_cast len
  · cases kind with
    | «axiom» =>
      obtain ⟨hv, he⟩ := hkind
      cases eq_of_heq he
      refine ⟨by rw [hv]; rfl, ?_⟩
      exact heq_of_eq (entryArity_axiom len (A.mapHead m.ρ))
    | «def» =>
      obtain ⟨v, t, hv, hvread, hvtyp, he⟩ := hkind
      cases eq_of_heq he
      obtain ⟨vTree, vRefs⟩ := valPlaced v hv
      refine ⟨ρ.node v, arityExpr len (t.mapHead m.ρ), by rw [hv]; rfl,
        ClosedReadAt.placed m wf vTree vRefs nd' hvread,
        typedAt_arity len (defeq_mapHead m.env hvtyp), ?_⟩
      exact heq_of_eq (entryArity_def len (A.mapHead m.ρ) (t.mapHead m.ρ))
    | «opaque» =>
      obtain ⟨he, hval⟩ := hkind
      cases eq_of_heq he
      refine ⟨?_, ?_⟩
      · exact heq_of_eq (entryArity_opaque len (A.mapHead m.ρ))
      · intro v' hv'
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hv'
        obtain ⟨t, hvread, hvtyp⟩ := hval v hv
        obtain ⟨vTree, vRefs⟩ := valPlaced v hv
        exact ⟨arityExpr len (t.mapHead m.ρ), ClosedReadAt.placed m wf vTree vRefs nd' hvread,
          typedAt_arity len (defeq_mapHead m.env hvtyp)⟩
  · have len' : sig.params.length = (SignatureView.reloc ρ sig).params.length := len
    have hζ' : Wt₁.ζ = Wt₀.ζ.snoc (.const kind (SignatureView.reloc ρ sig).params.length) := by
      rw [hζt]; simp [SignatureView.reloc]
    refine ⟨hζ', hEt.trans (snoc_arity len' _), ?_⟩
    obtain ⟨extt, m₁, -, hbt, -, -⟩ := hext
    refine ⟨extt, bindingsExtend_congr ?_ hbt⟩
    have hmem : (o, RoleCoord.const kind sig.params.length (hζ ▸ Head.here)) ∈ addeds :=
      (same _).mpr (List.mem_singleton_self _)
    have hmapped : (φ o, RoleCoord.const kind sig.params.length (m₁.ρ.apply (hζ ▸ Head.here))) ∈
        addeds.map fun (o, rc) => (φ o, roleCoordMapHead m₁.ρ rc) :=
      List.mem_map_of_mem (f := fun (p : Placement × RoleCoord (ζ := Ws₁.ζ)) =>
        (φ p.1, roleCoordMapHead m₁.ρ p.2)) hmem
    obtain ⟨-, hη⟩ := snoc_new_head hζt extt.sigs _ (receiver_new_head catT₀ hbt hmapped)
    have hrc := const_here_arity len' hζt hζ' _ hη
    intro p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hq' := (same q).mp hq
      rw [List.mem_singleton] at hq'
      subst hq'
      rw [List.mem_singleton]
      exact congrArg (Prod.mk (φ o)) hrc
    · intro hp
      rw [List.mem_singleton] at hp
      subst hp
      rw [← hrc]
      exact hmapped

/-- X2 for a flagged step: the receiver keeps its world. -/
theorem flagged_transported {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement} (m : WMor Ws₀ Wt₀ φ)
    (wf : EnvWF Wt₀.E) (src : StepFlagged Ws₀ Ws₁)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧ StepFlagged Wt₀ Wt₁ := by
  obtain ⟨hζ, hE, ext, -, hb'⟩ := src
  have same := bindings_members hb hb'
  have empty : addeds = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    have := (same p).mp hp
    cases this
  subst empty
  obtain ⟨hW, hext⟩ := refl_normal hζ hE hb reflect
  subst hW
  rw [show exts = Env.Prefix.refl from eq_of_heq hext]
  exact ⟨Wt₀, ⟨.refl, m, ext_empty m⟩, wf, rfl, HEq.rfl, .refl, HEq.rfl, bindingsExtend_refl Wt₀⟩

/-! ### X2 for every certified step -/

def SubmittedDef.reloc (ρ : Reloc) (d : SubmittedDef Nat) : SubmittedDef Nat :=
  ⟨SignatureView.reloc ρ d.sig, ρ.node d.value, d.hints⟩

def SubmittedCtor.reloc (ρ : Reloc) (c : SubmittedCtor Nat) : SubmittedCtor Nat :=
  ⟨SignatureView.reloc ρ c.sig, c.fields, c.unsafeFlag⟩

def SubmittedFormer.reloc (ρ : Reloc) (t : SubmittedFormer Nat) : SubmittedFormer Nat :=
  ⟨SignatureView.reloc ρ t.sig, t.indices, t.constructors.map (SubmittedCtor.reloc ρ), t.unsafeFlag⟩

/-- The placed declaration of a relocation. -/
def DeclView.reloc (ρ : Reloc) : DeclView Nat → DeclView Nat
  | .axiomRow sig u => .axiomRow (SignatureView.reloc ρ sig) u
  | .definition d s => .definition (SubmittedDef.reloc ρ d) s
  | .theoremRow sig v => .theoremRow (SignatureView.reloc ρ sig) (ρ.node v)
  | .opaqueRow sig v u => .opaqueRow (SignatureView.reloc ρ sig) (ρ.node v) u
  | .block params types => .block params (types.map (SubmittedFormer.reloc ρ))
  | .quotient sig k => .quotient (SignatureView.reloc ρ sig) k
  | .mutualDefs defs s => .mutualDefs (defs.map (SubmittedDef.reloc ρ)) s

/-- The signature a single-row declaration reads. -/
def DeclView.sig? : DeclView Nat → Option (SignatureView Nat)
  | .axiomRow sig _ => some sig
  | .definition d _ => some d.sig
  | .theoremRow sig _ => some sig
  | .opaqueRow sig _ _ => some sig
  | .quotient sig _ => some sig
  | _ => none

/-- The value a constant declaration reads. -/
def DeclView.value? : DeclView Nat → Option Nat
  | .definition d _ => some d.value
  | .theoremRow _ v => some v
  | .opaqueRow _ v _ => some v
  | _ => none

section Dispatch

variable {fullInd : Bool} {C : CaptureData Nat} {s₀ s₁ t₀ t₁ : ModuleCut Nat} {Ws₀ Ws₁ Wt₀ : TWorld}
  {φ : Placement → Placement} {q q' : RecordView Nat} {occ occ' : Nat → Placement}
  {sites sites' : RecordSites} {keep : Bool} {ρ : Reloc}

/-- X2: a certified step transports to its placed record. The quotient and block steps are
supplied by their transports. -/
theorem stepRecord_transported (m : WMor Ws₀ Wt₀ φ) (wf : EnvWF Wt₀.E) (wf₁ : EnvWF Ws₁.E)
    (catT₀ : CatOKM t₀ Wt₀)
    (safe : q'.submittedSafe = q.submittedSafe) (decl : q'.submitted = DeclView.reloc ρ q.submitted)
    (hocc : occ' 0 = φ (occ 0))
    (src : StepRecordAt fullInd C s₀ s₁ q occ sites keep Ws₀ Ws₁)
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {addeds : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (hb : BindingsExtendT Ws₀ Ws₁ exts addeds)
    (reflect : ∀ {ι} (η : Head Ws₀.ζ (.inductive ι)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : Wt₀.coord (φ (occ 0)) = none)
    (sigPlaced : ∀ sig, DeclView.sig? q.submitted = some sig → (sig.params.map ρ.name).Nodup ∧
      TreePlaced (capAt id C s₀ (occ 0) sites.sig).cells (capAt id C t₀ (occ' 0) sites'.sig).cells ρ sig.ty ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.sig) (capAt id C t₀ (occ' 0) sites'.sig) sig.ty)
    (valPlaced : ∀ v, DeclView.value? q.submitted = some v →
      TreePlaced (capAt id C s₀ (occ 0) sites.value).cells (capAt id C t₀ (occ' 0) sites'.value).cells ρ v ∧
      TreeRefsPlaced φ ρ (capAt id C s₀ (occ 0) sites.value) (capAt id C t₀ (occ' 0) sites'.value) v)
    (quotType : ∀ sig, q.submittedSafe = true → q.submitted = .quotient sig .type →
      StepQuotTypeAt C s₀ (occ 0) sites.sig sig Ws₀ Ws₁ →
      ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
        StepQuotTypeAt C t₀ (occ' 0) sites'.sig (SignatureView.reloc ρ sig) Wt₀ Wt₁)
    (quotMember : ∀ sig k, q.submittedSafe = true → q.submitted = .quotient sig k → k ≠ .type →
      StepQuotMemberAt C s₀ (occ 0) sites.sig sig (Leap.SessionTheory.quotKind k) Ws₀ Ws₁ →
      ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
        StepQuotMemberAt C t₀ (occ' 0) sites'.sig (SignatureView.reloc ρ sig)
          (Leap.SessionTheory.quotKind k) Wt₀ Wt₁)
    (block : ∀ params types, q.submittedSafe = true → q.submitted = .block params types →
      StepBlockC id fullInd (moduleBlockReads C s₀ s₁ occ q.before params types Ws₀ Ws₁)
        q.before q.after q.rows params types →
      ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
        StepBlockC id fullInd (moduleBlockReads C t₀ t₁ occ' q'.before params
          (types.map (SubmittedFormer.reloc ρ)) Wt₀ Wt₁)
          q'.before q'.after q'.rows params (types.map (SubmittedFormer.reloc ρ))) :
    ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
      StepRecordAt fullInd C t₀ t₁ q' occ' sites' keep Wt₀ Wt₁ := by
  unfold StepRecordAt at src ⊢
  rw [safe, decl]
  rw [hocc] at sigPlaced valPlaced quotType quotMember ⊢
  have constCase : ∀ {sig : SignatureView Nat} {value : Option Nat} {isThm : Bool} {kind : ConstKind},
      DeclView.sig? q.submitted = some sig → (∀ v, value = some v → DeclView.value? q.submitted = some v) →
      StepConstAt C s₀ (occ 0) sites.sig sites.value sig value isThm kind Ws₀ Ws₁ →
      ∃ Wt₁, Ext m exts addeds Wt₁ ∧ EnvWF Wt₁.E ∧
        StepConstAt C t₀ (φ (occ 0)) sites'.sig sites'.value (SignatureView.reloc ρ sig)
          (value.map ρ.node) isThm kind Wt₀ Wt₁ := by
    intro sig value isThm kind hsig hval step
    obtain ⟨nd', tree, refs⟩ := sigPlaced sig hsig
    exact const_transported m wf wf₁ catT₀ step hb reflect vacant nd' tree refs
      (fun v hv => valPlaced v (hval v hv))
  have hsig : ∀ sig, DeclView.sig? q.submitted = some sig → DeclView.sig? q.submitted = some sig :=
    fun _ h => h
  revert src hsig sigPlaced valPlaced quotType quotMember block constCase
  cases q.submittedSafe <;> cases q.submitted with
  | axiomRow sig u =>
    cases u <;> intro src _ _ _ _ _ constCase _ <;>
      first
        | exact src.elim
        | exact flagged_transported m wf src hb reflect
        | exact constCase rfl (fun _ h => by cases h) src
  | definition d sft =>
    cases sft <;> intro src _ _ _ _ _ constCase _ <;>
      first
        | exact src.elim
        | exact flagged_transported m wf src hb reflect
        | exact constCase rfl (fun _ h => by cases h; rfl) src
  | theoremRow sig v =>
    intro src _ _ _ _ _ constCase _
    first
      | exact flagged_transported m wf src hb reflect
      | (cases keep
         · exact constCase rfl (fun _ h => by cases h) src
         · exact constCase rfl (fun _ h => by cases h; rfl) src)
  | opaqueRow sig v u =>
    cases u <;> intro src _ _ _ _ _ constCase _ <;>
      first
        | exact src.elim
        | exact flagged_transported m wf src hb reflect
        | (cases keep
           · exact constCase rfl (fun _ h => by cases h) src
           · exact constCase rfl (fun _ h => by cases h; rfl) src)
  | block params types =>
    intro src _ _ _ _ block _ _
    first
      | exact flagged_transported m wf src hb reflect
      | exact block params types rfl rfl src
  | quotient sig k =>
    cases k <;> intro src _ _ quotType quotMember _ _ _ <;>
      first
        | exact flagged_transported m wf src hb reflect
        | exact quotType sig rfl rfl src
        | exact quotMember sig _ rfl rfl (by decide) src
  | mutualDefs defs sft =>
    cases sft <;> intro src _ _ _ _ _ _ _ <;>
      first
        | exact src.elim
        | exact flagged_transported m wf src hb reflect

end Dispatch

end Leap.ModuleTheory
