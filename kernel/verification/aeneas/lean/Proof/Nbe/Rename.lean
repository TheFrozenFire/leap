import Proof.Nbe.Support

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-! ## Renaming rigid variables -/

mutual

/-- Rename the levels of a value's rigid variables, including in head types. -/
def CVal.rename (ρ : Nat → Nat) : CVal → CVal
  | .neutral h es => .neutral (h.rename ρ) (CElim.renameAll ρ es)
  | .lam d σ b => .lam d (σ.rename ρ) b
  | .pi d σ b => .pi d (σ.rename ρ) b
  | .lamType d σ b => .lamType (d.rename ρ) (σ.rename ρ) b
  | .sort u => .sort u
  | .nat n => .nat n
  | .str e => .str e
  | .unused => .unused

def CHead.rename (ρ : Nat → Nat) : CHead → CHead
  | .rigid k ty => .rigid (ρ k) (ty.rename ρ)
  | .loc id i ty v => .loc id i (ty.rename ρ) v
  | .const n us c => .const n us c

def CElim.renameAll (ρ : Nat → Nat) : List CElim → List CElim
  | [] => []
  | .app a :: es => .app (a.rename ρ) :: CElim.renameAll ρ es
  | .proj n i :: es => .proj n i :: CElim.renameAll ρ es

def CEnv.rename (ρ : Nat → Nat) : CEnv → CEnv
  | .mk s cells => .mk s (CEnv.renameCells ρ cells)

def CEnv.renameCells (ρ : Nat → Nat) : List (Option CVal) → List (Option CVal)
  | [] => []
  | none :: cs => none :: CEnv.renameCells ρ cs
  | some a :: cs => some (a.rename ρ) :: CEnv.renameCells ρ cs

end

def CElim.rename (ρ : Nat → Nat) : CElim → CElim
  | .app a => .app (a.rename ρ)
  | .proj n i => .proj n i

def LocalCode.rename (ρ : Nat → Nat) (l : LocalCode) : LocalCode := { l with ty := l.ty.rename ρ }

/-- The frame whose locals have renamed types. -/
def Ctx.rename (ρ : Nat → Nat) (Δ : Ctx) : Ctx :=
  { Δ with locals := fun i => (Δ.locals i).map (LocalCode.rename ρ) }

/-- Rename every code of a judgment. -/
def Form.rename (ρ : Nat → Nat) : Form → Form
  | .eval σ e v => .eval (σ.rename ρ) e (v.rename ρ)
  | .apply f a r => .apply (f.rename ρ) (a.rename ρ) (r.rename ρ)
  | .applyElims f es r => .applyElims (f.rename ρ) (CElim.renameAll ρ es) (r.rename ρ)
  | .project s n i r => .project (s.rename ρ) n i (r.rename ρ)
  | .strList check cs r => .strList check cs (r.rename ρ)
  | .strCtor s r => .strCtor (s.rename ρ) (r.rename ρ)
  | .stringType g s τ => .stringType g (s.rename ρ) (τ.rename ρ)
  | .asNat v n => .asNat (v.rename ρ) n
  | .whnf v r => .whnf (v.rename ρ) (r.rename ρ)
  | .step v r => .step (v.rename ρ) (r.rename ρ)
  | .iotaK k i np m m' => .iotaK k i np (m.rename ρ) (m'.rename ρ)
  | .iotaEta i m m' => .iotaEta i (m.rename ρ) (m'.rename ρ)
  | .iotaLit m m' => .iotaLit (m.rename ρ) (m'.rename ρ)
  | .iotaCheck k n us pre m => .iotaCheck k n us (pre.map (CVal.rename ρ)) (m.rename ρ)
  | .quotCheck n us pre m => .quotCheck n us (pre.map (CVal.rename ρ)) (m.rename ρ)
  | .kCtor i np m c => .kCtor i np (m.rename ρ) (c.rename ρ)
  | .structEta i m r => .structEta i (m.rename ρ) (r.rename ρ)
  | .etaProp ty i us targs => .etaProp (ty.rename ρ) i us (targs.map (CVal.rename ρ))
  | .etaFields m i f fields acc r => .etaFields (m.rename ρ) i f fields (acc.rename ρ) (r.rename ρ)
  | .proofOnly i us targs => .proofOnly i us (targs.map (CVal.rename ρ))
  | .fieldsProofs T => .fieldsProofs (T.rename ρ)
  | .instMany T args R => .instMany (T.rename ρ) (args.map (CVal.rename ρ)) (R.rename ρ)
  | .majorPremise n us pre D => .majorPremise n us (pre.map (CVal.rename ρ)) (D.rename ρ)
  | .sameFamily a e => .sameFamily (a.rename ρ) (e.rename ρ)
  | .convArgs xs ys => .convArgs (xs.map (CVal.rename ρ)) (ys.map (CVal.rename ρ))
  | .conv x y => .conv (x.rename ρ) (y.rename ρ)
  | .lamBodies x y v bx by' =>
      .lamBodies (x.rename ρ) (y.rename ρ) (v.rename ρ) (bx.rename ρ) (by'.rename ρ)
  | .cong x y => .cong (x.rename ρ) (y.rename ρ)
  | .congElims xs ys => .congElims (CElim.renameAll ρ xs) (CElim.renameAll ρ ys)
  | .spines h xs ys => .spines (h.rename ρ) (CElim.renameAll ρ xs) (CElim.renameAll ρ ys)
  | .sigArg n k => .sigArg n k
  | .teleArg T j k => .teleArg (T.rename ρ) j k
  | .etaConv x y => .etaConv (x.rename ρ) (y.rename ρ)
  | .etaConvFields x i f args => .etaConvFields (x.rename ρ) i f (args.map (CVal.rename ρ))
  | .dom v D => .dom (v.rename ρ) (D.rename ρ)
  | .constType n us T => .constType n us (T.rename ρ)
  | .headTy g h τ => .headTy g (h.rename ρ) (τ.rename ρ)
  | .infer g σ e τ => .infer g (σ.rename ρ) e (τ.rename ρ)
  | .vtype g v τ => .vtype g (v.rename ρ) (τ.rename ρ)
  | .inst p a τ => .inst (p.rename ρ) (a.rename ρ) (τ.rename ρ)
  | .spine g c T es τ => .spine g (c.rename ρ) (T.rename ρ) (CElim.renameAll ρ es) (τ.rename ρ)
  | .level T u => .level (T.rename ρ) u
  | .isProp T b => .isProp (T.rename ρ) b
  | .propGuard prop D => .propGuard prop (D.rename ρ)
  | .projProp g st prop => .projProp g (st.rename ρ) prop
  | .projType g s st n i τ => .projType g (s.rename ρ) (st.rename ρ) n i (τ.rename ρ)
  | .projFields s n prop f i T R => .projFields (s.rename ρ) n prop f i (T.rename ρ) (R.rename ρ)

/-! ## Renaming and the structure of codes -/

section

variable (ρ : Nat → Nat)

theorem CElim.renameAll_eq_map : ∀ es : List CElim, CElim.renameAll ρ es = es.map (CElim.rename ρ)
  | [] => rfl
  | .app a :: es => by simp [CElim.renameAll, CElim.rename, CElim.renameAll_eq_map es]
  | .proj n i :: es => by simp [CElim.renameAll, CElim.rename, CElim.renameAll_eq_map es]

theorem CEnv.renameCells_eq_map : ∀ cs : List (Option CVal),
    CEnv.renameCells ρ cs = cs.map (Option.map (CVal.rename ρ))
  | [] => rfl
  | none :: cs => by simp [CEnv.renameCells, CEnv.renameCells_eq_map cs]
  | some a :: cs => by simp [CEnv.renameCells, CEnv.renameCells_eq_map cs]

@[simp] theorem CEnv.subst_rename (σ : CEnv) : (σ.rename ρ).subst = σ.subst := by
  cases σ; rfl

@[simp] theorem CEnv.cells_rename (σ : CEnv) :
    (σ.rename ρ).cells = σ.cells.map (Option.map (CVal.rename ρ)) := by
  cases σ; rw [CEnv.rename, CEnv.renameCells_eq_map]; rfl

@[simp] theorem CEnv.cell_rename (σ : CEnv) (i : Nat) :
    (σ.rename ρ).cell i = (σ.cell i).map (CVal.rename ρ) := by
  unfold CEnv.cell
  rw [CEnv.cells_rename, List.getElem?_map]
  cases σ.cells[i]? with
  | none => rfl
  | some c => cases c <;> rfl

@[simp] theorem CEnv.push_rename (σ : CEnv) (a : CVal) :
    (σ.push a).rename ρ = (σ.rename ρ).push (a.rename ρ) := by
  cases σ; rfl

@[simp] theorem CEnv.root_rename (ps : List ConLeche.Name) (us : List Lvl) :
    (CEnv.root ps us).rename ρ = CEnv.root ps us := rfl

@[simp] theorem CEnv.mk_nil_rename (s : Assign → Assign) :
    (CEnv.mk s []).rename ρ = CEnv.mk s [] := rfl

@[simp] theorem Lvl.under_rename (σ : CEnv) (u : Lvl) : u.under (σ.rename ρ) = u.under σ := by
  unfold Lvl.under; rw [CEnv.subst_rename]

@[simp] theorem CElim.renameAll_nil : CElim.renameAll ρ [] = [] := rfl

@[simp] theorem CElim.renameAll_cons (e : CElim) (es : List CElim) :
    CElim.renameAll ρ (e :: es) = e.rename ρ :: CElim.renameAll ρ es := by
  simp [CElim.renameAll_eq_map]

@[simp] theorem CElim.renameAll_append (es es' : List CElim) :
    CElim.renameAll ρ (es ++ es') = CElim.renameAll ρ es ++ CElim.renameAll ρ es' := by
  simp [CElim.renameAll_eq_map]

@[simp] theorem CElim.length_renameAll (es : List CElim) :
    (CElim.renameAll ρ es).length = es.length := by simp [CElim.renameAll_eq_map]

@[simp] theorem CElim.rename_app (a : CVal) : (CElim.app a).rename ρ = .app (a.rename ρ) := rfl

@[simp] theorem CElim.rename_proj (n : Std.U32) (i : Nat) : (CElim.proj n i).rename ρ = .proj n i :=
  rfl

@[simp] theorem CVal.rename_neutral (h : CHead) (es : List CElim) :
    (CVal.neutral h es).rename ρ = .neutral (h.rename ρ) (CElim.renameAll ρ es) := by
  simp [CVal.rename]

@[simp] theorem CVal.rename_lam (d : Std.U32) (σ : CEnv) (b : Std.U32) :
    (CVal.lam d σ b).rename ρ = .lam d (σ.rename ρ) b := by simp [CVal.rename]

@[simp] theorem CVal.rename_pi (d : Std.U32) (σ : CEnv) (b : Std.U32) :
    (CVal.pi d σ b).rename ρ = .pi d (σ.rename ρ) b := by simp [CVal.rename]

@[simp] theorem CVal.rename_lamType (d : CVal) (σ : CEnv) (b : Std.U32) :
    (CVal.lamType d σ b).rename ρ = .lamType (d.rename ρ) (σ.rename ρ) b := by simp [CVal.rename]

@[simp] theorem CVal.rename_sort (u : Lvl) : (CVal.sort u).rename ρ = .sort u := by simp [CVal.rename]

@[simp] theorem CVal.rename_nat (n : Nat) : (CVal.nat n).rename ρ = .nat n := by simp [CVal.rename]

@[simp] theorem CVal.rename_str (e : Std.U32) : (CVal.str e).rename ρ = .str e := by
  simp [CVal.rename]

@[simp] theorem CVal.rename_unused : CVal.unused.rename ρ = .unused := by simp [CVal.rename]

@[simp] theorem CHead.rename_rigid (k : Nat) (ty : CVal) :
    (CHead.rigid k ty).rename ρ = .rigid (ρ k) (ty.rename ρ) := by simp [CHead.rename]

@[simp] theorem CHead.rename_loc (id i : Nat) (ty : CVal) (v : Option Std.U32) :
    (CHead.loc id i ty v).rename ρ = .loc id i (ty.rename ρ) v := by simp [CHead.rename]

@[simp] theorem CHead.rename_const (n : Std.U32) (us : List Lvl) (c : nbe.Class) :
    (CHead.const n us c).rename ρ = .const n us c := by simp [CHead.rename]

@[simp] theorem CVal.rename_rigidVar (k : Nat) (d : CVal) :
    (CVal.rigidVar k d).rename ρ = .rigidVar (ρ k) (d.rename ρ) := by
  simp [CVal.rigidVar]

@[simp] theorem LocalCode.code_rename (l : LocalCode) (i : Nat) :
    (l.code i).rename ρ = (l.rename ρ).code i := by
  simp [LocalCode.code, LocalCode.rename]

@[simp] theorem Ctx.locals_rename (Δ : Ctx) (i : Nat) :
    (Δ.rename ρ).locals i = (Δ.locals i).map (LocalCode.rename ρ) := rfl

@[simp] theorem Ctx.params_rename (Δ : Ctx) : (Δ.rename ρ).params = Δ.params := rfl

@[simp] theorem Ctx.rescope_rename (Δ : Ctx) (ps sc) :
    (Δ.rescope ps sc).rename ρ = (Δ.rename ρ).rescope ps sc := rfl

@[simp] theorem CVal.snoc_rename (c : CVal) (e : CElim) :
    (c.snoc e).rename ρ = (c.rename ρ).snoc (e.rename ρ) := by
  cases c <;> simp [CVal.snoc]

theorem appArgs_renameAll : ∀ es : List CElim,
    appArgs (CElim.renameAll ρ es) = (appArgs es).map (List.map (CVal.rename ρ))
  | [] => rfl
  | .app a :: es => by
    simp only [CElim.renameAll_cons, CElim.rename_app, appArgs, appArgs_renameAll es]
    cases appArgs es <;> simp
  | .proj n i :: es => by simp [appArgs]

theorem leadingArgs_renameAll : ∀ es : List CElim,
    leadingArgs (CElim.renameAll ρ es) =
      ((leadingArgs es).1.map (CVal.rename ρ), CElim.renameAll ρ (leadingArgs es).2)
  | [] => rfl
  | .app a :: es => by
    simp only [CElim.renameAll_cons, CElim.rename_app, leadingArgs, leadingArgs_renameAll es,
      List.map_cons]
  | .proj n i :: es => by simp [leadingArgs]

@[simp] theorem leadingArgs_fst_renameAll (es : List CElim) :
    (leadingArgs (CElim.renameAll ρ es)).1 = (leadingArgs es).1.map (CVal.rename ρ) := by
  rw [leadingArgs_renameAll]

@[simp] theorem leadingArgs_snd_renameAll (es : List CElim) :
    (leadingArgs (CElim.renameAll ρ es)).2 = CElim.renameAll ρ (leadingArgs es).2 := by
  rw [leadingArgs_renameAll]

@[simp] theorem renameAll_appElims (args : List CVal) :
    CElim.renameAll ρ (appElims args) = appElims (args.map (CVal.rename ρ)) := by
  simp [appElims, CElim.renameAll_eq_map, CElim.rename]

end

/-! ## Renaming preserves the side conditions of the rules -/

section

/-- Renaming at each kind of tagged code. -/
def TagKind.rename (ρ : Nat → Nat) : (kind : TagKind) → kind.Code → kind.Code
  | .val, c => CVal.rename ρ c
  | .head, h => CHead.rename ρ h
  | .spine, es => CElim.renameAll ρ es
  | .env, σ => CEnv.rename ρ σ
  | .cells, cs => CEnv.renameCells ρ cs

/-- Renaming preserves tag variation. -/
theorem TagRel.rename {fits kind l r} (ρ : Nat → Nat) (h : TagRel fits kind l r) :
    TagRel fits kind (kind.rename ρ l) (kind.rename ρ r) := by
  induction h <;> simp only [TagKind.rename, CVal.rename, CHead.rename, CElim.renameAll, CEnv.rename,
    CEnv.renameCells] at * <;> constructor <;> assumption

theorem tagVariant_rename {ρ : Nat → Nat} {fits a a'} (h : TagVariant fits a a') :
    TagVariant fits (a.rename ρ) (a'.rename ρ) :=
  TagRel.rename ρ h

variable {ρ : Nat → Nat}

theorem NoProj.rename {es : List CElim} (h : NoProj es) : NoProj (CElim.renameAll ρ es) := by
  intro e he
  rw [CElim.renameAll_eq_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨a, rfl⟩ := h e' he'
  exact ⟨_, rfl⟩

theorem NoProj.of_rename {es : List CElim} (h : NoProj (CElim.renameAll ρ es)) : NoProj es := by
  intro e he
  obtain ⟨a, ha⟩ := h (e.rename ρ) (by rw [CElim.renameAll_eq_map]; exact List.mem_map_of_mem he)
  cases e with
  | app b => exact ⟨b, rfl⟩
  | proj => simp [CElim.rename] at ha

theorem getElem_renameAll {es : List CElim} {j : Nat} {r : CVal} (h : es[j]? = some (.app r)) :
    (CElim.renameAll ρ es)[j]? = some (.app (r.rename ρ)) := by
  simp [CElim.renameAll_eq_map, h, CElim.rename]

theorem appArgs_rename {es : List CElim} {args : List CVal} (h : appArgs es = some args) :
    appArgs (CElim.renameAll ρ es) = some (args.map (CVal.rename ρ)) := by
  rw [appArgs_renameAll, h]; rfl

theorem CHead.rename_eq_const {h : CHead} {c us cl} :
    h.rename ρ = .const c us cl ↔ h = .const c us cl := by
  cases h <;> simp [CHead.rename]

theorem CVal.rename_eq_nat {a : CVal} {k} : a.rename ρ = .nat k ↔ a = .nat k := by
  cases a <;> simp [CVal.rename]

theorem CElim.renameAll_eq_nil {es : List CElim} : CElim.renameAll ρ es = [] ↔ es = [] := by
  cases es <;> simp

theorem notSuccLit_rename {W h es a} (hs : ¬ SuccLit W h es a) :
    ¬ SuccLit W (h.rename ρ) (CElim.renameAll ρ es) (a.rename ρ) := by
  rintro ⟨n, us, k, hn, hh, he, ha⟩
  exact hs ⟨n, us, k, hn, CHead.rename_eq_const.mp hh, CElim.renameAll_eq_nil.mp he,
    CVal.rename_eq_nat.mp ha⟩

theorem projStuck_rename {W h es n i} (hs : ProjStuck W h es n i) :
    ProjStuck W (h.rename ρ) (CElim.renameAll ρ es) n i := by
  rcases hs with h' | h' | ⟨c, us, d, rfl, hd, hf⟩
  · exact Or.inl fun c us hc => h' c us (CHead.rename_eq_const.mp hc)
  · exact Or.inr (Or.inl fun hp => h' hp.of_rename)
  · exact Or.inr (Or.inr ⟨c, us, d, by simp, hd, by simpa using hf⟩)

theorem isPi_rename {a : CVal} (h : IsPi a) : IsPi (a.rename ρ) := by
  cases a <;> simp_all [IsPi, CVal.rename]

theorem not_isPi_rename {a : CVal} (h : ¬ IsPi a) : ¬ IsPi (a.rename ρ) := by
  cases a <;> simp_all [IsPi, CVal.rename]

theorem isLam_rename {a : CVal} (h : IsLam a) : IsLam (a.rename ρ) := by
  cases a <;> simp_all [IsLam, CVal.rename]

theorem not_isTypeV_rename {a : CVal} (h : ¬ IsTypeV a) : ¬ IsTypeV (a.rename ρ) := by
  cases a <;> simp_all [IsTypeV, CVal.rename]

theorem not_isTypeOrLit_rename {a : CVal} (h : ¬ IsTypeOrLit a) : ¬ IsTypeOrLit (a.rename ρ) := by
  cases a <;> simp_all [IsTypeOrLit, CVal.rename]

theorem not_isCtorV_rename {a : CVal} (h : ¬ IsCtorV a) : ¬ IsCtorV (a.rename ρ) := by
  rcases a with ⟨_ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _⟩, _⟩ | _ <;>
    simp_all [IsCtorV, CVal.rename, CHead.rename]

theorem isNeutral_rename {a : CVal} (h : a.IsNeutral) : (a.rename ρ).IsNeutral := by
  cases a <;> simp_all [CVal.IsNeutral, CVal.rename]

theorem reducible_rename {a : CVal} (h : Reducible a) : Reducible (a.rename ρ) := by
  rcases a with ⟨_ | _ | _, _⟩ | _ <;> simp_all [Reducible, CVal.rename, CHead.rename]

theorem not_reducible_rename {a : CVal} (h : ¬ Reducible a) : ¬ Reducible (a.rename ρ) := by
  rcases a with ⟨_ | _ | _, _⟩ | _ <;> simp_all [Reducible, CVal.rename, CHead.rename]

theorem piUses_rename {W} {a : CVal} (h : PiUses W a) : PiUses W (a.rename ρ) := by
  cases a <;> simp_all [PiUses, CVal.rename]

theorem piAvoids_rename {W} {a : CVal} (h : PiAvoids W a) : PiAvoids W (a.rename ρ) := by
  cases a <;> simp_all [PiAvoids, CVal.rename]

theorem sameHead_rename {h h' : CHead} (hs : SameHead h h') : SameHead (h.rename ρ) (h'.rename ρ) := by
  cases h <;> cases h' <;> simp_all [SameHead, CHead.rename]

theorem agree_rename {W e σ σ'} (h : Agree W e σ σ') : Agree W e (σ.rename ρ) (σ'.rename ρ) :=
  ⟨by simpa using h.1, fun i hi => by simp [h.2 i hi]⟩

theorem sameClosure_rename {W x y} (h : SameClosure W x y) : SameClosure W (x.rename ρ) (y.rename ρ) := by
  obtain ⟨d, b, σ, σ', hxy, hd, hb, hs, hmd, hmb⟩ := h
  refine ⟨d, b, σ.rename ρ, σ'.rename ρ, ?_, hd, hb, by simpa using hs,
    fun i hi => by simp [hmd i hi], fun i hi => by simp [hmb i hi]⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨by simp, by simp⟩
  · exact Or.inr ⟨by simp, by simp⟩

theorem natPred_rename {W : World} {x px : CVal} (h : natPred W x = some px) :
    natPred W (x.rename ρ) = some (px.rename ρ) := by
  match x, h with
  | .nat (k + 1), h => simp [natPred] at h ⊢; subst h; simp
  | .neutral (.const c _ .Constructor) [.app a], h =>
    simp only [natPred] at h
    split at h
    · cases h; simp [natPred, *]
    · cases h

theorem natZero_rename {W : World} {x : CVal} (h : NatZero W x) : NatZero W (x.rename ρ) := by
  match x, h with
  | .nat k, h => simpa [NatZero] using h
  | .neutral (.const c _ .Constructor) [], h => simpa [NatZero] using h

theorem named_rename {W : World} {n us v} (h : W.Named n us v) : W.Named n us (v.rename ρ) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, by simp⟩

theorem natCtor_rename {W k c} (h : NatCtor W k c) : NatCtor W k (c.rename ρ) := by
  cases k with
  | zero => obtain ⟨z, hz, hn⟩ := h; exact ⟨z, hz, named_rename hn⟩
  | succ k => obtain ⟨s, cl, hs, hc, rfl⟩ := h; exact ⟨s, cl, hs, hc, by simp⟩

theorem nativeResult_rename {W op a b r} (h : NativeResult W op a b r) :
    NativeResult W op a b (r.rename ρ) := by
  cases op <;> simp only [NativeResult] at h ⊢
  case Beq | Ble => obtain ⟨k, hk, hn⟩ := h; exact ⟨k, hk, named_rename hn⟩
  case Pow => obtain ⟨hb, rfl⟩ := h; exact ⟨hb, by simp⟩
  case ShiftLeft =>
    rcases h with ⟨ha, rfl⟩ | ⟨ha, hb, rfl⟩
    · exact Or.inl ⟨ha, by simp⟩
    · exact Or.inr ⟨ha, hb, by simp⟩
  all_goals (subst h; simp)

end

/-! ## Freshness under injective renamings -/

section

variable {ρ : Nat → Nat}

mutual

theorem CVal.Fresh.rename (hρ : Function.Injective ρ) {k : Nat} : ∀ {a : CVal}, a.Fresh k → (a.rename ρ).Fresh (ρ k)
  | .neutral h es, ⟨hh, hs⟩ => by
    simp only [CVal.rename_neutral, CVal.Fresh]
    exact ⟨CHead.Fresh.rename hρ hh, CElim.FreshAll.rename hρ hs⟩
  | .lam _ _ _, h => by simp only [CVal.rename_lam, CVal.Fresh]; exact CEnv.Fresh.rename hρ h
  | .pi _ _ _, h => by simp only [CVal.rename_pi, CVal.Fresh]; exact CEnv.Fresh.rename hρ h
  | .lamType d σ _, ⟨hd, hσ⟩ => by
    simp only [CVal.rename_lamType, CVal.Fresh]
    exact ⟨CVal.Fresh.rename hρ hd, CEnv.Fresh.rename hρ hσ⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => by simp [CVal.rename, CVal.Fresh]

theorem CHead.Fresh.rename (hρ : Function.Injective ρ) {k : Nat} : ∀ {h : CHead}, h.Fresh k → (h.rename ρ).Fresh (ρ k)
  | .rigid l ty, ⟨hl, hty⟩ => by
    simp only [CHead.rename_rigid, CHead.Fresh]
    exact ⟨fun he => hl (hρ he), CVal.Fresh.rename hρ hty⟩
  | .loc _ _ ty _, h => by simp only [CHead.rename_loc, CHead.Fresh]; exact CVal.Fresh.rename hρ h
  | .const .., _ => by simp [CHead.rename, CHead.Fresh]

theorem CElim.FreshAll.rename (hρ : Function.Injective ρ) {k : Nat} : ∀ {es : List CElim},
    CElim.FreshAll k es → CElim.FreshAll (ρ k) (CElim.renameAll ρ es)
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.Fresh.rename hρ ha, CElim.FreshAll.rename hρ hs⟩
  | .proj .. :: es, h => CElim.FreshAll.rename hρ (es := es) h

theorem CEnv.Fresh.rename (hρ : Function.Injective ρ) {k : Nat} : ∀ {σ : CEnv}, σ.Fresh k → (σ.rename ρ).Fresh (ρ k)
  | .mk _ _, h => CEnv.FreshCells.rename hρ h

theorem CEnv.FreshCells.rename (hρ : Function.Injective ρ) {k : Nat} : ∀ {cs : List (Option CVal)},
    CEnv.FreshCells k cs → CEnv.FreshCells (ρ k) (CEnv.renameCells ρ cs)
  | [], _ => trivial
  | none :: cs, h => CEnv.FreshCells.rename hρ (cs := cs) h
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.Fresh.rename hρ ha, CEnv.FreshCells.rename hρ hs⟩

end

end

/-! ## Scoping under strictly monotone renamings -/

section

variable {ρ : Nat → Nat}

mutual

theorem CVal.Below.rename (hρ : StrictMono ρ) {k : Nat} : ∀ {a : CVal}, a.Below k → (a.rename ρ).Below (ρ k)
  | .neutral h es, ⟨hh, hs⟩ => by
    simp only [CVal.rename_neutral, CVal.Below]
    exact ⟨CHead.Below.rename hρ hh, CElim.BelowAll.rename hρ hs⟩
  | .lam _ _ _, h => by simp only [CVal.rename_lam, CVal.Below]; exact CEnv.Below.rename hρ h
  | .pi _ _ _, h => by simp only [CVal.rename_pi, CVal.Below]; exact CEnv.Below.rename hρ h
  | .lamType d σ _, ⟨hd, hσ⟩ => by
    simp only [CVal.rename_lamType, CVal.Below]
    exact ⟨CVal.Below.rename hρ hd, CEnv.Below.rename hρ hσ⟩
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => by simp [CVal.rename, CVal.Below]

theorem CHead.Below.rename (hρ : StrictMono ρ) {k : Nat} : ∀ {h : CHead}, h.Below k → (h.rename ρ).Below (ρ k)
  | .rigid l ty, ⟨hl, hty⟩ => by
    simp only [CHead.rename_rigid, CHead.Below]
    exact ⟨hρ hl, CVal.Below.rename hρ hty⟩
  | .loc _ _ ty _, h => by simp only [CHead.rename_loc, CHead.Below]; exact CVal.Below.rename hρ h
  | .const .., _ => by simp [CHead.rename, CHead.Below]

theorem CElim.BelowAll.rename (hρ : StrictMono ρ) {k : Nat} : ∀ {es : List CElim},
    CElim.BelowAll k es → CElim.BelowAll (ρ k) (CElim.renameAll ρ es)
  | [], _ => trivial
  | .app _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.rename hρ ha, CElim.BelowAll.rename hρ hs⟩
  | .proj .. :: es, h => CElim.BelowAll.rename hρ (es := es) h

theorem CEnv.Below.rename (hρ : StrictMono ρ) {k : Nat} : ∀ {σ : CEnv}, σ.Below k → (σ.rename ρ).Below (ρ k)
  | .mk _ _, h => CEnv.BelowCells.rename hρ h

theorem CEnv.BelowCells.rename (hρ : StrictMono ρ) {k : Nat} : ∀ {cs : List (Option CVal)},
    CEnv.BelowCells k cs → CEnv.BelowCells (ρ k) (CEnv.renameCells ρ cs)
  | [], _ => trivial
  | none :: cs, h => CEnv.BelowCells.rename hρ (cs := cs) h
  | some _ :: _, ⟨ha, hs⟩ => ⟨CVal.Below.rename hρ ha, CEnv.BelowCells.rename hρ hs⟩

end

end

/-! ## Renaming fixes codes fresh for the moved levels -/

section

variable {ρ : Nat → Nat}

mutual

theorem CVal.rename_eq_self :
    ∀ {a : CVal}, (∀ j, ρ j ≠ j → a.Fresh j) → a.rename ρ = a
  | .neutral h es, ha => by
    simp only [CVal.rename_neutral]
    rw [CHead.rename_eq_self (fun j hj => (ha j hj).1),
      CElim.renameAll_eq_self (fun j hj => (ha j hj).2)]
  | .lam _ _ _, ha => by
    simp only [CVal.rename_lam]; rw [CEnv.rename_eq_self (fun j hj => ha j hj)]
  | .pi _ _ _, ha => by
    simp only [CVal.rename_pi]; rw [CEnv.rename_eq_self (fun j hj => ha j hj)]
  | .lamType _ _ _, ha => by
    simp only [CVal.rename_lamType]
    rw [CVal.rename_eq_self (fun j hj => (ha j hj).1),
      CEnv.rename_eq_self (fun j hj => (ha j hj).2)]
  | .sort _, _ | .nat _, _ | .str _, _ | .unused, _ => by simp

theorem CHead.rename_eq_self :
    ∀ {h : CHead}, (∀ j, ρ j ≠ j → h.Fresh j) → h.rename ρ = h
  | .rigid l ty, hh => by
    simp only [CHead.rename_rigid]
    have hl : ρ l = l := by
      by_contra hne
      exact (hh l hne).1 rfl
    rw [hl, CVal.rename_eq_self (fun j hj => (hh j hj).2)]
  | .loc _ _ _ _, hh => by
    simp only [CHead.rename_loc]; rw [CVal.rename_eq_self (fun j hj => hh j hj)]
  | .const .., _ => by simp

theorem CElim.renameAll_eq_self :
    ∀ {es : List CElim}, (∀ j, ρ j ≠ j → CElim.FreshAll j es) → CElim.renameAll ρ es = es
  | [], _ => rfl
  | .app _ :: es, hs => by
    simp only [CElim.renameAll_cons, CElim.rename_app]
    rw [CVal.rename_eq_self (fun j hj => (hs j hj).1),
      CElim.renameAll_eq_self (es := es) (fun j hj => (hs j hj).2)]
  | .proj .. :: es, hs => by
    simp only [CElim.renameAll_cons, CElim.rename_proj]
    rw [CElim.renameAll_eq_self (es := es) (fun j hj => hs j hj)]

theorem CEnv.rename_eq_self :
    ∀ {σ : CEnv}, (∀ j, ρ j ≠ j → σ.Fresh j) → σ.rename ρ = σ
  | .mk _ cs, hσ => by
    simp only [CEnv.rename]; rw [CEnv.renameCells_eq_self (fun j hj => hσ j hj)]

theorem CEnv.renameCells_eq_self :
    ∀ {cs : List (Option CVal)}, (∀ j, ρ j ≠ j → CEnv.FreshCells j cs) →
      CEnv.renameCells ρ cs = cs
  | [], _ => rfl
  | none :: cs, hs => by
    simp only [CEnv.renameCells]; rw [CEnv.renameCells_eq_self (cs := cs) (fun j hj => hs j hj)]
  | some _ :: cs, hs => by
    simp only [CEnv.renameCells]
    rw [CVal.rename_eq_self (fun j hj => (hs j hj).1),
      CEnv.renameCells_eq_self (cs := cs) (fun j hj => (hs j hj).2)]

end

end

/-! ## Equivariance -/

/-- The judgments are equivariant under strictly monotone renamings of rigid
levels: a derivation renames to a derivation of the renamed judgment in the
frame with renamed local types. A binder stays above the variables it meets,
so its level may move up (`InferD.alpha`). -/
theorem Derives.rename {W Δ f} (h : Derives W Δ f) {ρ : Nat → Nat} (hρ : StrictMono ρ) :
    Derives W (Δ.rename ρ) (f.rename ρ) := by
  induction h
  all_goals
    simp only [Form.rename, List.map_cons, List.map_nil, List.map_append, List.map_take,
      List.map_drop, CVal.rename_neutral, CVal.rename_lam,
      CVal.rename_pi, CVal.rename_lamType, CVal.rename_sort, CVal.rename_nat, CVal.rename_str,
      CVal.rename_unused, CHead.rename_rigid, CHead.rename_loc, CHead.rename_const,
      CVal.rename_rigidVar, CElim.renameAll_nil, CElim.renameAll_cons, CElim.renameAll_append,
      CElim.rename_app, CElim.rename_proj, CEnv.push_rename, CEnv.root_rename, CEnv.mk_nil_rename,
      LocalCode.code_rename, Ctx.rescope_rename, CVal.snoc_rename, renameAll_appElims] at *
    apply_case_rule Derives
  all_goals
    first
    | exact named_rename (ρ := ρ) ‹_›
    | exact natCtor_rename (ρ := ρ) ‹_›
    | assumption
    | exact CVal.Below.rename hρ ‹_›
    | exact CEnv.Below.rename hρ ‹_›
    | (have := CVal.Below.rename hρ ‹CVal.Below _ (CVal.neutral _ _)›; simpa using this)
    | exact NoProj.rename ‹_›
    | exact getElem_renameAll ‹_›
    | exact appArgs_rename ‹_›
    | exact notSuccLit_rename ‹_›
    | exact projStuck_rename ‹_›
    | exact isPi_rename ‹_›
    | exact not_isPi_rename ‹_›
    | exact isLam_rename ‹_›
    | exact not_isTypeV_rename ‹_›
    | exact not_isTypeOrLit_rename ‹_›
    | exact not_isCtorV_rename ‹_›
    | exact isNeutral_rename ‹_›
    | exact reducible_rename ‹_›
    | exact not_reducible_rename ‹_›
    | exact piUses_rename ‹_›
    | exact piAvoids_rename ‹_›
    | exact sameHead_rename ‹_›
    | exact agree_rename ‹_›
    | exact sameClosure_rename ‹_›
    | exact natPred_rename ‹_›
    | exact natZero_rename ‹_›
    | exact nativeResult_rename ‹_›
    | exact tagVariant_rename ‹_›
    | (simp only [Ctx.locals_rename]; rw [‹Ctx.locals _ _ = _›]; rfl)
    | (simp only [CEnv.cell_rename]; rw [‹CEnv.cell _ _ = _›]; rfl)
    | (simp only [leadingArgs_fst_renameAll, List.getElem?_map]; rw [‹(leadingArgs _).1[_]? = _›]; rfl)
    | (simp only [leadingArgs_fst_renameAll, leadingArgs_snd_renameAll, Lvl.under_rename,
        List.length_map]; assumption)
    | (simp_all [Lvl.under_rename])

/-- A frame whose local types are fresh for every moved level is fixed by the renaming. -/
theorem Ctx.rename_eq_self {ρ : Nat → Nat} {Δ : Ctx}
    (h : ∀ j, ρ j ≠ j → ∀ i l, Δ.locals i = some l → l.ty.Fresh j) : Δ.rename ρ = Δ := by
  unfold Ctx.rename
  congr
  funext i
  rcases hl : Δ.locals i with _ | l
  · rfl
  · simp only [Option.map_some, LocalCode.rename]
    rw [CVal.rename_eq_self (fun j hj => h j hj i l hl)]

/-- The renaming moving level `k` up to `k'`, fixing the levels below `k` and
shifting the others by `k' - k`. -/
def shiftUp (k k' j : Nat) : Nat := if j < k then j else j + (k' - k)

theorem shiftUp_strictMono {k k' : Nat} : StrictMono (shiftUp k k') := by
  intro i j hij
  unfold shiftUp
  split_ifs <;> omega

theorem shiftUp_self {k k' : Nat} (hk : k ≤ k') : shiftUp k k' k = k' := by
  unfold shiftUp; split_ifs <;> omega

theorem shiftUp_lt {k k' j : Nat} (h : j < k) : shiftUp k k' j = j := by
  unfold shiftUp; simp [h]

theorem shiftUp_moved {k k' j : Nat} (h : shiftUp k k' j ≠ j) : k ≤ j := by
  unfold shiftUp at h; split_ifs at h <;> omega

/-- Moving level `k` up fixes a code below it. -/
theorem CVal.shift_eq_self {k k' : Nat} {a : CVal} (h : a.Below k) : a.rename (shiftUp k k') = a :=
  CVal.rename_eq_self fun _ hj => h.fresh (shiftUp_moved hj)

/-- Moving level `k` up fixes an environment below it. -/
theorem CEnv.shift_eq_self {k k' : Nat} {σ : CEnv} (h : σ.Below k) : σ.rename (shiftUp k k') = σ :=
  CEnv.rename_eq_self fun _ hj => h.fresh (shiftUp_moved hj)

/-- **Alpha-invariance.** Inference under a binder whose rigid variable has
level `k`, above its captures, domain and local types, gives inference at any
higher level `k'`, with the result shifted. -/
theorem InferD.alpha {W : World} {Δ : Ctx} {g : Grade} {σ : CEnv} {b : Std.U32} {d β : CVal}
    {k k' : Nat} (h : InferD W Δ g (σ.push (.rigidVar k d)) b β) (hk : k ≤ k')
    (hσ : σ.Below k) (hd : d.Below k) (hl : ∀ i l, Δ.locals i = some l → l.ty.Below k) :
    InferD W Δ g (σ.push (.rigidVar k' d)) b (β.rename (shiftUp k k')) := by
  have hr := h.rename (shiftUp_strictMono (k := k) (k' := k'))
  have hσ' : σ.rename (shiftUp k k') = σ :=
    CEnv.rename_eq_self fun j hj => hσ.fresh (shiftUp_moved hj)
  have hd' : d.rename (shiftUp k k') = d :=
    CVal.rename_eq_self fun j hj => hd.fresh (shiftUp_moved hj)
  have hΔ : Δ.rename (shiftUp k k') = Δ :=
    Ctx.rename_eq_self fun j hj i l hil => (hl i l hil).fresh (shiftUp_moved hj)
  simpa only [Form.rename, CEnv.push_rename, CVal.rename_rigidVar, hσ', hd', hΔ, shiftUp_self hk] using hr

end Kernel.Proof.Nbe
