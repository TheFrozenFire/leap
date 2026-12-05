module

public import SessionTheory.Block

@[expose] public section

/-!
# Open syntax of an inductive block

Trees of a block's terms with free locals, their reading from cells, head exposure by β, ζ and δ,
the canonical binder gadgets, and the walk of a constructor field to its ordinary or recursive exit.
-/

namespace Leap.SessionTheory

open Leap.EndStatement

set_option autoImplicit false

variable {H : Type}

/-- A term tree with bound indices and free locals. -/
inductive BlockRaw (H : Type) where
  | bound (index : Nat)
  | free (id : H)
  | sort (level : H)
  | const (name : H) (levels : List H)
  | app (fn arg : BlockRaw H)
  | lam (dom body : BlockRaw H)
  | pi (dom body : BlockRaw H)
  | letE (type value body : BlockRaw H)
  | proj (owner : H) (field : Nat) (subject : BlockRaw H)
  | natLit (value : Nat)
  | strLit (text : String)
deriving DecidableEq

/-- An opened binder: its fresh local and domain. -/
abbrev OpenBinder (H : Type) := H × BlockRaw H

/-- A member of the expanded block: a primary family or a registry entry. -/
abbrev Member (p : Nat) (r : List DiscoverAuxEntry) := Fin p ⊕ Fin r.length

/-- The exit of a constructor field. -/
inductive FieldExit (H : Type) (p : Nat) (r : List DiscoverAuxEntry) where
  | ordinary
  | recursive (target : Member p r) (indices : List (BlockRaw H))

section Cells

variable (index : H → Nat) (C : Cells H)

/-- The open tree at a handle. -/
inductive TreeAt : H → BlockRaw H → Prop where
  | bound {e i} : C.node (index e) = some (.bound i) → TreeAt e (.bound i)
  | free {e x} : C.node (index e) = some (.free x) → TreeAt e (.free x)
  | sort {e l} : C.node (index e) = some (.sort l) → TreeAt e (.sort l)
  | const {e n us} : C.node (index e) = some (.const n us) → TreeAt e (.const n us)
  | app {e f x F X} : C.node (index e) = some (.app f x) → TreeAt f F → TreeAt x X → TreeAt e (.app F X)
  | pi {e a b A B} : C.node (index e) = some (.pi a b) → TreeAt a A → TreeAt b B → TreeAt e (.pi A B)
  | lam {e a b A B} : C.node (index e) = some (.lam a b) → TreeAt a A → TreeAt b B → TreeAt e (.lam A B)
  | letE {e a v b A V B} : C.node (index e) = some (.letE a v b) → TreeAt a A → TreeAt v V → TreeAt b B →
      TreeAt e (.letE A V B)
  | proj {e n i x X} : C.node (index e) = some (.proj n i x) → TreeAt x X → TreeAt e (.proj n i X)
  | natLit {e n} : C.node (index e) = some (.natLit n) → TreeAt e (.natLit n)
  | strLit {e s} : C.node (index e) = some (.strLit s) → TreeAt e (.strLit s)

end Cells

/-- Left-nested application. -/
def apps (f : BlockRaw H) (xs : List (BlockRaw H)) : BlockRaw H := xs.foldl .app f

/-- The head and arguments of an application spine. -/
def spine : BlockRaw H → BlockRaw H × List (BlockRaw H)
  | .app f x => let (h, xs) := spine f; (h, xs ++ [x])
  | x => (x, [])

/-- Rebuild every variable, incrementing the depth in binder bodies. -/
def mapVars (onBound : Nat → Nat → BlockRaw H) (onFree : Nat → H → BlockRaw H) :
    Nat → BlockRaw H → BlockRaw H
  | d, .bound i => onBound d i
  | d, .free x => onFree d x
  | _, .sort l => .sort l
  | _, .const n us => .const n us
  | d, .app f a => .app (mapVars onBound onFree d f) (mapVars onBound onFree d a)
  | d, .lam A b => .lam (mapVars onBound onFree d A) (mapVars onBound onFree (d + 1) b)
  | d, .pi A b => .pi (mapVars onBound onFree d A) (mapVars onBound onFree (d + 1) b)
  | d, .letE A v b =>
      .letE (mapVars onBound onFree d A) (mapVars onBound onFree d v) (mapVars onBound onFree (d + 1) b)
  | d, .proj n i x => .proj n i (mapVars onBound onFree d x)
  | _, .natLit n => .natLit n
  | _, .strLit s => .strLit s

/-- Shift the loose bound indices by `n`. -/
def shift (v : BlockRaw H) (n : Nat) : BlockRaw H :=
  mapVars (fun d i => .bound (if i < d then i else i + n)) (fun _ x => .free x) 0 v

/-- Substitute `v` for bound index `depth`. -/
def substOne (body v : BlockRaw H) (depth : Nat) : BlockRaw H :=
  mapVars (fun d i => if i < d then .bound i else if i = d then shift v d else .bound (i - 1))
    (fun _ x => .free x) depth body

/-- Abstract the free local `x` as the outermost bound variable. -/
def abstractOne [DecidableEq H] (x : H) (body : BlockRaw H) : BlockRaw H :=
  mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) 0 body

/-- Close the opened binders `xs` by λ or Π. -/
def bindRaw [DecidableEq H] (lambda : Bool) (xs : List (OpenBinder H)) (body : BlockRaw H) : BlockRaw H :=
  xs.foldr (fun b e => (if lambda then BlockRaw.lam else BlockRaw.pi) b.2 (abstractOne b.1 e)) body

/-- Consume one literal Π per argument. -/
def openPis : BlockRaw H → List (BlockRaw H) → Option (BlockRaw H)
  | t, [] => some t
  | .pi _ body, v :: vs => openPis (substOne body v 0) vs
  | _, _ :: _ => none

/-- The argument of a canonical binder gadget. -/
def gadgetArg (unary binary : H → Bool) : BlockRaw H → Option (BlockRaw H)
  | .app (.const n _) a => if unary n then some a else none
  | .app (.app (.const n _) a) _ => if binary n then some a else none
  | _ => none

/-- Strip outer gadgets to a fixed point. -/
inductive Unannotates (u b : H → Bool) : BlockRaw H → BlockRaw H → Prop where
  | done {x} : gadgetArg u b x = none → Unannotates u b x x
  | strip {x y z} : gadgetArg u b x = some y → Unannotates u b y z → Unannotates u b x z

section Exposure

variable (index : H → Nat) (C : Cells H)

/-- A level handle's value under a valuation of the parameter handles. -/
inductive LvlEvalV : H → ((H → Nat) → Nat) → Prop where
  | zero {l} : C.level (index l) = some .zero → LvlEvalV l (fun _ => 0)
  | param {l p} : C.level (index l) = some (.param p) → LvlEvalV l (fun φ => φ p)
  | succ {l a u} : C.level (index l) = some (.succ a) → LvlEvalV a u → LvlEvalV l (fun φ => u φ + 1)
  | max {l a b u v} : C.level (index l) = some (.max a b) → LvlEvalV a u → LvlEvalV b v →
      LvlEvalV l (fun φ => Nat.max (u φ) (v φ))
  | imax {l a b u v} : C.level (index l) = some (.imax a b) → LvlEvalV a u → LvlEvalV b v →
      LvlEvalV l (fun φ => if v φ = 0 then 0 else Nat.max (u φ) (v φ))

/-- The valuation sending the parameter handles `ps` to the values `vals` at `φ`. -/
def substOfV [DecidableEq H] (ps : List H) (vals : List ((H → Nat) → Nat)) (φ : H → Nat) : H → Nat :=
  fun p => match ps.idxOf? p with
    | some i => match vals[i]? with
      | some v => v φ
      | none => φ p
    | none => φ p

/-- `l'` evaluates as `l` with the parameters `ps` substituted by `vals`. -/
def LevelSubstV [DecidableEq H] (ps : List H) (vals : List ((H → Nat) → Nat)) (l l' : H) : Prop :=
  ∃ lv, LvlEvalV index C l lv ∧ LvlEvalV index C l' (fun φ => lv (substOfV ps vals φ))

/-- `l'` reads as `l` over the parameters `ps` instantiated at the readings of `us`, over every
parameter list over which the `us` read. -/
def LevelInstV (ps us : List H) (l l' : H) : Prop :=
  ∀ (qs : List H) (hqs : qs.Nodup) (hps : ps.Nodup) (σ : Fin ps.length → Metalean.Level qs.length),
    (∀ (i : Fin ps.length) (hi : i.val < us.length),
      UnivDenotes index C.level qs hqs (us[i.val]'hi) (σ i)) →
    ∀ lv, UnivDenotes index C.level ps hps l lv → UnivDenotes index C.level qs hqs l' (lv{σ})

/-- The level relation of a δ copy: `l'` is `l` at the parameters `ps` substituted by `us`. -/
def DeltaLevel [DecidableEq H] (ps us : List H) (l l' : H) : Prop :=
  ∃ vals, List.Forall₂ (LvlEvalV index C) us vals ∧ LevelSubstV index C ps vals l l' ∧
    LevelInstV index C ps us l l'

/-- Two trees equal up to a relation on their level handles. -/
inductive RawLvlMapV (R : H → H → Prop) : BlockRaw H → BlockRaw H → Prop where
  | bound {i} : RawLvlMapV R (.bound i) (.bound i)
  | free {x} : RawLvlMapV R (.free x) (.free x)
  | sort {l l'} : R l l' → RawLvlMapV R (.sort l) (.sort l')
  | const {n ls ls'} : List.Forall₂ R ls ls' → RawLvlMapV R (.const n ls) (.const n ls')
  | app {f a f' a'} : RawLvlMapV R f f' → RawLvlMapV R a a' → RawLvlMapV R (.app f a) (.app f' a')
  | lam {t b t' b'} : RawLvlMapV R t t' → RawLvlMapV R b b' → RawLvlMapV R (.lam t b) (.lam t' b')
  | pi {t b t' b'} : RawLvlMapV R t t' → RawLvlMapV R b b' → RawLvlMapV R (.pi t b) (.pi t' b')
  | letE {t v b t' v' b'} : RawLvlMapV R t t' → RawLvlMapV R v v' → RawLvlMapV R b b' →
      RawLvlMapV R (.letE t v b) (.letE t' v' b')
  | proj {n i s s'} : RawLvlMapV R s s' → RawLvlMapV R (.proj n i s) (.proj n i s')
  | natLit {n} : RawLvlMapV R (.natLit n) (.natLit n)
  | strLit {t} : RawLvlMapV R (.strLit t) (.strLit t)

/-- The δ copy of a stored definition body at the universe arguments `us`. -/
def DeltaCopy [DecidableEq H] (ps us : List H) (V V' : BlockRaw H) : Prop :=
  RawLvlMapV (DeltaLevel index C ps us) V V'

variable (rows : H → Option (RowView H))

/-- One head exposure: β with the first argument, ζ, or δ at a safe total definition. -/
def ExposeStep [DecidableEq H] (x y : BlockRaw H) : Prop :=
  (∃ A b v rest, spine x = (.lam A b, v :: rest) ∧ y = apps (substOne b v 0) rest) ∨
  (∃ A v b rest, spine x = (.letE A v b, rest) ∧ y = apps (substOne b v 0) rest) ∨
  (∃ n us rest d v hints V V', spine x = (.const n us, rest) ∧ rows n = some d ∧
    d.kind = .definition v hints ∧ d.unsafeFlag = false ∧ d.partialFlag = false ∧
    us.length = d.params.length ∧ TreeAt index C v V ∧ DeltaCopy index C d.params us V V' ∧
    y = apps V' rest)

/-- The walk of a field from its handle to its exit: exposures of the head, and peels of Π binders
at a fresh local whose domain is stripped of gadgets. -/
inductive FieldWalk [DecidableEq H] (Avoid Indep : BlockRaw H → Prop) (u b : H → Bool) :
    H → BlockRaw H → List (OpenBinder H) → H → BlockRaw H → Prop where
  | done {e x} : TreeAt index C e x → FieldWalk Avoid Indep u b e x List.nil e x
  | expose {e e' x y qs k z} : ¬ (Avoid x ∧ Indep x) → TreeAt index C e x → TreeAt index C e' y →
      ExposeStep index C rows x y → FieldWalk Avoid Indep u b e' y qs k z →
      FieldWalk Avoid Indep u b e x qs k z
  | peel {e e' a body A B A' i qs k z} : ¬ (Avoid (.pi A B) ∧ Indep (.pi A B)) →
      C.node (index e) = some (.pi a body) →
      TreeAt index C a A → TreeAt index C body B → Avoid A → Indep A → Unannotates u b A A' →
      TreeAt index C e' (substOne B (.free i) 0) →
      FieldWalk Avoid Indep u b e' (substOne B (.free i) 0) qs k z →
      FieldWalk Avoid Indep u b e (.pi A B) ((i, A') :: qs) k z

end Exposure

section Replacement

variable (containers : Lean.Name → Option PriorContainerSpec) (primaryNames : List Lean.Name) (np : Nat)

/-- The registry and the queue of discovery. -/
abbrev DiscoverState := List DiscoverAuxEntry × List DiscoverWorkItem

/-- The first six premises of an existing hit, up through successful parameter abstraction. -/
def ExistingPrem (cb : Nat) (e : RawExpr) (σ : DiscoverState) (ls : List RawUniv) (args : List RawExpr)
    (ci : PriorContainerSpec) (ds : List RawExpr) : Prop :=
  ∃ cName, rawExprSpine e = (.const cName ls, args) ∧ containers cName = some ci ∧
    ls.length = ci.nlevels ∧ ci.nparams ≤ args.length ∧
    (args.take ci.nparams).any (rawExprMentions (primaryNames ++ σ.1.map (·.privName))) = true ∧
    (args.take ci.nparams).mapM (abstractRawParam np cb 0) = some ds

/-- Every premise of an allocating hit, with the newly specialized group. -/
def AllocPrem (cb : Nat) (e : RawExpr) (σ : DiscoverState) (ls : List RawUniv) (args : List RawExpr)
    (ci : PriorContainerSpec) (ds : List RawExpr) (entries : List DiscoverAuxEntry) : Prop :=
  ExistingPrem containers primaryNames np cb e σ ls args ci ds ∧
    (∀ ent ∈ σ.1, ent.key ≠ ⟨ci.occ, ci.sortIdx, ls, ds⟩) ∧
    ∃ (hso : ci.siblingOccs.length = ci.nsorts) (hsc : ci.siblingCtors.length = ci.nsorts)
      (hne : entries.length = ci.nsorts),
      ∀ (j : Fin ci.nsorts),
        let ent := entries[j.val]'(by omega)
        let sibOcc := ci.siblingOccs[j.val]'(by omega)
        let sibCtorTys := ci.siblingCtors[j.val]'(by omega)
        ent.key = ⟨sibOcc, j.val, ls, ds⟩ ∧
        ent.privName = .str .anonymous s!"_aux_{σ.1.length + j.val}" ∧
        List.Forall₂ (fun rawCtor specBody =>
          ∃ peeled, peelRawPis ci.nparams rawCtor = some peeled ∧
            specBody = rawExprInstParams ci.levelParams ls ds 0 peeled)
          sibCtorTys ent.specializedCtorBodies

/-- The first premise of a missed application. -/
def MissAppPrem (f a : RawExpr) (σ : DiscoverState) : Prop :=
  ¬ ∃ cName ls args ci,
    rawExprSpine (.app f a) = (.const cName ls, args) ∧ containers cName = some ci ∧
    ls.length = ci.nlevels ∧ ci.nparams ≤ args.length ∧
    (args.take ci.nparams).any (rawExprMentions (primaryNames ++ σ.1.map (·.privName))) = true

/-- The first premise of a missed leaf. -/
def LeafPrem (e : RawExpr) : Prop :=
  match e with
  | .bound _ | .sort _ | .natLit _ | .strLit _ => True
  | .const cName ls => ¬ ∃ ci, containers cName = some ci ∧ ls.length = ci.nlevels ∧ ci.nparams = 0 ∧ False
  | _ => False

variable (priv : Nat → Lean.Name) (lsB : List RawUniv)

/-- The private family of allocated ordinal `a` at the block parameters, followed by `tail`. -/
def hitTree (cb a : Nat) (tail : List RawExpr) : RawExpr :=
  (List.ofFn (fun j : Fin np => RawExpr.bound (cb + (np - 1 - j.val))) ++ tail).foldl .app
    (.const (priv a) lsB)

/-- Discovery enriched with the rewritten output tree. -/
inductive ReplaceBody : Nat → RawExpr → DiscoverState → RawExpr → DiscoverState → Prop where
  | existing {cb e σ ls args ci ds} :
      ExistingPrem containers primaryNames np cb e σ ls args ci ds →
      (a : Fin σ.1.length) → σ.1[a].key = ⟨ci.occ, ci.sortIdx, ls, ds⟩ →
      ReplaceBody cb e σ (hitTree np priv lsB cb a.val (args.drop ci.nparams)) σ
  | allocate {cb e σ ls args ci ds entries} :
      AllocPrem containers primaryNames np cb e σ ls args ci ds entries →
      ci.sortIdx < entries.length →
      ReplaceBody cb e σ (hitTree np priv lsB cb (σ.1.length + ci.sortIdx) (args.drop ci.nparams))
        (σ.1 ++ entries, σ.2 ++ entries.map (·.specializedCtorBodies))
  | app {cb f a f' a' σ τ υ} : MissAppPrem containers primaryNames f a σ →
      ReplaceBody cb f σ f' τ → ReplaceBody cb a τ a' υ → ReplaceBody cb (.app f a) σ (.app f' a') υ
  | pi {cb A B A' B' σ τ υ} : ReplaceBody cb A σ A' τ → ReplaceBody (cb + 1) B τ B' υ →
      ReplaceBody cb (.pi A B) σ (.pi A' B') υ
  | lam {cb A B A' B' σ τ υ} : ReplaceBody cb A σ A' τ → ReplaceBody (cb + 1) B τ B' υ →
      ReplaceBody cb (.lam A B) σ (.lam A' B') υ
  | letE {cb A v B A' v' B' σ τ υ ω} : ReplaceBody cb A σ A' τ → ReplaceBody cb v τ v' υ →
      ReplaceBody (cb + 1) B υ B' ω → ReplaceBody cb (.letE A v B) σ (.letE A' v' B') ω
  | proj {cb n i x x' σ τ} : ReplaceBody cb x σ x' τ → ReplaceBody cb (.proj n i x) σ (.proj n i x') τ
  | leaf {cb e σ} : LeafPrem containers e → ReplaceBody cb e σ e σ

/-- Forgetting the output recovers discovery. -/
theorem ReplaceBody.forget {cb e σ out τ}
    (h : ReplaceBody containers primaryNames np priv lsB cb e σ out τ) :
    DiscoverExprStep containers primaryNames np cb e σ.1 σ.2 τ.1 τ.2 := by
  induction h with
  | existing hp a hk =>
    obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := hp
    exact .hitExisting h1 h2 h3 h4 h5 h6 ⟨_, List.getElem_mem _, hk⟩
  | allocate hp _ =>
    obtain ⟨⟨_, h1, h2, h3, h4, h5, h6⟩, hfresh, hso, hsc, hne, hents⟩ := hp
    exact .hitAlloc h1 h2 h3 h4 h5 h6 hfresh hso hsc hne hents
  | app hm _ _ ih1 ih2 => exact .missApp hm ih1 ih2
  | pi _ _ ih1 ih2 => exact .missPi ih1 ih2
  | lam _ _ ih1 ih2 => exact .missLam ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .missLet ih1 ih2 ih3
  | proj _ ih => exact .missProj ih
  | leaf hl => exact .missLeaf hl

end Replacement

end Leap.SessionTheory
