import Layered.Stateful.HostBridge
import Layered.Check.Stage1Bridge
import Layered.Check.NameScoping
import Model.Inductive.Collapse

/-!
# Stage worlds of a checked inductive block (M3 §2.5)

A stage of the checked block runs in the physical world after the block's formers are declared.
Its engine results are read in a family-axiom world: the host's environment extended by one axiom
per former (`FormerEv.expEnv`, or `FormerEv.pubEnv` with the primary formers only). A former without
constructor or recursor rows is used by the engine only as a constant of its type, so the stage world
reads each former (a stage head) as an axiom (`Layered.Check.rekindWorld`).

* `keepOfStage`, `stageWorld`: the predecessor cone, the stage heads and the undeclared names of `W`,
  with the heads re-kinded to axioms.
* `derives_stage_world`: a derivation of `W` whose inputs and locals are clean for `keepOfStage`
  replays in `stageWorld` (restriction by `derives_strengthen_stage1`, then `derives_rekind_stage1`).
* `keepClosed_stage`, `knownKept_stage`: the restriction is a closed subworld that keeps the
  resolved `Nat`/`Bool` builtins.
* `stage_world_agrees`, `stage_world_agrees_pub`: the stage world agrees with the family-axiom
  logical world at a host of the cone. The predecessor rows are coupled in `W` with the heads masked
  (`PhysWorldCoupled (maskWorld W (headSet heads))`), since a fresh head may be a fixed spelling.
  Resolved `Nat`/`Bool` heads are excluded: a successful self-declaration of `Nat` or `Bool` gets its
  block evidence from the reserved checks (`builtins.rs`) and not from these worlds.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement (Occurrence BindingTable fixedSpellings)
open Layered.Nbe
open Metalean.Checker.Value (punitEnv)

namespace Layered.Stateful.HostBridge

open Layered.Check (rekindWorld maskWorld Stage1World RekindMotive LocalsSubClosed CleanInputs
  maskForm derives_strengthen_stage1 derives_rekind_stage1)

/-- The stage heads as a predicate on handles. -/
def headSet (heads : List U32) (n : U32) : Bool := heads.contains n

/-- The stage mask: a row of the predecessor cone, a stage head, or a name `W` does not declare. -/
noncomputable def keepOfStage (W : World) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) (heads : List U32) (n : U32) : Bool :=
  keepOfCone C decodeName n || headSet heads n || (W.decl n).isNone

/-- The stage world: `W` restricted to `keepOfStage`, with each stage head read as an axiom. -/
noncomputable def stageWorld (W : World) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) (heads : List U32) : World :=
  rekindWorld (headSet heads) (restrictWorld W (keepOfStage W C decodeName heads))

/-- **Restricted-world transfer of a stage derivation.** A derivation of the stage's physical world
whose inputs and locals are clean for `keepOfStage` replays in `stageWorld`, on the retagged context
and form. The heads are bare formers (`Stage1World`): their constructors are undeclared and no declared
constructor points to them. -/
theorem derives_stage_world {W : World} {C : List Model.Row}
    {decodeName : U32 → Option Model.Name} {heads : List U32} {F_ok : Nat → Prop}
    {Δ Δ₀ : Ctx} {f : Form}
    (hclosed : KeepClosed W (keepOfStage W C decodeName heads))
    (hknown : KnownKept W (keepOfStage W C decodeName heads))
    (hbare : Stage1World (restrictWorld W (keepOfStage W C decodeName heads)) (headSet heads))
    (h : Derives W Δ f)
    (hLoc : LocalsSubClosed (restrictWorld W (keepOfStage W C decodeName heads))
      (fun n => !keepOfStage W C decodeName heads n) F_ok Δ₀ Δ)
    (hin : CleanInputs (restrictWorld W (keepOfStage W C decodeName heads))
      (fun n => !keepOfStage W C decodeName heads n) F_ok f) :
    RekindMotive (headSet heads) (restrictWorld W (keepOfStage W C decodeName heads)) Δ₀
      (maskForm (restrictWorld W (keepOfStage W C decodeName heads))
        (fun n => !keepOfStage W C decodeName heads n) F_ok f) :=
  derives_rekind_stage1 hbare
    (derives_strengthen_stage1 (worldSubClosed_restrict hclosed) (knownClean_restrict hknown)
      h hLoc hin).2

/-- The stage heads' own rows: safe, closed terms whose names are kept, and whose `all` lists name
heads only. A head's listed constructor names are undeclared in `W` itself, hence kept. -/
structure StageHeadsClosed (W : World) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) (heads : List U32) : Prop where
  safe : ∀ h ∈ heads, ∀ d, W.decl h = some d → d.Safe
  noFree : ∀ h ∈ heads, ∀ d, W.decl h = some d → NoFree W.node d.ty
  typeNames : ∀ h ∈ heads, ∀ d, W.decl h = some d → ∀ c, CTermNames W.node d.ty c →
    keepOfStage W C decodeName heads c = true
  strClean : ∀ h ∈ heads, ∀ d, W.decl h = some d → TermHasStr W.node d.ty →
    StringKnownKept W (keepOfStage W C decodeName heads)
  allHeads : ∀ h ∈ heads, ∀ d np ni ctors rec refl nst all res idx, W.decl h = some d →
    d.kind = .Inductive np ni ctors rec refl nst all res idx → ∀ m ∈ all.val, m ∈ heads
  ctorsUndeclared : ∀ h ∈ heads, ∀ d np ni ctors rec refl nst all res idx, W.decl h = some d →
    d.kind = .Inductive np ni ctors rec refl nst all res idx → ∀ c ∈ ctors.val, W.decl c = none

/-- The stage restriction is a closed subworld: the cone by `ConeRefsClosed`, coupled in `W` with
the heads masked, and the heads by `StageHeadsClosed` and `Stage1World`. -/
theorem keepClosed_stage {W : World} {g : GenContextC} {decodeName : U32 → Option Model.Name}
    {C : List Model.Row} {heads : List U32}
    (hc : PhysWorldCoupled (maskWorld W (headSet heads)) g decodeName C)
    (hclosed : ConeRefsClosed C)
    (hstrC : ∀ h r d, r ∈ C → decodeName h = some r.name → W.decl h = some d →
      (TermHasStr W.node d.ty ∨
       (∃ val hints, d.kind = .Definition val hints ∧ TermHasStr W.node val) ∨
       (∃ np ni nm nmin rules k ind rl, d.kind = .Recursor np ni nm nmin rules k ind ∧
         rl ∈ rules.val ∧ TermHasStr W.node rl.rhs)) →
      StringKnownKept W (keepOfStage W C decodeName heads))
    (hheads : StageHeadsClosed W C decodeName heads)
    (hbare : Stage1World (restrictWorld W (keepOfStage W C decodeName heads)) (headSet heads)) :
    KeepClosed W (keepOfStage W C decodeName heads) := by
  let keep := keepOfStage W C decodeName heads
  let masked := maskWorld W (headSet heads)
  have keepCone : ∀ n, keepOfCone C decodeName n = true → keep n = true := by
    intro n h
    simp [keep, keepOfStage, h]
  have keepHead : ∀ n, headSet heads n = true → keep n = true := by
    intro n h
    simp [keep, keepOfStage, h]
  have unmasked : ∀ n d, masked.decl n = some d → headSet heads n = false ∧ W.decl n = some d :=
    fun _ _ hd => Layered.Check.maskWorld_decl_some hd
  have maskRead : ∀ n d, headSet heads n = false → W.decl n = some d → masked.decl n = some d := by
    intro n d h hd
    simpa [masked, maskWorld, h] using hd
  have coneClosed : KeepClosed masked keep := by
    refine keepClosed_of_coneRefsClosed_of_keep hc hclosed keepCone ?_ ?_
    · intro n d hk hd
      obtain ⟨off, read⟩ := unmasked n d hd
      simpa [keep, keepOfStage, off, read] using hk
    · intro n r d hr hname hd hstr
      exact hstrC n r d hr hname (unmasked n d hd).2 hstr
  have headKind : ∀ n d, headSet heads n = true → W.decl n = some d →
      ∃ np ni ctors rec refl nst all res idx, d.kind = .Inductive np ni ctors rec refl nst all res idx := by
    intro n d on hd
    obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, hd', kind, _⟩ := hbare.isIndNoCtor n on
    have read : (restrictWorld W keep).decl n = some d := by
      simpa [restrictWorld, keepHead n on] using hd
    exact ⟨np, ni, ctors, rec, refl, nst, all, res, idx, Option.some.inj (read.symm.trans hd') ▸ kind⟩
  have headMem : ∀ n, headSet heads n = true → n ∈ heads := by
    intro n h
    simpa [headSet] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d m hk hd edge
    cases on : headSet heads n with
    | false =>
      apply coneClosed.rowClosed n d m hk (maskRead n d on hd)
      exact edge.transfer (fun _ read => maskRead n _ on read) (fun _ _ read => read)
    | true =>
      have mem := headMem n on
      obtain ⟨np, ni, ctors, rec, refl, nst, all, res, idx, kind⟩ := headKind n d on hd
      cases edge with
      | ty read names => exact hheads.typeNames n mem _ read m names
      | indCtor read ctorKind ctorMem =>
        have none := hheads.ctorsUndeclared n mem _ _ _ _ _ _ _ _ _ _ read ctorKind m ctorMem
        simp [keepOfStage, none]
      | indAll read allKind allMem =>
        have member := hheads.allHeads n mem _ _ _ _ _ _ _ _ _ _ read allKind m allMem
        exact keepHead m (by simpa [headSet] using member)
      | defVal read _ other _
      | recRuleCtor read other _
      | recRuleRhs read other _ _
      | ctorInduct read other
      | recInduct read other =>
        rw [Option.some.inj (read.symm.trans hd), kind] at other
        cases other
  · intro n d hk hd
    cases on : headSet heads n with
    | false => exact coneClosed.declSafe n d hk (maskRead n d on hd)
    | true => exact hheads.safe n (headMem n on) d hd
  · intro n d hk hd
    cases on : headSet heads n with
    | false => exact coneClosed.declNoFree n d hk (maskRead n d on hd)
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, kind⟩ := headKind n d on hd
      refine ⟨hheads.noFree n (headMem n on) d hd, ?_, ?_⟩
      · intro _ _ other
        rw [kind] at other
        cases other
      · intro _ _ _ _ _ _ _ _ other _
        rw [kind] at other
        cases other
  · intro n d hk hd
    cases on : headSet heads n with
    | false => exact coneClosed.declStrClean n d hk (maskRead n d on hd)
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, _, kind⟩ := headKind n d on hd
      refine ⟨hheads.strClean n (headMem n on) d hd, ?_, ?_⟩
      · intro _ _ other
        rw [kind] at other
        cases other
      · intro _ _ _ _ _ _ _ _ other
        rw [kind] at other
        cases other

/-- The resolved `Nat`/`Bool` builtins of `W` are kept: a declared one is safe, so it is a cone
row or a head. -/
theorem knownKept_stage {W : World} {g : GenContextC} {decodeName : U32 → Option Model.Name}
    {C : List Model.Row} {heads : List U32}
    (hc : PhysWorldCoupled (maskWorld W (headSet heads)) g decodeName C) :
    KnownKept W (keepOfStage W C decodeName heads) := by
  have promote : ∀ n, (keepOfCone C decodeName n ||
      ((maskWorld W (headSet heads)).decl n).isNone) = true →
      keepOfStage W C decodeName heads n = true := by
    intro n h
    cases on : headSet heads n with
    | false => simpa [maskWorld, keepOfStage, on] using h
    | true => simp [keepOfStage, on]
  obtain ⟨nat, zero, succ, yes, no⟩ := knownKept_of_coupled hc
  exact ⟨fun n h => promote n (nat n h), fun n h => promote n (zero n h),
    fun n h => promote n (succ n h), fun n h => promote n (yes n h), fun n h => promote n (no n h)⟩

/-- The reserved spellings `stage_world_agrees` excludes as head targets. A `Nat` or `Bool` former
needs constructor support for `reservedBuiltins` that a stage does not have yet; a head spelled as one
of the four reserved constructors would give a literal or native result support the predecessor world
lacks. Successful reserved validation rules out the latter. -/
def reservedSpellings : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false]

/-- **Stage world agreement, expanded formers.** At a host `(P, ν)` of the predecessor cone `C`,
the stage world with heads `headOf` (primary formers, then the auxiliary formers of the registry)
agrees with the family-axiom world `fe.expEnv` read through `expAxRoles`. The binding table resolves
exactly the kept cone rows and the heads, each at its own occurrence, and reads a cone row at its
renamed name and the `j`-th head at `expNamesFn b syn priv j`. `b` is the block at the host.

The head premises: the heads are distinct safe bare formers outside the cone, a primary head decodes to
the host block's former name under `ν`, and each head's type reads as the former type `fe.A j` over
the block's universe parameters, mentioning only cone rows, with its literal support in the cone. -/
theorem stage_world_agrees {P : Model.Pred} {ν : Model.Renaming} {W : World} {g : GenContextC}
    {K : U32 → Prop} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {b : Model.BlockDecl} {syn : Model.BlockSyn b}
    {fe : Leap.SessionTheory.FormerEv P.E syn.universes.length (b.types.length + syn.registry.length)}
    {hprimNd : (b.types.map (·.sig.name)).Nodup}
    {priv : Nat → Model.Name} {hprivInj : Function.Injective priv}
    {hprivFresh : ∀ a, priv a ∉ P.rows.map (·.name) ∧ priv a ∉ Model.blockRowNames b syn}
    {hnamesFresh : ∀ n ∈ Model.blockRowNames b syn, n ∉ P.rows.map (·.name)}
    {hnd : syn.universes.Nodup}
    {headOf : Fin (b.types.length + syn.registry.length) → U32}
    {ps : List U32} {hpsnd : ps.Nodup} {u p : Bool}
    (hc : PhysWorldCoupled (maskWorld W (headSet (List.ofFn headOf))) g decodeName C)
    (hHosts : Model.Hosts P ν C) (hClosed : ConeRefsClosed C)
    (hNatVer : ConeNativeVerified P ν (maskWorld W (headSet (List.ofFn headOf))) g decodeName C hc)
    (hheadInj : Function.Injective headOf)
    (hheadSafe : ∀ j d, W.decl (headOf j) = some d → d.Safe)
    (hheadsOut : ∀ j, keepOfCone C decodeName (headOf j) = false)
    (hpubName : ∀ s : Fin b.types.length, ∃ nm,
      decodeName (headOf (Fin.castAdd syn.registry.length s)) = some nm ∧
      ν.f nm = (b.types[s]).sig.name)
    (hreserved : ∀ sp ∈ reservedSpellings, ∀ j, g.resolve sp ≠ some (headOf j))
    (hbare : Stage1World (restrictWorld W (keepOfStage W C decodeName (List.ofFn headOf)))
      (headSet (List.ofFn headOf)))
    (hheadTypes : ∀ j d, W.decl (headOf j) = some d →
      d.params.map decodeName = syn.universes.map some ∧
      ∃ t : Model.Term,
        PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d.ty t ∧
        (∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm) ∧ t.LevelsIn syn.universes ∧
        (TermHasNatTree t → NatLitInCone (maskWorld W (headSet (List.ofFn headOf))) g C decodeName) ∧
        (∀ text, TermHasString text t →
          StrLitHeadsInCone (maskWorld W (headSet (List.ofFn headOf))) g C decodeName text) ∧
        Model.CertReads P.E P.ρ syn.universes hnd .nil (fun _ => none) (t.rename ν) (fe.A j)) :
    ∃ B : BindingTable fe.expEnv
        (Model.axPre P.pre fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)),
      (∀ n, B.resolve n =
        if keepOfCone C decodeName n || headSet (List.ofFn headOf) n then some (handleOcc n)
        else none) ∧
      (∀ n r, r ∈ C → decodeName n = some r.name →
        B.coord (handleOcc n) =
          (Model.expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh).coord (ν.f r.name)) ∧
      (∀ j, B.coord (handleOcc (headOf j)) =
        (Model.expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh).coord
          (Model.expNamesFn b syn priv j)) ∧
      (∀ sp, B.support sp = (g.resolve sp).bind fun h => B.resolve h) ∧
      (∀ {ι} (η : Head _ (.inductive ι)), B.indDecor η =
        (Model.expAxRoles P fe hprimNd priv hprivInj hprivFresh hnamesFresh).indDecor η) ∧
      WorldAgreesC (stageWorld W C decodeName (List.ofFn headOf)) g K
        { ζ := _
          E := fe.expEnv
          hE := Leap.SessionTheory.FormerEv.expEnv_envWF P.wf fe
          pre := Model.axPre P.pre fe.A (b.types.length + syn.registry.length) (Nat.le_refl _)
          B := B
          nodes := nodesOfWorld W
          srcLevels := srcLevelsOfWorld W
          ps := ps
          hnodup := hpsnd
          unsafe_ := u
          partial_ := p } := by
  sorry

/-- **Stage world agreement, primary formers.** The same agreement with the primary formers only,
read in `fe.pubEnv` through `pubAxRoles` (the stages after nested restoration). -/
theorem stage_world_agrees_pub {P : Model.Pred} {ν : Model.Renaming} {W : World} {g : GenContextC}
    {K : U32 → Prop} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {b : Model.BlockDecl} {syn : Model.BlockSyn b}
    {fe : Leap.SessionTheory.FormerEv P.E syn.universes.length (b.types.length + syn.registry.length)}
    {hprimNd : (b.types.map (·.sig.name)).Nodup}
    {hnamesFresh : ∀ n ∈ Model.blockRowNames b syn, n ∉ P.rows.map (·.name)}
    {hnd : syn.universes.Nodup}
    {headOf : Fin b.types.length → U32}
    {ps : List U32} {hpsnd : ps.Nodup} {u p : Bool}
    (hc : PhysWorldCoupled (maskWorld W (headSet (List.ofFn headOf))) g decodeName C)
    (hHosts : Model.Hosts P ν C) (hClosed : ConeRefsClosed C)
    (hNatVer : ConeNativeVerified P ν (maskWorld W (headSet (List.ofFn headOf))) g decodeName C hc)
    (hheadInj : Function.Injective headOf)
    (hheadSafe : ∀ s d, W.decl (headOf s) = some d → d.Safe)
    (hheadsOut : ∀ s, keepOfCone C decodeName (headOf s) = false)
    (hpubName : ∀ s : Fin b.types.length, ∃ nm,
      decodeName (headOf s) = some nm ∧ ν.f nm = (b.types[s]).sig.name)
    (hreserved : ∀ sp ∈ reservedSpellings, ∀ s, g.resolve sp ≠ some (headOf s))
    (hbare : Stage1World (restrictWorld W (keepOfStage W C decodeName (List.ofFn headOf)))
      (headSet (List.ofFn headOf)))
    (hheadTypes : ∀ s d, W.decl (headOf s) = some d →
      d.params.map decodeName = syn.universes.map some ∧
      ∃ t : Model.Term,
        PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d.ty t ∧
        (∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm) ∧ t.LevelsIn syn.universes ∧
        (TermHasNatTree t → NatLitInCone (maskWorld W (headSet (List.ofFn headOf))) g C decodeName) ∧
        (∀ text, TermHasString text t →
          StrLitHeadsInCone (maskWorld W (headSet (List.ofFn headOf))) g C decodeName text) ∧
        Model.CertReads P.E P.ρ syn.universes hnd .nil (fun _ => none) (t.rename ν)
          (fe.A (Fin.castAdd syn.registry.length s))) :
    ∃ B : BindingTable fe.pubEnv
        (Model.axPre P.pre (fun s : Fin b.types.length => fe.A (Fin.castAdd syn.registry.length s))
          b.types.length (Nat.le_refl _)),
      (∀ n, B.resolve n =
        if keepOfCone C decodeName n || headSet (List.ofFn headOf) n then some (handleOcc n)
        else none) ∧
      (∀ n r, r ∈ C → decodeName n = some r.name →
        B.coord (handleOcc n) = (Model.pubAxRoles P fe hprimNd hnamesFresh).coord (ν.f r.name)) ∧
      (∀ s, B.coord (handleOcc (headOf s)) =
        (Model.pubAxRoles P fe hprimNd hnamesFresh).coord ((b.types[s]).sig.name)) ∧
      (∀ sp, B.support sp = (g.resolve sp).bind fun h => B.resolve h) ∧
      (∀ {ι} (η : Head _ (.inductive ι)), B.indDecor η =
        (Model.pubAxRoles P fe hprimNd hnamesFresh).indDecor η) ∧
      WorldAgreesC (stageWorld W C decodeName (List.ofFn headOf)) g K
        { ζ := _
          E := fe.pubEnv
          hE := Leap.SessionTheory.FormerEv.pubEnv_envWF P.wf fe
          pre := Model.axPre P.pre (fun s : Fin b.types.length => fe.A (Fin.castAdd syn.registry.length s))
            b.types.length (Nat.le_refl _)
          B := B
          nodes := nodesOfWorld W
          srcLevels := srcLevelsOfWorld W
          ps := ps
          hnodup := hpsnd
          unsafe_ := u
          partial_ := p } := by
  sorry

end Layered.Stateful.HostBridge
