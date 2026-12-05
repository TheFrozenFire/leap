module

public import ModuleTheory.StepTransport
public import ModuleTheory.InductiveDenotes

/-! # Transport of positional block correspondence -/

@[expose] public section

namespace Leap.ModuleTheory

open CategoryTheory Metalean Metalean.Checker.Value Layered.Check Leap.EndStatement Leap.SessionTheory

set_option autoImplicit false

theorem ctorCount_reloc (ρ : Reloc) (types : List (SubmittedFormer Nat)) :
    ctorCount (types.map (SubmittedFormer.reloc ρ)) = ctorCount types := by
  have count (start : Nat) :
      (types.map (SubmittedFormer.reloc ρ)).foldl (fun k a => k + a.constructors.length) start =
        types.foldl (fun k a => k + a.constructors.length) start := by
    induction types generalizing start with
    | nil => rfl
    | cons hd tail ih =>
      simp only [List.map_cons, List.foldl_cons, SubmittedFormer.reloc, List.length_map]
      exact ih _
  exact count 0

def recursorOrdinal {ι : IndSig} (types : List (SubmittedFormer Nat)) (sort : ι.SortIdx) : Nat :=
  match sort with
  | .inl s => recrOrd types s.val
  | .inr a => auxRecrOrd types a.val

theorem recursorOrdinal_reloc (ρ : Reloc) {ι : IndSig} (types : List (SubmittedFormer Nat))
    (sort : ι.SortIdx) :
    recursorOrdinal (types.map (SubmittedFormer.reloc ρ)) sort = recursorOrdinal types sort := by
  cases sort <;> simp only [recursorOrdinal, recrOrd, auxRecrOrd, List.length_map, ctorCount_reloc]

theorem blockRoles_reloc {ζs ζt : Sigs} {ι : IndSig} (r : HeadRen ζs ζt)
    (η : Head ζs (.inductive ι)) (occ : Nat → Placement) (φ : Placement → Placement)
    (types : List (SubmittedFormer Nat)) (ρ : Reloc) :
    (blockRoles η occ types).map (fun p => (φ p.1, roleCoordMapHead r p.2)) =
      blockRoles (r.apply η) (φ ∘ occ) (types.map (SubmittedFormer.reloc ρ)) := by
  simp only [blockRoles, List.map_append, List.map_map, List.map_flatMap, List.length_map,
    ctorCount_reloc, ← List.map_take, Function.comp_def, roleCoordMapHead]

private theorem aritySort {ζ : Sigs} {u v n : Nat} (h : u = v) (l : Level u) :
    arityExpr h (.sort l : Expr ζ u n) = .sort (arityLevel h l) := by
  cases h
  rfl

private theorem arityParam {u v i : Nat} (h : u = v) (hi : i < u) :
    arityLevel h (.param ⟨i, hi⟩) = .param ⟨i, h ▸ hi⟩ := by
  cases h
  rfl

private theorem arityZero {u v : Nat} (h : u = v) :
    arityLevel h (.zero : Level u) = .zero := by
  cases h
  rfl

private theorem ruleTypeArity {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {u v : Nat} (h : u = v)
    (ls : Fin ι.nlevels → Level u) (l : Level u) (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    arityExpr h (publicRuleRedexPiType E η ls l d s c) =
      publicRuleRedexPiType E η (fun i => arityLevel h (ls i)) (arityLevel h l) d s c := by
  cases h
  rfl

/-- The positional correspondence uses the actual recursor rows and their
signature and rule tables. The auxiliary catalogue is carried by the
renumbered structural denotation of the block. -/
theorem positionalCorresp_placed {ζs ζt : Sigs} {Es : Env ζs} {Et : Env ζt}
    {r : HeadRen ζs ζt} (env : EnvMap Es Et r) (wf : EnvWF Et)
    {ι : IndSig} {I : Inductive ζs ι}
    {preS : punitEnv.as ⟶ (Es.snoc (.inductive I)).as}
    {preT : punitEnv.as ⟶ (Et.snoc (.inductive (inductiveMapHead r I))).as}
    {BS : RecSite → BindingTable Nat (Es.snoc (.inductive I)) preS}
    {BT : RecSite → BindingTable Nat (Et.snoc (.inductive (inductiveMapHead r I))) preT}
    {decor : IndBlockDecor (Es.snoc (.inductive I)) .here}
    {ρ : Reloc} {params : Nat} {types : List (SubmittedFormer Nat)}
    {beforeS beforeT afterS afterT : Cells Nat} {rowsS rowsT : List (Nat × RowView Nat)}
    (rowCount : rowsT.length = rowsS.length)
    (placed : ∀ (i key : Nat) row, rowsS[i]? = some (key, row) →
      ∃ (targetKey : Nat) (target : RowView Nat),
        rowsT[i]? = some (targetKey, target) ∧ RowPlaced afterS afterT ρ row target ∧
        (row.params.map ρ.name).Nodup)
    (signature : ∀ (s : ι.SortIdx) key row, rowsS[recursorOrdinal types s]? = some (key, row) →
      TreeBindingsPlaced afterS ρ row.ty (BS (.sig (sortMember ι s))) (BT (.sig (sortMember ι s)))
        (r.liftSelf (.inductive ι)))
    (ruleBindings : ∀ (s : ι.SortIdx) key row np ni nm nn rules flag owner,
      rowsS[recursorOrdinal types s]? = some (key, row) →
      row.kind = .recursor np ni nm nn rules flag owner →
      ∀ (c : Nat) rule, rules[c]? = some rule →
        TreeBindingsPlaced afterS ρ rule.rhs (BS (.rhsAll (sortMember ι s) c)) (BT (.rhsAll (sortMember ι s) c))
          (r.liftSelf (.inductive ι)))
    (src : PositionalIndCorrespAt id Es I BS decor params types beforeS rowsS afterS) :
    PositionalIndCorrespAt id Et (inductiveMapHead r I) BT
      (indBlockDecorMapHead (r.liftSelf (.inductive ι)) decor)
      params (types.map (SubmittedFormer.reloc ρ)) beforeT rowsT afterT := by
  let J := inductiveMapHead r I
  let extended := r.liftSelf (.inductive ι)
  have mapped : EnvMap (Es.snoc (.inductive I)) (Et.snoc (.inductive J)) extended :=
    EnvMap.snoc (e₁ := .inductive I) (e₂ := .inductive J) env rfl
  have targetWF := inductiveBlockWF_mapHead env src.wf
  have targetEnvWF : EnvWF (Et.snoc (.inductive J)) := .snoc wf (.inductive targetWF)
  refine ⟨targetWF, by simpa only [List.length_map] using src.nsortsEq, src.nparamsEq,
    by simpa only [rowCount, ctorCount_reloc] using src.roleCountEq, ?_, ?_⟩
  · obtain ⟨k, ctorSize, indexSize, denotes, levels, paramCount, auxCount, sorts⟩ := src.kIndDenotes
    have moved := kInductive_renumbered mapped denotes
    rw [← mapped.get_block] at moved
    refine ⟨k.renumber extended.pos, by simpa only [KInductive.renumber, Array.size_map, List.length_map] using ctorSize,
      by simpa only [KInductive.renumber, Array.size_map, List.length_map] using indexSize,
      moved, levels, by simpa only [KInductive.renumber, Array.size_map] using paramCount,
      by simpa only [KInductive.renumber, Array.size_map] using auxCount, ?_⟩
    intro s
    simpa only [KInductive.renumber, Array.getElem_map, Array.size_map, List.getElem_map,
      SubmittedFormer.reloc, List.length_map] using sorts s
  · intro s
    obtain ⟨name, row, np, ni, nm, nn, rules, flag, owner, ps, nd, onlyProp, len, ruleLen, found,
      safe, rowParams, kind, nParams, nIndices, nMotives, nMinors, sigRead, rhsRead⟩ := src.recursorRulesTyped s
    have foundAt : rowsS[recursorOrdinal types s]? = some (name, row) := found
    obtain ⟨targetName, target, targetAt, rowPlaced, targetNd⟩ := placed _ _ _ foundAt
    rw [rowParams] at targetNd
    let ps' := ps.map ρ.name
    let hlen : ps.length = ps'.length := (List.length_map _).symm
    have len' : ps'.length = (if onlyProp then ι.nlevels else ι.nlevels + 1) := hlen.symm.trans len
    have found' : rowsT[recursorOrdinal (types.map (SubmittedFormer.reloc ρ)) s]? = some (targetName, target) :=
      recursorOrdinal_reloc ρ types s ▸ targetAt
    have safe' : target.Safe := by
      simpa only [RowView.Safe, rowPlaced.unsafeFlag, rowPlaced.partialFlag] using safe
    have kind' : target.kind = .recursor np ni nm nn (rules.map (RuleView.reloc ρ)) flag (ρ.decl owner) := by
      rw [rowPlaced.kind, kind]
      rfl
    refine ⟨targetName, target, np, ni, nm, nn, rules.map (RuleView.reloc ρ), flag, ρ.decl owner, ps',
      targetNd, onlyProp, len', by simpa only [List.length_map] using ruleLen,
      found', safe', rowPlaced.params.trans (congrArg (List.map ρ.name) rowParams),
      kind', nParams, nIndices, nMotives, nMinors, ?_, ?_⟩
    · obtain ⟨type, level, read⟩ := sigRead
      have tree := rowPlaced.trees row.ty (by simp [RowView.termRoots])
      have typed := typedRead_placed mapped targetEnvWF (Ξ := .nil) tree (signature s name row foundAt)
        targetNd (by constructor) read
      refine ⟨arityExpr hlen (type.mapHead extended), arityLevel hlen level, ?_⟩
      simpa only [localTeleMapHead, arityTele_nil, Expr.mapHead, aritySort, rowPlaced.ty] using typed
    · dsimp only at rhsRead ⊢
      intro c
      let rule := rules[c.val]'(by omega)
      have ruleAt : rules[c.val]? = some rule := List.getElem?_eq_getElem _
      have root : rule.rhs ∈ RowView.termRoots row := by
        simp only [RowView.termRoots, kind, List.mem_cons, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨rule, List.getElem_mem _, rfl⟩)
      obtain ⟨fields, rhs, read⟩ := rhsRead c
      refine ⟨by simpa only [List.getElem_map, RuleView.reloc] using fields,
        arityExpr hlen (rhs.mapHead extended), ?_⟩
      have typed := typedRead_placed mapped targetEnvWF (Ξ := .nil) (rowPlaced.trees rule.rhs root)
        (ruleBindings s name row _ _ _ _ _ _ _ foundAt kind c.val rule ruleAt) targetNd (by constructor) read
      simp only [localTeleMapHead, arityTele_nil, publicRuleRedexPiType_mapHead mapped, ruleTypeArity,
        List.getElem_map, RuleView.reloc] at typed ⊢
      dsimp only [extended, J, HeadRen.liftSelf] at typed ⊢
      by_cases h : onlyProp = true <;>
        simp only [h, Bool.false_eq_true, dite_true, dite_false, arityZero, arityParam, rule, ps'] at typed ⊢
      all_goals exact typed

/-- The extension square and coverage of the target's new head force
the extended morphism to be the lifting of the predecessor morphism. -/
theorem ExtAt.snocHeadRen {Ws₀ Ws₁ Wt₀ Wt₁ : TWorld} {φ : Placement → Placement}
    {m : WMor Ws₀ Wt₀ φ} {m₁ : WMor Ws₁ Wt₁ φ}
    {exts : Ws₀.E.as ⟶ Ws₁.E.as} {extt : Wt₀.E.as ⟶ Wt₁.E.as} {added}
    (moved : ExtAt m exts added Wt₁ extt m₁) {sig : Sig} {e : Entry Ws₀.ζ sig}
    (sourceSig : Ws₁.ζ = Ws₀.ζ.snoc sig) (sourceEnv : HEq Ws₁.E (Ws₀.E.snoc e))
    (targetSig : Wt₁.ζ = Wt₀.ζ.snoc sig)
    (targetEnv : HEq Wt₁.E (Wt₀.E.snoc (entryMapHead m.ρ e))) :
    HEq m₁.ρ (m.ρ.liftSelf sig) := by
  obtain ⟨seedS, ζs, baseS, es, fromS, aboveS, coordsS, decorS, injS, privS⟩ := Ws₁
  obtain ⟨seedT, ζt, baseT, et, fromT, aboveT, coordsT, decorT, injT, privT⟩ := Wt₁
  dsimp only at sourceSig targetSig sourceEnv targetEnv
  subst ζs ζt
  have esAt := eq_of_heq sourceEnv
  have etAt := eq_of_heq targetEnv
  subst es et
  have sourceStep : exts = Env.Prefix.step .refl := envPrefix_eq _ _
  have targetStep : extt = Env.Prefix.step .refl := envPrefix_eq _ _
  subst exts extt
  have old {k : Sig} (η : Head Ws₀.ζ k) :
      m₁.ρ.apply (.there η) = .there (m.ρ.apply η) := moved.1 η
  have new : m₁.ρ.apply (Head.here : Head (Ws₀.ζ.snoc sig) sig) = .here := by
    rcases moved.2.2.1 (Head.here : Head (Wt₀.ζ.snoc sig) sig) with ⟨η, absent⟩ | ⟨η, seen, _⟩
    · cases absent
    · cases η with
      | here => exact seen.symm
      | there η =>
        have distinct : (Head.here : Head (Wt₀.ζ.snoc sig) sig) ≠ .there (m.ρ.apply η) := by
          intro impossible
          cases impossible
        exact (distinct (seen.trans (old η))).elim
  apply heq_of_eq
  ext _ η
  cases η with
  | here => exact new
  | there η => exact old η

private theorem apply_cast_here {ζs ζt ζs' ζt' : Sigs} {sig : Sig}
    {r : HeadRen ζs ζt} {r' : HeadRen ζs' ζt'}
    (source : ζs' = ζs.snoc sig) (target : ζt' = ζt.snoc sig) (lifted : HEq r' (r.liftSelf sig)) :
    r'.apply (source ▸ Head.here : Head ζs' sig) = (target ▸ Head.here : Head ζt' sig) := by
  subst ζs' ζt'
  cases lifted
  rfl

/-- Extending the receiver for a block creates the mapped entry and installs
the relocated public block roles in the receiver's binding table. -/
theorem blockExtension_placed {Ws₀ Ws₁ Wt₀ : TWorld} {φ : Placement → Placement}
    (m : WMor Ws₀ Wt₀ φ) {ι : IndSig} {I : Inductive Ws₀.ζ ι}
    (sourceSig : Ws₁.ζ = Ws₀.ζ.snoc (.inductive ι))
    (sourceEnv : HEq Ws₁.E (Ws₀.E.snoc (.inductive I)))
    {occ : Nat → Placement} {types : List (SubmittedFormer Nat)} (ρ : Reloc)
    {exts ext : Ws₀.E.as ⟶ Ws₁.E.as} {added : List (Placement × RoleCoord (ζ := Ws₁.ζ))}
    (sourceBinds : BindingsExtendT Ws₀ Ws₁ ext (blockRoles (sourceSig ▸ Head.here) occ types))
    (binds : BindingsExtendT Ws₀ Ws₁ exts added)
    (reflect : ∀ {i} (η : Head Ws₀.ζ (.inductive i)) d₁, Ws₁.indDecor (η.map exts.sigs) = some d₁ →
      ∃ d₀, Ws₀.indDecor η = some d₀ ∧ d₁ = d₀.map exts)
    (vacant : ∀ p ∈ added, Wt₀.coord (φ p.1) = none)
    (places : ∀ {p q : Placement × RoleCoord (ζ := Ws₁.ζ)}, p ∈ added → q ∈ added →
      φ p.1 = φ q.1 → p.1 = q.1)
    (wf : EnvWF Wt₀.E) (blockWF : InductiveBlockWF Ws₀.E I) :
    ∃ Wt₁, EnvWF Wt₁.E ∧
      ∃ (targetSig : Wt₁.ζ = Wt₀.ζ.snoc (.inductive ι))
        (_ : HEq Wt₁.E (Wt₀.E.snoc (.inductive (inductiveMapHead m.ρ I))))
        (extt : Wt₀.E.as ⟶ Wt₁.E.as) (m₁ : WMor Ws₁ Wt₁ φ),
        ExtAt m exts added Wt₁ extt m₁ ∧
        BindingsExtendT Wt₀ Wt₁ extt
          (blockRoles (targetSig ▸ Head.here) (φ ∘ occ) (types.map (SubmittedFormer.reloc ρ))) := by
  have same := bindings_members binds sourceBinds
  obtain ⟨Wt₁, ⟨extt, m₁, moved⟩, hWF, targetSig, targetEnv⟩ :=
    ext_exists_snoc m sourceSig sourceEnv binds
      (fun p hp => (blockRoles_entryIndex ((same p).mp hp)).trans (cast_here_position sourceSig))
      reflect vacant places wf (.inductive blockWF)
  have headAt := apply_cast_here sourceSig targetSig (moved.snocHeadRen sourceSig sourceEnv targetSig targetEnv)
  have mapped := moved.2.1
  have sameMap : ∀ p, p ∈ added.map (fun q => (φ q.1, roleCoordMapHead m₁.ρ q.2)) ↔
      p ∈ (blockRoles (sourceSig ▸ Head.here) occ types).map (fun q => (φ q.1, roleCoordMapHead m₁.ρ q.2)) := by
    intro p
    simp only [List.mem_map, same]
  have targetRoles := bindingsExtend_congr sameMap mapped
  rw [blockRoles_reloc, headAt] at targetRoles
  exact ⟨Wt₁, hWF, targetSig, targetEnv, extt, m₁, moved, targetRoles⟩

end Leap.ModuleTheory
