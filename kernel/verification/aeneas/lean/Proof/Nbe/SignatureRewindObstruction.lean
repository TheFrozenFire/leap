import Proof.Inductive.RewindInterfaces
import Proof.Nbe.StoredSyntax

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem step_pi_false {W Δ d σ b v}
    (h : Derives W Δ (.step (.pi d σ b) v)) : False := by
  cases h

private theorem whnf_pi {W Δ d σ b v}
    (h : Derives W Δ (.whnf (.pi d σ b) v)) : v = .pi d σ b := by
  cases h with
  | whnfRefl => rfl
  | whnfStep h _ => exact (step_pi_false h).elim

private theorem step_opaque_false {W Δ n us es v}
    (h : Derives W Δ (.step (.neutral (.const n us .Opaque) es) v)) : False := by
  cases h with
  | stepQuot classes _ _ _ _ _ _ _ _ => rcases classes with h | h <;> cases h

private theorem whnf_opaque {W Δ n us es v}
    (h : Derives W Δ (.whnf (.neutral (.const n us .Opaque) es) v)) :
    v = .neutral (.const n us .Opaque) es := by
  cases h with
  | whnfRefl => rfl
  | whnfStep h _ => exact (step_opaque_false h).elim

private theorem eval_missing_level {W Δ σ e j v}
    (node : W.node e = some (.Sort j)) (missing : W.level j = none)
    (h : Derives W Δ (.eval σ e v)) : False := by
  cases h <;> simp_all

private theorem opaque_type_missing {W Δ p info j us τ}
    (declared : W.decl p = some info) (node : W.node info.ty = some (.Sort j))
    (missing : W.level j = none)
    (h : Derives W Δ (.vtype .io (.neutral (.const p us .Opaque) []) τ)) : False := by
  obtain ⟨_, head⟩ := VTypeD.constNil_inv h
  cases head with
  | headConst found _ _ typed =>
    cases Option.some.inj (found.symm.trans declared)
    cases typed with
    | constType found _ evaluated =>
      cases Option.some.inj (found.symm.trans declared)
      exact eval_missing_level node missing evaluated

private theorem opaque_level_missing {W Δ p info j us u}
    (declared : W.decl p = some info) (node : W.node info.ty = some (.Sort j))
    (missing : W.level j = none)
    (h : Derives W Δ (.level (.neutral (.const p us .Opaque) []) u)) : False := by
  cases h with
  | levelSort whnf => cases whnf_opaque whnf
  | levelPi whnf isPi _ _ _ _ _ _ =>
    cases whnf_opaque whnf
    exact isPi
  | levelNeutral whnf typed _ =>
    cases whnf_opaque whnf
    exact opaque_type_missing declared node missing typed

private theorem tele_index {W Δ T j k} (h : Derives W Δ (.teleArg T j k)) : j ≤ k := by
  generalize equal : Form.teleArg T j k = f at h
  induction h generalizing T j k <;> cases equal
  case teleHere => omega
  case teleNext ih => have := ih rfl; omega

private theorem eval_const_opaque {W Δ σ e p info v}
    (declared : W.decl p = some info) (kind : info.kind = .Axiom)
    (node : W.node e = some (.Const p none))
    (h : Derives W Δ (.eval σ e v)) : v = .neutral (.const p [] .Opaque) [] := by
  cases h <;> simp_all [World.ClassFits, World.cls, classOf, World.args, universeIds]

/-- A signature whose proposition's type refers to an absent universe has no proof-argument certificate. -/
theorem signatureArgument_missing_level {W Δ n fnInfo p propInfo dom body j}
    (declared : W.decl n = some fnInfo)
    (fnNode : W.node fnInfo.ty = some (.Pi dom body))
    (propDeclared : W.decl p = some propInfo) (propKind : propInfo.kind = .Axiom)
    (domNode : W.node dom = some (.Const p none))
    (propNode : W.node propInfo.ty = some (.Sort j)) (missing : W.level j = none)
    (h : Derives W Δ (.sigArg n 0)) : False := by
  cases h with
  | sigArg found typed tele =>
    cases Option.some.inj (found.symm.trans declared)
    cases typed with
    | constType found _ evaluated =>
      cases Option.some.inj (found.symm.trans declared)
      cases evaluated <;> simp_all only [Option.some.injEq, expr_ast.Node.Pi.injEq, reduceCtorEq]
      case pi captured =>
        rcases fnNode with ⟨rfl, rfl⟩
        cases tele with
        | teleNext _ _ _ _ _ _ next => have := tele_index next; omega
        | teleHere whnf isPi domain level zero =>
          cases whnf_pi whnf
          cases domain with
          | domPi evaluated =>
            have value := eval_const_opaque propDeclared propKind domNode evaluated
            rw [value] at level
            exact opaque_level_missing propDeclared propNode missing level



namespace RewindShadow

/-- A frozen view can carry syntax that its recorded arena does not contain. -/
def nodes (p j : U32) : List expr_ast.Node :=
  [.Pi 2#u32 3#u32, .Sort j, .Const p none, .Sort 0#u32]

def node (W : World) (p j : U32) (e : U32) : Option expr_ast.Node :=
  if e.val < 4 then (nodes p j)[e.val]? else W.node e

def world (W : World) (p j : U32) : World := {W with node := node W p j}

def engine (en : nbe.Engine) (p j : U32) (bound : 4 ≤ en.nodes.val.length) : nbe.Engine :=
  {en with nodes := Slice.from (nodes p j ++ en.nodes.val.drop 4) (by
    have := en.nodes.property
    simp only [List.length_append, nodes, List.length_cons, List.length_nil, List.length_drop]
    omega)}

private theorem small_index {p j e : U32} (small : e.val < 4) :
    ((nodes p j)[e.val]?).isSome := by
  exact Option.isSome_iff_exists.mpr ⟨_,
    List.getElem?_eq_some_iff.mpr ⟨by simpa [nodes] using small, rfl⟩⟩

/-- Replacing a frozen view preserves structural matching when the shadow syntax has declaration universe support. -/
theorem matching {W names en p j} (matched : StructuralWorldMatches W names en)
    (bound : 4 ≤ en.nodes.val.length) (support : DeclarationUniverseSupport (world W p j)) :
    StructuralWorldMatches (world W p j) names (engine en p j bound) := by
  refine {matched with terms := ?_, declarationUniverses := support}
  intro view e value hv called
  cases Result.ok_injective hv
  dsimp only [world]
  unfold nbe.View.node at called
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq] at called
  by_cases small : e.val < 4
  · have within : e.val < (nodes p j).length := by simpa [nodes] using small
    have lookup : (engine en p j bound).nodes.val[e.val]? = (nodes p j)[e.val]? := by
      simp only [engine, Slice.from_val, List.getElem?_append_left within]
    rw [lookup] at called
    obtain ⟨value', found⟩ := Option.isSome_iff_exists.mp (small_index small)
    rw [found] at called
    cases Result.ok_injective called
    simp only [node, small, ↓reduceIte, found]
  · have outside : (nodes p j).length ≤ e.val := by simpa [nodes] using Nat.le_of_not_gt small
    have lookup : (engine en p j bound).nodes.val[e.val]? = en.nodes.val[e.val]? := by
      simp only [engine, Slice.from_val, List.getElem?_append_right outside,
        List.getElem?_drop]
      congr 1
      simp only [nodes, List.length_cons, List.length_nil]
      omega
    rw [lookup] at called
    have original : nbe.View.node
        ⟨en.t, en.s, en.nodes, en.meta, en.env, en.locals.deref, en.known⟩ e = ok value := by
      simpa only [nbe.View.node, lift, bind_ok, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq, engine] using called
    simpa only [node, small, ↓reduceIte] using matched.terms _ e value rfl original

/-- The shadow view remains closed under expression children. -/
theorem closed {W p j} (closed : W.Closed) : (world W p j).Closed := by
  intro e value found child member
  change node W p j e = some value at found
  change (node W p j child).isSome
  by_cases small : e.val < 4
  · have cases : e.val = 0 ∨ e.val = 1 ∨ e.val = 2 ∨ e.val = 3 := by omega
    rcases cases with cases | cases | cases | cases
    all_goals simp [node, nodes, cases] at found
    all_goals cases found
    all_goals simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [node, nodes]
  · have original : W.node e = some value := by simpa only [node, small, ↓reduceIte] using found
    by_cases childSmall : child.val < 4
    · simpa only [node, childSmall, ↓reduceIte] using small_index childSmall
    · simpa only [node, childSmall, ↓reduceIte] using closed e value original child member


/-- Recorded arena syntax excludes the shadow view: its first node is a Π, whereas the source record stores a sort there. -/
theorem not_syntaxStored {W p j level}
    (recorded : (arenaData W.terms.scope.nodes)[0]? = some (.Sort level)) :
    ¬ (world W p j).SyntaxStored := by
  intro stored
  have first := stored 0#u32
  change node W p j 0#u32 = (arenaData W.terms.scope.nodes)[0]? at first
  simp [node, nodes, recorded] at first

/-- A scratch world can contain a universe interpretation absent from the frozen view. -/
def completed (W : World) (j : U32) : World :=
  {W with level := fun k => if k = j then some Lvl.zero else W.level k}

theorem completed_extends {W j} (missing : W.level j = none) : WorldExtends W (completed W j) where
  node _ _ h := h
  level k u h := by
    dsimp only [completed]
    split
    · next same => subst k; rw [missing] at h; cases h
    · exact h
  decl _ _ h := h
  known := rfl
  natOp := fun _ _ => rfl
  authorized _ h := h

/-- The shadow signature obtains its proof-argument bit when scratch supplies the missing universe. -/
theorem completed_argument {W n fnInfo p propInfo j table}
    (declared : W.decl n = some fnInfo) (fnType : fnInfo.ty = 0#u32)
    (propDeclared : W.decl p = some propInfo) (propType : propInfo.ty = 1#u32)
    (propParams : propInfo.params = []) :
    Evidence (completed (world W p j) j) table .independent (.sigArg n 0) := by
  intro Δ _ _
  let V := completed (world W p j) j
  let σ := CEnv.root fnInfo.params (paramLevels fnInfo.params)
  let P : CVal := .neutral (.const p [] .Opaque) []
  have fnNode : V.node fnInfo.ty = some (.Pi 2#u32 3#u32) := by simp [V, completed, world, node, fnType, nodes]
  have domNode : V.node 2#u32 = some (.Const p none) := by simp [V, completed, world, node, nodes]
  have propNode : V.node propInfo.ty = some (.Sort j) := by simp [V, completed, world, node, propType, nodes]
  have propLevel : V.level j = some Lvl.zero := by simp [V, completed]
  have propEval : Derives V Δ (.eval (CEnv.root propInfo.params []) propInfo.ty (.sort Lvl.zero)) :=
    .sort propNode propLevel rfl
  have propTy : Derives V Δ (.constType p [] (.sort Lvl.zero)) :=
    .constType propDeclared (by simp [propParams]) propEval
  have vtype : Derives V Δ (.vtype .io P (.sort Lvl.zero)) :=
    .vNeutral (.headConst propDeclared (by simp [propParams]) (by intro h; cases h) propTy) .spineNil
  have propZero : Derives V Δ (.level P Lvl.zero) := .levelNeutral .whnfRefl vtype .whnfRefl
  have dom : Derives V Δ (.dom (.pi 2#u32 σ 3#u32) P) :=
    .domPi (.const domNode rfl (Or.inr rfl) rfl)
  have type : Derives V Δ (.constType n (paramLevels fnInfo.params) (.pi 2#u32 σ 3#u32)) :=
    .constType declared (by simp [paramLevels]) (.pi fnNode ⟨rfl, by intros; rfl⟩)
  exact .sigArg declared type (.teleHere .whnfRefl trivial dom propZero rfl)

/-- The same shadow signature cannot carry that bit before the universe is appended. -/
theorem missing_argument {W n fnInfo p propInfo j Δ}
    (declared : W.decl n = some fnInfo) (fnType : fnInfo.ty = 0#u32)
    (propDeclared : W.decl p = some propInfo) (propType : propInfo.ty = 1#u32)
    (propKind : propInfo.kind = .Axiom) (missing : W.level j = none) :
    ¬ Derives (world W p j) Δ (.sigArg n 0) := by
  apply signatureArgument_missing_level (W := world W p j) declared (p := p) (propInfo := propInfo) (j := j) (dom := 2#u32) (body := 3#u32)
  · simp [world, node, fnType, nodes]
  · exact propDeclared
  · exact propKind
  · simp [world, node, nodes]
  · simp [world, node, propType, nodes]
  · exact missing

/-- Rewind without recorded source syntax excludes supported shadow worlds with ordinary zero-parameter axioms and unsupported universe references. -/
theorem excludes_matching_world
    (rewind : ∀ (frozen scratch : World) names engine,
      StructuralWorldMatches frozen names engine → frozen.Closed →
      WorldExtends frozen scratch → scratch.decl = frozen.decl →
      (∀ n, scratch.authorized n → frozen.authorized n) →
      ∀ table declaration index, Evidence scratch table .independent (.sigArg declaration index) →
        Evidence frozen table .independent (.sigArg declaration index))
    {W names en n fnInfo p propInfo j}
    (matched : StructuralWorldMatches W names en) (sourceClosed : W.Closed)
    (bound : 4 ≤ en.nodes.val.length)
    (declared : W.decl n = some fnInfo) (fnType : fnInfo.ty = 0#u32)
    (propDeclared : W.decl p = some propInfo) (propType : propInfo.ty = 1#u32)
    (propKind : propInfo.kind = .Axiom) (propParams : propInfo.params = [])
    (missing : W.level j = none) (support : DeclarationUniverseSupport (world W p j)) : False := by
  let table : LocalTable := fun _ _ => none
  have forward := completed_argument (j := j) (table := table) declared fnType propDeclared propType propParams
  have backward := rewind (world W p j) (completed (world W p j) j) names (engine en p j bound)
    (matching matched bound support) (closed sourceClosed) (completed_extends (W := world W p j) missing) rfl (fun _ h => h)
    table n 0 forward
  let frame : Ctx := ⟨0, [], 0, fun _ => none, 0, []⟩
  exact missing_argument declared fnType propDeclared propType propKind missing
    (backward frame rfl trivial)

end RewindShadow

end Kernel.Proof.Nbe
