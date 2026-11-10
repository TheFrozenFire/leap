import Proof.Nbe.Support

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.ClosedSubstitutionObstruction

/-! A closed-argument substitution obstruction in the raw judgment family.

The declarations include a unit family `U` and `S : U → Type`, with the
unformed constructor `C : (x : U) → x → S x`. Locals `a : U` and `b : U`
retain current and opaque tags for `U`, respectively. The comparison of `a`
with `b` succeeds only in that orientation. With `z : b` and `f : b → Prop`,
`(C a z).0` fully infers type `a` and evaluates to `z`. The source `f #0`
checks with captured `z`, and so does its closed substitution `f ((C a z).0)`:
argument checks convert in either orientation. The constructor signature has
no full inference.

The fixture records syntax, declaration metadata and local codes. It does
not assert an evaluator `Inv` or a reachable installer state. Its role is to
isolate the formation needed by a general typed-substitution theorem; it is
not a refutation of an interface that additionally assumes those invariants.
-/

private theorem no_step_local {W Δ k t es r} :
    ¬ Derives W Δ (.step (.neutral (.loc k k t none) es) r) := by
  intro h; cases h

private theorem no_step_opaque {W Δ n us es r} :
    ¬ Derives W Δ (.step (.neutral (.const n us .Opaque) es) r) := by
  intro h; cases h; simp_all

private theorem whnf_opaque {W Δ n us es r}
    (h : Derives W Δ (.whnf (.neutral (.const n us .Opaque) es) r)) :
    r = .neutral (.const n us .Opaque) es := by
  cases h with
  | whnfRefl => rfl
  | whnfStep h _ => exact (no_step_opaque h).elim

private theorem whnf_sort {W Δ u r}
    (h : Derives W Δ (.whnf (.sort u) r)) : r = .sort u := by
  cases h with
  | whnfRefl => rfl
  | whnfStep h _ => cases h

private theorem type_local {W Δ g k t r}
    (h : Derives W Δ (.vtype g (.neutral (.loc k k t none) []) r)) : r = t := by
  cases VTypeD.headNil_inv (fun _ hh => hh.loc_inv) h
  rfl

private theorem type_opaque {W : World} {Δ g n us r d e j u}
    (hd : W.decl n = some d) (ht : d.ty = e)
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some u)
    (h : Derives W Δ (.vtype g (.neutral (.const n us .Opaque) []) r)) :
    r = .sort (u.under (CEnv.root d.params us)) := by
  obtain ⟨_, hh⟩ := VTypeD.constNil_inv h
  cases hh with
  | headConst hd' _ _ hc =>
    cases hd.symm.trans hd'
    cases hc with
    | constType hd' _ he =>
      cases hd.symm.trans hd'
      rw [ht] at he
      cases he <;> simp_all

private theorem not_prop_opaque {W : World} {Δ n d e j}
    (hd : W.decl n = some d) (ht : d.ty = e)
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some Lvl.zero.succ) :
    ¬ Derives W Δ (.isProp (.neutral (.const n [] .Opaque) []) true) := by
  intro h
  cases h with
  | propPi hw hp _ _ _ _ _ =>
    cases whnf_opaque hw
    cases hp
  | propYes hw hv hs hz =>
    cases whnf_opaque hw
    have ht' := type_opaque hd ht hn hl hv
    rw [ht'] at hs
    have eq := CVal.sort.inj (whnf_sort hs)
    have bad := congrFun (eq.symm.trans hz) (fun _ => 0)
    simp [Lvl.under, Lvl.succ, Lvl.zero] at bad

private def NoReverse (n : U32) : Form → Prop
  | .conv x y | .cong x y =>
    x = .neutral (.loc 1 1 (.neutral (.const n [] .Opaque) []) none) [] →
    y = .neutral (.loc 0 0 (.neutral (.const n [] .Inductive) []) none) [] → False
  | _ => True

private theorem noReverse {W : World} {Δ f n d e j}
    (hd : W.decl n = some d) (ht : d.ty = e) (_hparams : d.params = [])
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some Lvl.zero.succ)
    (h : Derives W Δ f) : NoReverse n f := by
  induction h
  all_goals simp only [NoReverse] at *
  all_goals try trivial
  all_goals try (intro hx hy; cases hx; cases hy)
  all_goals try solve | simp_all [SameClosure, SameHead, natPred, NatZero, IsPi]
  all_goals try solve | exact (no_step_local (by assumption)).elim
  all_goals try solve | cases (show Derives W _ (.etaConv _ _) from by assumption)
  case convProof =>
    have eq := type_local (k := 1) (t := .neutral (.const n [] .Opaque) []) (by assumption)
    apply not_prop_opaque hd ht hn hl
    rwa [← eq]
  case convUnit =>
    have eq := type_local (k := 1) (t := .neutral (.const n [] .Opaque) []) (by assumption)
    have hw := whnf_opaque (by rwa [← eq])
    cases hw

/-- Unit conversion accepts the current inductive class on the left and an
opaque representation of the same type on the right. The reversed judgment
has no derivation, even though both recorded classes fit the world. -/
theorem local_unit_orientation {W : World} {Δ : Ctx} {n ctor e j : U32}
    {d cd : DeclInfo} {ctors all : alloc.vec.Vec U32}
    (hd : W.decl n = some d) (ht : d.ty = e) (hparams : d.params = [])
    (hn : W.node e = some (.Sort j)) (hl : W.level j = some Lvl.zero.succ)
    (hk : d.kind = .Inductive 0#usize 0#usize ctors false reflexive nested all)
    (hc : ctors.val = [ctor]) (hcd : W.decl ctor = some cd)
    (hck : cd.kind = .Constructor n 0#usize 0#usize) :
    let a := CVal.neutral (.loc 0 0 (.neutral (.const n [] .Inductive) []) none) []
    let b := CVal.neutral (.loc 1 1 (.neutral (.const n [] .Opaque) []) none) []
    ConvD W Δ a b ∧ ¬ ConvD W Δ b a := by
  dsimp only
  constructor
  · apply Derives.convUnit (dir := true) (i := n) (d := d) (cd := cd) (ctor := ctor)
      (ctors := ctors) (all := all) (np := 0#usize) (ni := 0#usize)
      (recursive := false) (cparent := n) (cparams := 0#usize)
      (is := []) (tes := [])
    · simp [IsTypeV]
    · simp [IsTypeV]
    · exact .vNeutral .headLoc .spineNil
    · exact .whnfRefl
    · exact ⟨d, 0#usize, ctors, reflexive, nested, all, hd, hk, by simp [hc]⟩
    · exact hd
    · exact hk
    · simp [hc]
    · exact hcd
    · exact hck
    · exact .vNeutral .headLoc .spineNil
    · exact fun _ => .convSpines (by simp [SameHead]) .spinesNil
    · exact fun h => Bool.noConfusion h
  · intro h
    exact noReverse hd ht hparams hn hl h rfl rfl



/-- Syntax for the closed projection, the captured source, and its substituted application. -/
def nodes : List expr_ast.Node := [
  .Sort 0#u32, .Sort 1#u32,
  .Const 0#u32 none, .Const 2#u32 none, .Const 3#u32 none,
  .Free 0#u32, .Free 1#u32, .Free 2#u32, .Free 3#u32,
  .Bound 0#u32, .Bound 1#u32,
  .App 3#u32 10#u32,
  .Pi 9#u32 11#u32, .Pi 2#u32 12#u32,
  .App 4#u32 5#u32, .App 14#u32 7#u32,
  .Proj 2#u32 0#u32 15#u32,
  .App 8#u32 9#u32, .App 8#u32 16#u32,
  .Pi 6#u32 0#u32, .Pi 2#u32 1#u32]

/-- The unit family and its constructor, followed by the parameterized family and its unformed constructor. -/
def declarations : List DeclInfo := [
  ⟨[], 1#u32, .Inductive 0#usize 0#usize (alloc.vec.Vec.from [1#u32] (by simp; scalar_tac)) false false 0#usize (alloc.vec.Vec.from [0#u32] (by simp; scalar_tac)), false, false⟩,
  ⟨[], 2#u32, .Constructor 0#u32 0#usize 0#usize, false, false⟩,
  ⟨[], 20#u32, .Inductive 1#usize 0#usize (alloc.vec.Vec.from [3#u32] (by simp; scalar_tac)) false false 0#usize (alloc.vec.Vec.from [2#u32] (by simp; scalar_tac)), false, false⟩,
  ⟨[], 13#u32, .Constructor 2#u32 1#usize 1#usize, false, false⟩]

/-- A unit local whose recorded type carries the current inductive tag. -/
def a : CVal := .neutral (.loc 0 0 (.neutral (.const 0#u32 [] .Inductive) []) none) []
/-- A different unit local whose recorded type carries the opaque tag. -/
def b : CVal := .neutral (.loc 1 1 (.neutral (.const 0#u32 [] .Opaque) []) none) []
/-- The local value of recorded type `b` returned by the constructor projection. -/
def z : CVal := .neutral (.loc 2 2 b none) []
/-- The function domain uses the opaque unit local as a type. -/
def fty : CVal := .pi 6#u32 (.mk id []) 0#u32
/-- The four frame locals used by the fixture. -/
def localCodes : List LocalCode := [
  ⟨0, .neutral (.const 0#u32 [] .Inductive) [], none⟩,
  ⟨1, .neutral (.const 0#u32 [] .Opaque) [], none⟩,
  ⟨2, b, none⟩, ⟨3, fty, none⟩]

/-- The finite syntax and metadata assumptions of the judgment-level fixture. -/
structure Fixture (W : World) (Δ : Ctx) : Prop where
  node : ∀ i, W.node i = nodes[i.val]?
  decl : ∀ i, W.decl i = declarations[i.val]?
  locals : ∀ i, Δ.locals i = localCodes[i]?
  zero : W.level 0#u32 = some Lvl.zero
  one : W.level 1#u32 = some Lvl.zero.succ

private theorem orientation {W Δ} (F : Fixture W Δ) : ConvD W Δ a b ∧ ¬ ConvD W Δ b a := by
  exact local_unit_orientation (n := 0#u32) (ctor := 1#u32) (e := 1#u32) (j := 1#u32)
    (d := declarations[0]) (cd := declarations[1])
    (ctors := alloc.vec.Vec.from [1#u32] (by simp; scalar_tac)) (all := alloc.vec.Vec.from [0#u32] (by simp; scalar_tac)) ((F.decl _).trans rfl) rfl rfl
    ((F.node _).trans rfl) F.one rfl rfl ((F.decl _).trans rfl) rfl

private theorem eval_free_a {W Δ σ} (F : Fixture W Δ) : EvalD W Δ σ 5#u32 a :=
  .free (i := 0#u32) (l := localCodes[0]) ((F.node _).trans rfl) ((F.locals _).trans rfl)

private theorem eval_free_b {W Δ σ} (F : Fixture W Δ) : EvalD W Δ σ 6#u32 b :=
  .free (i := 1#u32) (l := localCodes[1]) ((F.node _).trans rfl) ((F.locals _).trans rfl)

private theorem eval_free_z {W Δ σ} (F : Fixture W Δ) : EvalD W Δ σ 7#u32 z :=
  .free (i := 2#u32) (l := localCodes[2]) ((F.node _).trans rfl) ((F.locals _).trans rfl)

private theorem source_typed {W Δ} (F : Fixture W Δ) :
    InferD W Δ .full ((CEnv.mk id []).push z) 17#u32 (.sort Lvl.zero) := by
  refine .appFullAvoids (dir := true) (f := 8#u32) (a := 9#u32) (P := fty) ((F.node _).trans rfl)
    (.inferFree (i := 3#u32) (l := localCodes[3]) ((F.node _).trans rfl) ((F.locals _).trans rfl)
      (.vNeutral .headLoc .spineNil)) .whnfRefl trivial
    (.domPi (eval_free_b F))
    (.inferBound (i := 0#u32) (a := z) ((F.node _).trans rfl) rfl (.vNeutral .headLoc .spineNil))
    (fun _ => .convRefl) (fun h => absurd h (by decide)) (.sort (l := 0#u32) ((F.node _).trans rfl)) ?_
  exact .instPi (.sort ((F.node _).trans rfl) F.zero rfl)


/-- The identity universe substitution with no captured cells. -/
def root : CEnv := .mk id []
private def unitTy : CVal := .neutral (.const 0#u32 [] .Inductive) []
private def firstPi : CVal := .pi 2#u32 root 12#u32
private def secondPi : CVal := .pi 9#u32 (root.push a) 11#u32
private def resultTy : CVal := .neutral (.const 2#u32 [] .Inductive) [.app a]
private def constructorValue : CVal := .neutral (.const 3#u32 [] .Constructor) [.app a, .app z]

private theorem class_fits {W Δ} (F : Fixture W Δ) (n : U32) : W.ClassFits n (classOf (declarations[n.val]?)) := by
  exact .inl (by rw [World.cls, F.decl])

private theorem eval_constant {W Δ σ} (F : Fixture W Δ) (n : U32) (e : U32)
    (hn : W.node e = some (expr_ast.Node.Const n none)) :
    EvalD W Δ σ e (.neutral (.const n [] (classOf (declarations[n.val]?))) []) :=
  .const hn (by rfl) (class_fits F n) rfl

private theorem constructor_type {W Δ} (F : Fixture W Δ) :
    Derives W Δ (.constType 3#u32 [] firstPi) := by
  refine .constType (d := declarations[3]) ((F.decl _).trans rfl) rfl ?_
  exact .pi ((F.node _).trans rfl) (.refl _ _ _)

private theorem parameter_instantiation {W Δ} (F : Fixture W Δ) : InstD W Δ firstPi a secondPi :=
  .instPi (.pi ((F.node _).trans rfl) (.refl _ _ _))

private theorem result_instantiation {W Δ value} (F : Fixture W Δ) :
    InstD W Δ secondPi value resultTy := by
  refine .instPi (.app (f := 3#u32) (a := 10#u32) ((F.node _).trans rfl)
    (eval_constant F 2#u32 3#u32 ((F.node _).trans rfl))
    (.bound (i := 1#u32) ((F.node _).trans rfl) rfl) ?_)
  exact .neutralApp (by simp [SuccLit, a])

private theorem constructor_typed {W Δ} (F : Fixture W Δ) :
    InferD W Δ .full root 15#u32 resultTy := by
  have head : InferD W Δ .full root 4#u32 firstPi := by
    refine .inferConst (n := 3#u32) (c := .Constructor) (us := none) (ls := []) ((F.node _).trans rfl) rfl ?_
    exact .headConst (d := declarations[3]) ((F.decl _).trans rfl) rfl
      (by intro _; exact ⟨⟨rfl, rfl⟩, by simp⟩) (constructor_type F)
  have checkedA : InferD W Δ .full root 5#u32 unitTy :=
    .inferFree (i := 0#u32) (l := localCodes[0]) ((F.node _).trans rfl)
      ((F.locals _).trans rfl) (.vNeutral .headLoc .spineNil)
  have applied : InferD W Δ .full root 14#u32 secondPi := by
    refine .appFullUses (dir := true) (f := 4#u32) (a := 5#u32) ((F.node _).trans rfl) head
      .whnfRefl trivial (.domPi (eval_constant F 0#u32 2#u32 ((F.node _).trans rfl)))
      checkedA (fun _ => .convRefl) (fun h => absurd h (by decide)) ?_ (eval_free_a F) (parameter_instantiation F)
    refine ⟨_, .pi ((F.node _).trans rfl) (.bound ((F.node _).trans rfl))
      (.app ((F.node _).trans rfl) (.const ((F.node _).trans rfl)) (.bound ((F.node _).trans rfl))), ?_⟩
    exact .inr (.piD (e := 12#u32) (d := 9#u32) (b := 11#u32)
      ((F.node _).trans rfl) (.bound (i := 0#u32) ((F.node _).trans rfl)))
  refine .appFullAvoids (dir := true) (f := 14#u32) (a := 7#u32) ((F.node _).trans rfl) applied
    .whnfRefl trivial (.domPi (.bound (i := 0#u32) ((F.node _).trans rfl) rfl))
    (.inferFree (i := 2#u32) (l := localCodes[2]) ((F.node _).trans rfl)
      ((F.locals _).trans rfl) (.vNeutral .headLoc .spineNil))
    (fun _ => (orientation F).1) (fun h => absurd h (by decide)) ?_ (result_instantiation F)
  exact .app ((F.node _).trans rfl) (.const ((F.node _).trans rfl))
    (.bound ((F.node _).trans rfl) (by decide))

private theorem constructor_evaluated {W Δ} (F : Fixture W Δ) :
    EvalD W Δ root 15#u32 constructorValue := by
  refine .app (f := 14#u32) (a := 7#u32)
    (F := .neutral (.const 3#u32 [] .Constructor) [.app a]) ((F.node _).trans rfl) ?_ (eval_free_z F) ?_
  · exact .app ((F.node _).trans rfl) (eval_constant F 3#u32 4#u32 ((F.node _).trans rfl))
      (eval_free_a F) (.neutralApp (by simp [SuccLit, a]))
  · exact .neutralApp (by simp [SuccLit])

private theorem projection_typed {W Δ} (F : Fixture W Δ) : InferD W Δ .full root 16#u32 a := by
  have familyType : Derives W Δ (.vtype .io resultTy (.sort Lvl.zero.succ)) := by
    refine .vNeutral (.headConst (d := declarations[2]) ((F.decl _).trans rfl) rfl
      (by intro h; cases h) (.constType (d := declarations[2]) ((F.decl _).trans rfl) rfl
        (.pi ((F.node _).trans rfl) (.refl _ _ _)))) ?_
    exact .spineAppIO .whnfRefl trivial (.instPi (.sort ((F.node _).trans rfl) F.one rfl)) .spineNil
  have notZero : Lvl.zero.succ ≠ Lvl.zero := by
    intro eq; have := congrFun eq (fun _ => 0); simp [Lvl.succ, Lvl.zero] at this
  refine .inferProj (n := 2#u32) (i := 0#u32) (s := 15#u32) ((F.node _).trans rfl)
    (constructor_typed F) (constructor_evaluated F) ?_
  refine .projType (d := declarations[2]) (params := 1#usize) (indices := 0#usize)
    (ctors := alloc.vec.Vec.from [3#u32] (by simp; scalar_tac)) (ctor := 3#u32)
    (recursive := false) (all := alloc.vec.Vec.from [2#u32] (by simp; scalar_tac))
    (prop := false) (T0 := firstPi) (T1 := secondPi) (T2 := secondPi) (P := secondPi)
    .whnfRefl rfl ((F.decl _).trans rfl) rfl rfl rfl
    (.projPropFull (.propNo .whnfRefl familyType .whnfRefl notZero))
    (constructor_type F) (.instCons .whnfRefl trivial (parameter_instantiation F) .instNil)
    .projFieldsDone .whnfRefl trivial
    (.domPi (.bound ((F.node _).trans rfl) rfl)) .guardData

private theorem projection_evaluated {W Δ} (F : Fixture W Δ) : EvalD W Δ root 16#u32 z := by
  refine .proj (n := 2#u32) (i := 0#u32) (s := 15#u32) ((F.node _).trans rfl)
    (constructor_evaluated F) ?_
  exact .ctorProj (d := declarations[3]) ((F.decl _).trans rfl) rfl
    (by simp [NoProj]) rfl



private theorem no_step_inductive {W Δ n us es result} :
    ¬ Derives W Δ (.step (.neutral (.const n us .Inductive) es) result) := by
  intro h
  cases h; simp_all


private theorem target_typed {W Δ} (F : Fixture W Δ) : InferD W Δ .full root 18#u32 (.sort Lvl.zero) := by
  refine .appFullAvoids (dir := false) (f := 8#u32) (a := 16#u32) (P := fty) ((F.node _).trans rfl)
    (.inferFree (i := 3#u32) (l := localCodes[3]) ((F.node _).trans rfl) ((F.locals _).trans rfl)
      (.vNeutral .headLoc .spineNil)) .whnfRefl trivial
    (.domPi (eval_free_b F)) (projection_typed F)
    (fun h => absurd h (by decide)) (fun _ => (orientation F).1) (.sort (l := 0#u32) ((F.node _).trans rfl)) ?_
  exact .instPi (.sort ((F.node _).trans rfl) F.zero rfl)

/-- A fully checked, closed projection can evaluate to a value with a different recorded type when a constructor field is not formed. Replacing a captured occurrence by that projection keeps full inference: the argument check converts the projection's type `a` with the domain `b` in the orientation that holds. -/
theorem closed_substitution_typed {W Δ} (F : Fixture W Δ) :
    InferD W Δ .full root 16#u32 a ∧ EvalD W Δ root 16#u32 z ∧
    InferD W Δ .full (root.push z) 17#u32 (.sort Lvl.zero) ∧
    InferD W Δ .full root 18#u32 (.sort Lvl.zero) :=
  ⟨projection_typed F, projection_evaluated F, source_typed F, target_typed F⟩

/-- The replacement projection contains no bound indices and is exactly the result of substituting it for the innermost capture. -/
theorem closed_source_substitution (constructor family : ConLeche.Name)
    (aType zType functionType : ConLeche.Expr) :
    let argument := ConLeche.Expr.proj family 0
      (.app (.app (.const constructor []) (.fvar 0 aType)) (.fvar 2 zType))
    argument.bvarBound = 0 ∧
      (ConLeche.Expr.app (.fvar 3 functionType) (.bvar 0)).instantiate1 argument =
        .app (.fvar 3 functionType) argument := by
  exact ⟨rfl, rfl⟩


private theorem eval_unit_inv {W context Δ σ value} (F : Fixture W context)
    (h : EvalD W Δ σ 2#u32 value) :
    ∃ cls, value = .neutral (.const 0#u32 [] cls) [] ∧ W.ClassFits 0#u32 cls := by
  cases h with
  | const node levels fits eq =>
    have hn := (F.node 2#u32).symm.trans node
    change some (expr_ast.Node.Const 0#u32 none) = some (expr_ast.Node.Const _ _) at hn
    cases hn
    have levelsNil : _ = some ([] : List Lvl) := rfl
    cases levels.symm.trans levelsNil
    exact ⟨_, eq, fits⟩
  | _ => simp_all [F.node, nodes]

private theorem whnf_unit {W context Δ cls es result} (F : Fixture W context)
    (fits : W.ClassFits 0#u32 cls)
    (h : WhnfD W Δ (.neutral (.const 0#u32 [] cls) es) result) :
    result = .neutral (.const 0#u32 [] cls) es := by
  rcases fits with eq | rfl
  · have classEq : cls = .Inductive := by simpa [World.cls, F.decl, declarations, classOf] using eq
    rw [classEq] at h ⊢
    cases h with
    | whnfRefl => rfl
    | whnfStep step _ => exact (no_step_inductive step).elim
  · exact whnf_opaque h

private theorem infer_rigid_bound_inv {W context Δ σ k domain type} (F : Fixture W context)
    (h : InferD W Δ .full (CEnv.push σ (.rigidVar k domain)) 9#u32 type) : type = domain := by
  cases h with
  | inferBound node cell typed =>
    have hn := (F.node 9#u32).symm.trans node
    change some (expr_ast.Node.Bound 0#u32) = some (expr_ast.Node.Bound _) at hn
    cases hn
    have eq := Option.some.inj cell
    cases eq
    cases VTypeD.headNil_inv (fun _ hh => hh.rigid_inv) typed
    rfl
  | _ => simp_all [F.node, nodes]

/-- The fixture's constructor signature is not formed: its second binder uses a Unit inhabitant as a type. A formation invariant excludes this configuration. -/
theorem constructor_signature_untypable {W context Δ σ type} (F : Fixture W context) :
    ¬ InferD W Δ .full σ 13#u32 type := by
  intro h
  cases h with
  | inferPi node _ _ evaluated _ _ body _ =>
    have hn := (F.node 13#u32).symm.trans node
    change some (expr_ast.Node.Pi 2#u32 12#u32) = some (expr_ast.Node.Pi _ _) at hn
    cases hn
    obtain ⟨cls, rfl, fits⟩ := eval_unit_inv F evaluated
    cases body with
    | inferPi node domainChecked domainSort _ _ _ _ _ =>
      have hn := (F.node 12#u32).symm.trans node
      change some (expr_ast.Node.Pi 9#u32 11#u32) = some (expr_ast.Node.Pi _ _) at hn
      cases hn
      cases infer_rigid_bound_inv F domainChecked
      cases whnf_unit F fits domainSort
    | _ => simp_all [F.node, nodes]
  | _ => simp_all [F.node, nodes]

/-- The ill-formed signature is syntactically closed and contains no free locals. -/
theorem constructor_signature_closed (unit family : ConLeche.Name) :
    let signature := ConLeche.Expr.forallE (.const unit [])
      (.forallE (.bvar 0) (.app (.const family []) (.bvar 1)))
    signature.bvarBound = 0 ∧ signature.fvarRange = 0 := by
  exact ⟨rfl, rfl⟩

end Kernel.Proof.Nbe.ClosedSubstitutionObstruction
