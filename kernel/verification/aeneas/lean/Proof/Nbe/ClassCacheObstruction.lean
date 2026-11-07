import Proof.Nbe.LocalContext
import Proof.Nbe.Realize

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.ClassCacheObstruction

/-- A constant applied to itself, without locals, bound variables or levels. -/
def nodes (e : Std.U32) : Option expr_ast.Node :=
  if e = 0#u32 then some (.Const 0#u32 none)
  else if e = 1#u32 then some (.App 0#u32 0#u32) else none

def world : World where
  node := nodes
  level _ := none
  decl _ := none
  cls _ := .Opaque
  nat := none
  natSucc := none
  string := none
  whnf a b := a = b
  conv _ _ := False
  projType _ _ _ _ _ _ := False
  strChecked _ := False

def root : CEnv := .mk id []
def atom : CVal := .neutral (.const 0#u32 [] .Opaque) []
def applied : CVal := .neutral (.const 0#u32 [] .Opaque) [.app atom]

theorem const_node : nodes 0#u32 = some (.Const 0#u32 none) := by simp [nodes]
theorem app_node : nodes 1#u32 = some (.App 0#u32 0#u32) := by simp [nodes]

/-- The compound evaluation can be cached while its constant is undeclared. -/
theorem eval_before_declaration (Δ : Ctx) : EvalD world Δ root 1#u32 applied := by
  have ha : EvalD world Δ root 0#u32 atom := .const (ls := []) const_node rfl
  exact .app app_node ha ha (.neutralApp (by simp [SuccLit, world]))

/-- The cache-free constant rule fixes the class to the current world. -/
theorem eval_constant_inv {W Δ σ e n v} (hn : W.node e = some (.Const n none))
    (h : EvalD W Δ σ e v) : v = .neutral (.const n [] (W.cls n)) [] := by
  cases h with
  | const hn' ha =>
    rw [hn] at hn'
    cases hn'
    simp only [World.args, Spec.universeIds, List.mapM_nil, Option.pure_def,
      Option.some.injEq] at ha
    subst ha
    rfl
  | _ => simp_all

theorem apply_neutral_head_inv {W Δ h es a h' es'}
    (he : Evals W Δ (.apply (.neutral h es) a (.neutral h' es'))) : h' = h := by
  cases he
  rfl

/-- A world with the same stored terms and a different current class cannot
derive the exact stale opaque application that an evaluation-cache hit returns.
The declaration lookup and every other world field are unrestricted. -/
theorem stale_opaque_not_replayed {W : World} (hn : W.node = nodes)
    (hc : W.cls 0#u32 ≠ .Opaque) (Δ : Ctx) : ¬ EvalD W Δ root 1#u32 applied := by
  intro h
  have hconst : W.node 0#u32 = some (.Const 0#u32 none) := hn ▸ const_node
  have happ : W.node 1#u32 = some (.App 0#u32 0#u32) := hn ▸ app_node
  generalize hv : applied = v at h
  cases h with
  | app hn' hf ha hr =>
    rw [happ] at hn'
    cases hn'
    have hf' := eval_constant_inv hconst hf
    have ha' := eval_constant_inv hconst ha
    subst hf'
    subst ha'
    rw [← hv] at hr
    have hh := apply_neutral_head_inv hr
    exact hc (CHead.const.inj hh).2.2.symm
  | _ => simp_all

/-- The world-extension relation excludes declaring an opaque atom
with a class that enables reduction. -/
theorem class_change_not_world_extension {W : World} (hc : W.cls 0#u32 ≠ .Opaque) :
    ¬ WorldExtends world W := by
  intro h
  exact hc (congrFun h.cls 0#u32)

/-- Constant denotation itself is independent of the recorded class. -/
theorem constant_meaning {V : Type u} [ConLeche.SetTheory V] (W : World) (M : Model V)
    (Δ : Ctx) (θ : Valuation V) (n : Std.U32) (us : List Lvl) (c c' : nbe.Class) :
    ValDenotes W M Δ θ (.neutral (.const n us c) []) (M.const n (us.map (· θ.φ))) ∧
    ValDenotes W M Δ θ (.neutral (.const n us c') []) (M.const n (us.map (· θ.φ))) :=
  ⟨.const, .const⟩

/-- The exact cached application still denotes its constant applied to itself
in every world, independently of the current evaluation class. -/
theorem applied_meaning {V : Type u} [ConLeche.SetTheory V] (W : World) (M : Model V)
    (Δ : Ctx) (θ : Valuation V) :
    ValDenotes W M Δ θ applied
      (ConLeche.SetTheory.app (M.const 0#u32 []) (M.const 0#u32 [])) := by
  have ha : ValDenotes W M Δ θ atom (M.const 0#u32 []) := .const
  exact .spineApp ha ha

end Kernel.Proof.Nbe.ClassCacheObstruction
