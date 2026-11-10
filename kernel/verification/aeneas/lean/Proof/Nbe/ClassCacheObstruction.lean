import Proof.Nbe.LocalContext
import Proof.Nbe.ClassGate
import Proof.Nbe.Realize
import Proof.Nbe.SemanticStorage

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe.ClassCacheObstruction

/-- A constant applied to itself, without locals, bound variables or levels. -/
def nodes (e : Std.U32) : Option expr_ast.Node :=
  if e = 0#u32 then some (.Const 0#u32 none)
  else if e = 1#u32 then some (.App 0#u32 0#u32) else none

def noKnown : nbe.Known := ⟨none, none, none, none, none, none, none, none, none, none, none, none⟩

/-- The world before the constant is declared. -/
def world : World where
  node := nodes
  level _ := none
  decl _ := none
  known := noKnown
  natOp _ := none
  authorized _ := False
  terms := Storage.terms [] [] (by simp) (by simp)
  environment := Storage.environment

/-- A later world declaring the constant as a definition. -/
def declared : World where
  node := nodes
  level _ := none
  decl n := if n = 0#u32 then some ⟨[], 0#u32, .Definition 0#u32 .Abbrev, false, false⟩ else none
  known := noKnown
  natOp _ := none
  authorized _ := False
  terms := Storage.terms [] [] (by simp) (by simp)
  environment := Storage.environment

def root : CEnv := .mk id []
def atom : CVal := .neutral (.const 0#u32 [] .Opaque) []
def applied : CVal := .neutral (.const 0#u32 [] .Opaque) [.app atom]

theorem const_node : nodes 0#u32 = some (.Const 0#u32 none) := by simp [nodes]
theorem app_node : nodes 1#u32 = some (.App 0#u32 0#u32) := by simp [nodes]

/-- The compound evaluation of world `W` with these terms, with the constant
recorded as opaque. -/
theorem eval_opaque {W : World} (hn : W.node = nodes) (hs : W.known.nat_succ = none) (Δ : Ctx) :
    EvalD W Δ root 1#u32 applied := by
  have ha : EvalD W Δ root 0#u32 atom :=
    .const (ls := []) (hn ▸ const_node) rfl (Or.inr rfl) rfl
  exact .app (hn ▸ app_node) ha ha (.neutralApp (by simp [SuccLit, hs]))

/-- The compound evaluation can be cached while its constant is undeclared. -/
theorem eval_before_declaration (Δ : Ctx) : EvalD world Δ root 1#u32 applied :=
  eval_opaque rfl rfl Δ

/-- The constant's current class in the later world enables unfolding. -/
theorem declared_class : declared.cls 0#u32 = .Definition := by
  simp [World.cls, declared, classOf]

/-- Declaring the opaque atom is a world extension. -/
theorem class_change_world_extension : WorldExtends world declared :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => by simp [world] at h, rfl, fun _ _ => rfl, fun _ h => h⟩

/-- The stale opaque application that an evaluation-cache hit returns is still
the exact result of evaluation once its constant is declared with a class that
enables reduction: a recorded class need only fit the world. -/
theorem stale_opaque_replayed (Δ : Ctx) : EvalD declared Δ root 1#u32 applied :=
  class_change_world_extension.derives (fun e n h => by
    simp only [world, nodes] at h
    split at h
    · cases h; simp [nodeChildren]
    · split at h
      · cases h; simp [nodeChildren, world, nodes]
      · cases h) (eval_before_declaration Δ)

/-- The recorded opaque class blocks every reduction of the replayed application. -/
theorem stale_opaque_stuck (Δ : Ctx) (r : CVal) : ¬ Derives declared Δ (.step applied r) :=
  step_opaque

/-- Constant denotation itself is independent of the recorded class. -/
theorem constant_meaning {V : Type u} [ConLeche.SetTheory V] (W : World) (R : Reading V)
    (Δ : Ctx) (θ : Valuation V) (n : Std.U32) (us : List Lvl) (c c' : nbe.Class) {X : V}
    (hX : R.ConstDen n us θ.φ X) :
    ValDenotes W R Δ θ (.neutral (.const n us c) []) X ∧
    ValDenotes W R Δ θ (.neutral (.const n us c') []) X :=
  ⟨.const hX, .const hX⟩

/-- The exact cached application still denotes its constant applied to itself
in every world, independently of the current evaluation class. -/
theorem applied_meaning {V : Type u} [ConLeche.SetTheory V] (W : World) (R : Reading V)
    (Δ : Ctx) (θ : Valuation V) {X : V} (hX : R.ConstDen 0#u32 [] θ.φ X) :
    ValDenotes W R Δ θ applied (ConLeche.SetTheory.app X X) := by
  have ha : ValDenotes W R Δ θ atom X := .const hX
  exact .spineApp ha ha

end Kernel.Proof.Nbe.ClassCacheObstruction
