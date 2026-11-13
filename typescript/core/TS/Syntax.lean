import TS.Monad

/-!
# The fragment

The Lean terms the compiler to JavaScript accepts, as data. `Tm` are values and `Cm` computations
in `M`, typed by their context and type. `denote` maps each node to the Lean term it stands for,
so an imported function equals the meaning of its syntax by `rfl`.
-/

namespace TS

inductive Ty where
  | int | bool | unit
  | array (elem : Ty)
  | prod (fst snd : Ty)
  | option (some : Ty)
  | step (state : Ty)
  deriving DecidableEq, Repr

@[reducible] def Ty.denote : Ty → Type
  | .int => Int
  | .bool => Bool
  | .unit => Unit
  | .array t => Array t.denote
  | .prod a b => a.denote × b.denote
  | .option t => Option t.denote
  | .step t => ForInStep t.denote

/-- A variable of type `t` in the context `Γ`, innermost first. -/
inductive Var : Ty → List Ty → Type where
  | here : Var t (t :: Γ)
  | there : Var t Γ → Var t (s :: Γ)
  deriving Repr

@[reducible] def Env : List Ty → Type
  | [] => Unit
  | t :: Γ => t.denote × Env Γ

@[reducible] def Var.get : Var t Γ → Env Γ → t.denote
  | .here, ρ => ρ.1
  | .there x, ρ => x.get ρ.2

inductive Tm : List Ty → Ty → Type where
  | var : Var t Γ → Tm Γ t
  | int : Int → Tm Γ .int
  | add : Tm Γ .int → Tm Γ .int → Tm Γ .int
  | sub : Tm Γ .int → Tm Γ .int → Tm Γ .int
  | div : Tm Γ .int → Tm Γ .int → Tm Γ .int
  | length : Tm Γ (.array t) → Tm Γ .int
  | pair : Tm Γ a → Tm Γ b → Tm Γ (.prod a b)
  | fst : Tm Γ (.prod a b) → Tm Γ a
  | snd : Tm Γ (.prod a b) → Tm Γ b
  | none : Tm Γ (.option t)
  | some : Tm Γ t → Tm Γ (.option t)
  | yield : Tm Γ t → Tm Γ (.step t)
  | done : Tm Γ t → Tm Γ (.step t)

@[reducible] def Tm.denote : Tm Γ t → Env Γ → t.denote
  | .var x, ρ => x.get ρ
  | .int n, _ => n
  | .add a b, ρ => a.denote ρ + b.denote ρ
  | .sub a b, ρ => a.denote ρ - b.denote ρ
  | .div a b, ρ => a.denote ρ / b.denote ρ
  | .length a, ρ => TS.length (a.denote ρ)
  | .pair a b, ρ => (a.denote ρ, b.denote ρ)
  | .fst a, ρ => (a.denote ρ).fst
  | .snd a, ρ => (a.denote ρ).snd
  | .none, _ => Option.none
  | .some a, ρ => Option.some (a.denote ρ)
  | .yield a, ρ => ForInStep.yield (a.denote ρ)
  | .done a, ρ => ForInStep.done (a.denote ρ)

/-- A test of an `if`: a decidable proposition about values. -/
inductive Cond : List Ty → Type where
  | le : Tm Γ .int → Tm Γ .int → Cond Γ
  | lt : Tm Γ .int → Tm Γ .int → Cond Γ
  | eq : Tm Γ .int → Tm Γ .int → Cond Γ

@[reducible] def Cond.denote : Cond Γ → Env Γ → Prop
  | .le a b, ρ => a.denote ρ ≤ b.denote ρ
  | .lt a b, ρ => a.denote ρ < b.denote ρ
  | .eq a b, ρ => a.denote ρ = b.denote ρ

@[reducible] instance Cond.decide : (c : Cond Γ) → (ρ : Env Γ) → Decidable (c.denote ρ)
  | .le a b, ρ => inferInstanceAs (Decidable (a.denote ρ ≤ b.denote ρ))
  | .lt a b, ρ => inferInstanceAs (Decidable (a.denote ρ < b.denote ρ))
  | .eq a b, ρ => inferInstanceAs (Decidable (a.denote ρ = b.denote ρ))

inductive Cm : List Ty → Ty → Type where
  | pure : Tm Γ t → Cm Γ t
  | bind : Cm Γ a → Cm (a :: Γ) b → Cm Γ b
  /-- `have x := e; k` -/
  | lett : Tm Γ a → Cm (a :: Γ) b → Cm Γ b
  | ite : Cond Γ → Cm Γ t → Cm Γ t → Cm Γ t
  | chk : Tm Γ .int → Cm Γ .int
  | read : Tm Γ (.array t) → Tm Γ .int → Cm Γ t
  | write : Tm Γ (.array t) → Tm Γ .int → Tm Γ t → Cm Γ (.array t)
  | push : Tm Γ (.array t) → Tm Γ t → Cm Γ (.array t)
  /-- `forIn Loop.mk init fun _ s => body`, what `while` and `repeat` elaborate to. -/
  | loop : Tm Γ s → Cm (s :: Γ) (.step s) → Cm Γ s
  /-- `match o with | some x => onSome | none => onNone` -/
  | optCase : Tm Γ (.option a) → Cm (a :: Γ) t → Cm Γ t → Cm Γ t

@[reducible] def Cm.denote : Cm Γ t → Env Γ → M t.denote
  | .pure a, ρ => Pure.pure (a.denote ρ)
  | .bind c k, ρ => c.denote ρ >>= fun x => k.denote (x, ρ)
  | .lett a k, ρ => k.denote (a.denote ρ, ρ)
  | .ite c a b, ρ => if c.denote ρ then a.denote ρ else b.denote ρ
  | .chk a, ρ => TS.chk (a.denote ρ)
  | .read a i, ρ => TS.read (a.denote ρ) (i.denote ρ)
  | .write a i v, ρ => TS.write (a.denote ρ) (i.denote ρ) (v.denote ρ)
  | .push a v, ρ => TS.push (a.denote ρ) (v.denote ρ)
  | .loop init body, ρ => forIn Lean.Loop.mk (init.denote ρ) fun _ s => body.denote (s, ρ)
  | .optCase o onSome onNone, ρ =>
    match o.denote ρ with
    | Option.some x => onSome.denote (x, ρ)
    | Option.none => onNone.denote ρ

end TS
