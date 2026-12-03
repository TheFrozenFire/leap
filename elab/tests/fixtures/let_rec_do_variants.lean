import Lean.Elab.Command
open Lean Elab Command

partial def hasTactic : InfoTree → Bool
  | .context _ t => hasTactic t
  | .node (.ofTacticInfo _) _ => true
  | .node _ cs => cs.any hasTactic
  | .hole _ => false

partial def fvarLines (ctx? : Option ContextInfo) : InfoTree → Array String
  | .context pc t => fvarLines (pc.mergeIntoOuter? ctx?) t
  | .node info cs =>
    let here := match info with
      | .ofTermInfo ti =>
        if ti.expr.isFVar then #[s!"use {ti.expr.fvarId!.name} binder={ti.isBinder} at {ti.stx.getPos?.map (·.byteIdx)} {ti.stx}"] else #[]
      | .ofFVarAliasInfo a => #[s!"alias {a.userName} {a.id.name} -> {a.baseId.name}"]
      | .ofCustomInfo ci =>
        match ci.value.get? Elab.Term.BodyInfo, ctx? with
        | some b, some ctx =>
          match b.value? with
          | some v =>
            let (e, _) := instantiateMVarsCore ctx.mctx v
            #[s!"body at {ci.stx.getPos?.map (·.byteIdx)} tactics={cs.any hasTactic} mvars={e.hasMVar} fvars={(Lean.collectFVars {} e).fvarIds.map (·.name)}"]
          | none => #[s!"body at {ci.stx.getPos?.map (·.byteIdx)} no value"]
        | _, _ => #[]
      | _ => #[]
    cs.foldl (fun acc t => acc ++ fvarLines ctx? t) here
  | .hole _ => #[]

elab "#fvar_uses " c:command : command => do
  let n := (← getInfoState).trees.size
  elabCommand c
  let trees := (← getInfoState).trees.toArray
  for t in trees[n:] do
    for l in fvarLines none t do logInfo l

set_option autoImplicit true

structure Ctx where
  n : Nat
def Ctx.bump (c : Ctx) (k : Option Nat) : Ctx := ⟨c.n + k.getD 0⟩

inductive T (α : Type) where
  | leaf : α → T α
  | node : Array (T α) → T α

inductive U where
  | leaf : Nat → U
  | node : Array U → U

structure Decl where
  scope : Option (Fin 3)
  mode : Option String

#fvar_uses
mutual
private partial def fmt8 (c : Ctx) : U → Nat
  | .leaf _ => c.n
  | .node xs => match fmtArgs8 c 0 (xs.map fun _ => ({ scope := none, mode := none } : Decl)) ⟨xs, by simp⟩ with
    | .ok a => a.foldl (fun x p => x + p.1) 0
    | .error _ => 0
private partial def fmtArgs8 (c : Ctx) (init : Nat) (decls : Array Decl) (args : Vector (U) decls.size) : Except String (Array (Nat × Nat)) :=
  let rec aux (a : Array (Nat × Nat)) :=
        let lvl := a.size
        if h : lvl < decls.size then do
          let s ← pure init
          let c := c.bump none
          aux (a.push (fmt8 c args[lvl], s))
        else
          .ok a
  aux (.mkEmpty decls.size)
end
