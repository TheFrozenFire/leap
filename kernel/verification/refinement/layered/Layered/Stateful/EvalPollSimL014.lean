import Layered.Stateful.EvalPollSimMutualBase
import Lean

/-!
# `L014_0` Mutual False-Poll Simulation Specification & Metaprogram (`EvalPollSimL014`)

Defines the concrete 147-member `L014Spec` for `Body.mutual_spec` over `L014_0` (handling
members 65 & 94 `conv_{lambdas,pis}.call_mut` via their `back2`-preserving relation) and
provides `derive_l014_step` to prove each member's `MBodySpec` obligation automatically.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Mutual

namespace Layered.Stateful.EvalPollSim.L014

abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
noncomputable abbrev members := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

/-! ### 1. Programmatic `L014Source`, `L014InTok`, `L014InTEUC`, `L014OutPost` on `Fin 147` -/

open Lean Meta Elab Command Tactic

/-- Extract all 147 `(memberConstName, sourceConstName)` pairs from `L014_0.members` in exact index order. -/
meta def l014MemberNames : MetaM (Array (Name × Name)) := do
  let env ← getEnv
  let some ci := env.find? `Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members
    | throwError "missing L014_0.members"
  let mut cur := ci.value!
  let mut res : Array (Name × Name) := #[]
  for _ in [:200] do
    cur := cur.consumeMData
    if cur.isLambda then cur := cur.bindingBody!
    else if cur.isAppOf ``Fin.cases then
      let args := cur.getAppArgs
      let z := args[2]!
      let zName := z.foldConsts (none : Option Name) fun n prev =>
        match prev with
        | some _ => prev
        | none => if n.toString.endsWith ".member" then some n else none
      let some mn := zName | throwError "missing .member in Fin.cases"
      let src := mn.replacePrefix `Leap.Host.Twin.Body .anonymous
      let src := match src with | .str p "member" => p | _ => src
      res := res.push (mn, src)
      cur := args[3]!
    else break
  unless res.size == 147 do throwError "expected 147 L014_0 members, got {res.size}"
  return res

/-- Unpack right-nested tuple `x` into `k` components matching a `k`-argument function. -/
meta def unpackTuple (x : Expr) (k : Nat) : MetaM (Array Expr) := do
  if k == 0 then return #[]
  let mut cur := x
  let mut out : Array Expr := #[]
  for _ in [:k - 1] do
    out := out.push (← mkAppM ``Prod.fst #[cur])
    cur ← mkAppM ``Prod.snd #[cur]
  out := out.push cur
  return out

/-- Helper to build a `Fin.cases` table of `147` entries of type `∀ i : Fin 147, P i`
so each concrete index `j` synthesizes concrete typeclasses (`HasWithToken`, `TEUCFrame`). -/
meta def buildFin147 (motive : Expr) (mkEntry : Nat → MetaM Expr) : MetaM Expr := do
  let n := 147
  let rec go (k : Nat) (curMotive : Expr) : MetaM Expr := do
    if h : k < n then
      let rem := n - k - 1
      let entry ← mkEntry k
      let nextMotive ← withLocalDeclD `j (mkApp (mkConst ``Fin) (mkNatLit rem)) fun j => do
        let jSucc ← mkAppOptM ``Fin.succ #[some (mkNatLit rem), some j]
        mkLambdaFVars #[j] (mkApp curMotive jSucc).headBeta
      let rest ← go (k + 1) nextMotive
      withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit (rem + 1))) fun i => do
        let res ← mkAppOptM ``Fin.cases #[some (mkNatLit rem), some curMotive, some entry, some rest, some i]
        mkLambdaFVars #[i] res
    else
      withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 0)) fun i => do
        let e ← mkAppOptM ``Fin.elim0 #[some (mkApp curMotive i).headBeta, some i]
        mkLambdaFVars #[i] e
  termination_by n - k
  go 0 motive

set_option maxHeartbeats 2000000 in
-- Generating concrete Fin 147 dispatch tables for L014Source, L014InTok, L014InTEUC, L014OutPost.
run_cmd liftTermElabM do
  let pairs ← l014MemberNames
  let fin147 := mkApp (mkConst ``Fin) (mkNatLit 147)
  let inC := mkConst ``In
  let outC := mkConst ``Out

  -- 1. `L014Source : (i : Fin 147) → In i → Result (Out i)`
  let srcMotive ← withLocalDeclD `i fin147 fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i]))
  let srcVal ← buildFin147 srcMotive fun k => do
    let (_, srcName) := pairs[k]!
    let srcConst := mkConst srcName
    let arity ← forallTelescope (← inferType srcConst) fun xs _ => pure xs.size
    let inTy ← whnf (mkApp inC (← mkAppOptM ``OfNat.ofNat #[some fin147, some (mkNatLit k), none]))
    withLocalDeclD `x inTy fun x => do
      let args ← unpackTuple x arity
      let body := mkAppN srcConst args
      mkLambdaFVars #[x] body
  let srcTy ← withLocalDeclD `i fin147 fun i => do
    mkForallFVars #[i] (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i]))
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014Source
    levelParams := []
    type := srcTy
    value := srcVal
    hints := .regular 0
    safety := .safe
  })

  -- 2. `L014SourceTok : (i : Fin 147) → limits.CancelToken → In i → Result (Out i)`
  -- Applies `HasWithToken.setTok` directly per token-bearing argument (avoiding nested tuple `setTok` blowup on 50-tuples).
  let srcTokMotive ← withLocalDeclD `i fin147 fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkConst ``limits.CancelToken) (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i])))
  let srcTokVal ← buildFin147 srcTokMotive fun k => do
    let (_, srcName) := pairs[k]!
    let srcConst := mkConst srcName
    let arity ← forallTelescope (← inferType srcConst) fun xs _ => pure xs.size
    let inTy ← whnf (mkApp inC (← mkAppOptM ``OfNat.ofNat #[some fin147, some (mkNatLit k), none]))
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ =>
    withLocalDeclD `x inTy fun x => do
      let rawArgs ← unpackTuple x arity
      let tokArgs ← rawArgs.mapM fun xi => do
        if mentionsTokenTy (← inferType xi) then
          mkAppM ``HasWithToken.setTok #[tok₀, xi]
        else
          pure xi
      mkLambdaFVars #[tok₀, x] (mkAppN srcConst tokArgs)
  let srcTokTy ← withLocalDeclD `i fin147 fun i => do
    mkForallFVars #[i] (← mkArrow (mkConst ``limits.CancelToken) (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i])))
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014SourceTok
    levelParams := []
    type := srcTokTy
    value := srcTokVal
    hints := .regular 0
    safety := .safe
  })

  -- 3. `L014InTEUC : term.Terms → env.Environment → synthetic.Context → (i : Fin 147) → In i → Prop`
  let teucTy ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `i fin147 fun i => do
      mkForallFVars #[t₀, env₀, ctx₀, i] (← mkArrow (mkApp inC i) (mkSort Level.zero))
  let teucVal ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ => do
      let m ← withLocalDeclD `i fin147 fun i => do
        mkLambdaFVars #[i] (← mkArrow (mkApp inC i) (mkSort Level.zero))
      let tbl ← buildFin147 m fun k => do
        let inTy ← whnf (mkApp inC (← mkAppOptM ``OfNat.ofNat #[some fin147, some (mkNatLit k), none]))
        withLocalDeclD `x inTy fun x => do
          let res ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, x]
          mkLambdaFVars #[x] res
      mkLambdaFVars #[t₀, env₀, ctx₀] tbl
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014InTEUC
    levelParams := []
    type := teucTy
    value := teucVal
    hints := .regular 0
    safety := .safe
  })

  -- 4. `L014OutPost : term.Terms → env.Environment → synthetic.Context → limits.CancelToken → (i : Fin 147) → In i → Out i → Prop`
  let l014SrcTokC := mkConst `Layered.Stateful.EvalPollSim.L014.L014SourceTok
  let postTy ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ =>
    withLocalDeclD `i fin147 fun i => do
      mkForallFVars #[t₀, env₀, ctx₀, tok₀, i] (← mkArrow (mkApp inC i) (← mkArrow (mkApp outC i) (mkSort Level.zero)))
  let postVal ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ => do
      let m ← withLocalDeclD `i fin147 fun i => do
        mkLambdaFVars #[i] (← mkArrow (mkApp inC i) (← mkArrow (mkApp outC i) (mkSort Level.zero)))
      let tbl ← buildFin147 m fun k => do
        let kFin ← mkAppOptM ``OfNat.ofNat #[some fin147, some (mkNatLit k), none]
        let inTy ← whnf (mkApp inC kFin)
        let outTy ← whnf (mkApp outC kFin)
        withLocalDeclD `x inTy fun x =>
        withLocalDeclD `w outTy fun w => do
          let lhs := mkApp3 l014SrcTokC kFin tok₀ x
          if k == 65 || k == 94 then
            -- Special `back2`-preserving existential postcondition for `conv_{lambdas,pis}.call_mut`
            let clTy := if k == 65 then mkConst ``nbe.Engine.conv_lambdas.closure
                        else mkConst ``nbe.Engine.conv_pis.closure
            let fnTy ← mkArrow clTy clTy
            let w1 ← mkAppM ``Prod.fst #[w]
            let w2 ← mkAppM ``Prod.snd #[w]
            let w21 ← mkAppM ``Prod.fst #[w2]
            let w22 ← mkAppM ``Prod.snd #[w2]
            let w222 ← mkAppM ``Prod.snd #[w22]
            let w2222 ← mkAppM ``Prod.snd #[w222]
            let w21Tok ← mkAppM ``HasWithToken.setTok #[tok₀, w21]
            let eqPart ← withLocalDeclD `b fnTy fun b =>
              withLocalDeclD `b1 fnTy fun b1 => do
                let p4 ← mkAppM ``Prod.mk #[b1, w2222]
                let p3 ← mkAppM ``Prod.mk #[b, p4]
                let p2 ← mkAppM ``Prod.mk #[w21Tok, p3]
                let p1 ← mkAppM ``Prod.mk #[w1, p2]
                let eq ← mkEq lhs (← mkAppM ``Result.ok #[p1])
                let ex1 ← mkAppM ``Exists #[← mkLambdaFVars #[b1] eq]
                mkAppM ``Exists #[← mkLambdaFVars #[b] ex1]
            let wfPart ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, mkApp w2222 w21]
            let backTokEq ← mkEq (mkApp w2222 w21Tok) (← mkAppM ``HasWithToken.setTok #[tok₀, mkApp w2222 w21])
            let wfAndBack ← mkAppM ``And #[wfPart, backTokEq]
            let res ← mkAppM ``And #[eqPart, wfAndBack]
            mkLambdaFVars #[x, w] res
          else
            let wTok ← mkAppM ``HasWithToken.setTok #[tok₀, w]
            let eqPart ← mkEq lhs (← mkAppM ``Result.ok #[wTok])
            let wfPart ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, w]
            let res ← mkAppM ``And #[eqPart, wfPart]
            mkLambdaFVars #[x, w] res
      mkLambdaFVars #[t₀, env₀, ctx₀, tok₀] tbl
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014OutPost
    levelParams := []
    type := postTy
    value := postVal
    hints := .regular 0
    safety := .safe
  })

/-- The combined `Body.mutual_spec` specification for all 147 members of `L014_0`. -/
def L014Spec (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken)
    (i : Fin 147) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
  (AllReplies (LegalReply pureClosures own) q →
    (∀ used, q = used ++ rest → AllFalsePolls used) →
    L014InTEUC t₀ env₀ ctx₀ i x →
    L014OutPost t₀ env₀ ctx₀ tok₀ i x w)

/-! ### 2. `MBody` lockstep simulation combinators -/

section MBodyComb

variable {I : Type} {InF OutF : I → Type}
  {cc : ∀ i, InF i → Core pureSignature (OutF i)}
  {own : Option InputId} {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
  {tok₀ : limits.CancelToken}

theorem mbody_sim_bind {α β : Type} [HasWithToken α] [HasWithToken β] [TEUCFrame α] [TEUCFrame β]
    {b : MBody pureSignature I InF OutF α} {k : α → MBody pureSignature I InF OutF β}
    {m' : Result α} {k' : α → Result β}
    {q rest : Cursor pureSignature} {w : β}
    (hpre : ∀ i x q w mid, cc i x q = Result.ok (w, mid) → ∃ u, q = u ++ mid)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (b.bind k).evalWith cc (b.bind k).entry q = Result.ok (w, rest))
    (hb : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      (∀ u, q = u ++ mid → AllFalsePolls u) →
      m' = Result.ok (HasWithToken.setTok tok₀ a) ∧ TEUCFrame.holds t₀ env₀ ctx₀ a)
    (hk : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      AllReplies (LegalReply pureClosures own) mid →
      (∀ u, mid = u ++ rest → AllFalsePolls u) →
      TEUCFrame.holds t₀ env₀ ctx₀ a →
      (k a).evalWith cc (k a).entry mid = Result.ok (w, rest) →
      k' (HasWithToken.setTok tok₀ a) = Result.ok (HasWithToken.setTok tok₀ w) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.bind m' k' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨a, mid, hrun1, hrun2⟩ := MBody.evalWith_bind_ok run
  obtain ⟨u₁, hu₁⟩ := member_prefix hpre _ _ hrun1
  obtain ⟨u₂, hu₂⟩ := member_prefix hpre _ _ hrun2
  have hall : AllFalsePolls (u₁ ++ u₂) := hfalse (u₁ ++ u₂) (by rw [List.append_assoc, ← hu₂, ← hu₁])
  have hfb : ∀ u, q = u ++ mid → AllFalsePolls u := fun u hu => by
    have : u = u₁ := List.append_cancel_right (hu.symm.trans hu₁)
    subst this; exact allFalsePolls_append_left hall
  have hfk : ∀ u, mid = u ++ rest → AllFalsePolls u := fun u hu => by
    have : u = u₂ := List.append_cancel_right (hu.symm.trans hu₂)
    subst this; exact allFalsePolls_append_right hall
  have hleg_mid : AllReplies (LegalReply pureClosures own) mid :=
    allReplies_suffix (hu₁ ▸ hleg)
  obtain ⟨hm', hteuc_a⟩ := hb a mid hrun1 hfb
  obtain ⟨hk', hteuc_w⟩ := hk a mid hrun1 hleg_mid hfk hteuc_a hrun2
  exact ⟨by rw [hm', bind_ok]; exact hk', hteuc_w⟩

theorem mbody_sim_bind_lift_same {α β : Type} [HasWithToken β] [TEUCFrame β]
    {m : Result α} {k : α → MBody pureSignature I InF OutF β}
    {k' : α → Result β} {q rest : Cursor pureSignature} {w : β}
    (run : ((MBody.lift m).bind k).evalWith cc ((MBody.lift m).bind k).entry q = Result.ok (w, rest))
    (hk : ∀ a, m = Result.ok a →
      (k a).evalWith cc (k a).entry q = Result.ok (w, rest) →
      k' a = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.bind m k' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨a, ha, hrun2⟩ := bind_lift_ok run
  obtain ⟨hk', hteuc_w⟩ := hk a ha hrun2
  exact ⟨by rw [ha, bind_ok]; exact hk', hteuc_w⟩

theorem mbody_sim_bind_lift {α β : Type} [HasWithToken α] [HasWithToken β] [TEUCFrame α] [TEUCFrame β]
    {m m' : Result α} {k : α → MBody pureSignature I InF OutF β}
    {k' : α → Result β} {q rest : Cursor pureSignature} {w : β}
    (run : ((MBody.lift m).bind k).evalWith cc ((MBody.lift m).bind k).entry q = Result.ok (w, rest))
    (hm : ∀ a, m = Result.ok a →
      m' = Result.ok (HasWithToken.setTok tok₀ a) ∧ TEUCFrame.holds t₀ env₀ ctx₀ a)
    (hk : ∀ a, m = Result.ok a → TEUCFrame.holds t₀ env₀ ctx₀ a →
      (k a).evalWith cc (k a).entry q = Result.ok (w, rest) →
      k' (HasWithToken.setTok tok₀ a) = Result.ok (HasWithToken.setTok tok₀ w) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.bind m' k' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨a, ha, hrun2⟩ := bind_lift_ok run
  obtain ⟨hm', hteuc_a⟩ := hm a ha
  obtain ⟨hk', hteuc_w⟩ := hk a ha hteuc_a hrun2
  exact ⟨by rw [hm', bind_ok]; exact hk', hteuc_w⟩

theorem mbody_sim_lift {α : Type} [HasWithToken α] [TEUCFrame α]
    {m m' : Result α} {q rest : Cursor pureSignature} {w : α}
    (run : (MBody.lift m : MBody pureSignature I InF OutF α).evalWith cc
      (MBody.lift m : MBody pureSignature I InF OutF α).entry q = Result.ok (w, rest))
    (h1 : m = Result.ok w → m' = Result.ok (HasWithToken.setTok tok₀ w))
    (h2 : m = Result.ok w → TEUCFrame.holds t₀ env₀ ctx₀ w) :
    m' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨hm, _⟩ := MBody.evalWith_lift_ok run
  exact ⟨h1 hm, h2 hm⟩

theorem mbody_sim_ite {α : Type} [HasWithToken α] [TEUCFrame α]
    {c : Prop} [Decidable c]
    {tb eb : MBody pureSignature I InF OutF α} {t' e' : Result α}
    {q rest : Cursor pureSignature} {w : α}
    (run : (if c then tb else eb).evalWith cc (if c then tb else eb).entry q = Result.ok (w, rest))
    (ht : c → tb.evalWith cc tb.entry q = Result.ok (w, rest) →
      t' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w)
    (he : ¬ c → eb.evalWith cc eb.entry q = Result.ok (w, rest) →
      e' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    (if c then t' else e') = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  by_cases hc : c
  · have hpos : ∀ m : MBody pureSignature I InF OutF α, m = tb →
        m.evalWith cc m.entry q = tb.evalWith cc tb.entry q := by
      intro m hm; subst hm; rfl
    simp only [hc, ↓reduceIte]; exact ht hc ((hpos _ (by simp [hc])).symm.trans run)
  · have hneg : ∀ m : MBody pureSignature I InF OutF α, m = eb →
        m.evalWith cc m.entry q = eb.evalWith cc eb.entry q := by
      intro m hm; subst hm; rfl
    simp only [hc, ↓reduceIte]; exact he hc ((hneg _ (by simp [hc])).symm.trans run)

theorem mbody_sim_dite {α : Type} [HasWithToken α] [TEUCFrame α]
    {c : Prop} [Decidable c]
    {tb : c → MBody pureSignature I InF OutF α} {eb : ¬ c → MBody pureSignature I InF OutF α}
    {t' : c → Result α} {e' : ¬ c → Result α}
    {q rest : Cursor pureSignature} {w : α}
    (run : (if hc : c then tb hc else eb hc).evalWith cc
      (if hc : c then tb hc else eb hc).entry q = Result.ok (w, rest))
    (ht : ∀ hc : c, (tb hc).evalWith cc (tb hc).entry q = Result.ok (w, rest) →
      t' hc = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w)
    (he : ∀ hc : ¬ c, (eb hc).evalWith cc (eb hc).entry q = Result.ok (w, rest) →
      e' hc = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    (if hc : c then t' hc else e' hc) = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  by_cases hc : c
  · replace run := (evalWith_dite_pos hc).symm.trans run
    simp only [hc, ↓reduceDIte]; exact ht hc run
  · replace run := (evalWith_dite_neg hc).symm.trans run
    simp only [hc, ↓reduceDIte]; exact he hc run

theorem mbody_sim_dite_ite {α : Type} [HasWithToken α] [TEUCFrame α]
    {c : Prop} [Decidable c]
    {tb : c → MBody pureSignature I InF OutF α} {eb : ¬ c → MBody pureSignature I InF OutF α}
    {t' e' : Result α}
    {q rest : Cursor pureSignature} {w : α}
    (run : (if hc : c then tb hc else eb hc).evalWith cc
      (if hc : c then tb hc else eb hc).entry q = Result.ok (w, rest))
    (ht : ∀ hc : c, (tb hc).evalWith cc (tb hc).entry q = Result.ok (w, rest) →
      t' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w)
    (he : ∀ hc : ¬ c, (eb hc).evalWith cc (eb hc).entry q = Result.ok (w, rest) →
      e' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    (if c then t' else e') = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  by_cases hc : c
  · replace run := (evalWith_dite_pos hc).symm.trans run
    simp only [hc, ↓reduceIte]; exact ht hc run
  · replace run := (evalWith_dite_neg hc).symm.trans run
    simp only [hc, ↓reduceIte]; exact he hc run

theorem mbody_sim_uncurry_rhs {α β γ : Type} [HasWithToken γ] [TEUCFrame γ]
    {f' : α → β → Result γ} {p' : α × β} {w : γ}
    (hk : f' p'.1 p'.2 = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.uncurry f' p' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  rw [uncurry_pair_eq]; exact hk

end MBodyComb

/-! ### 3. Sanity checks on `L014Source`, `L014InTok`, `L014InTEUC`, `L014OutPost` -/

theorem l014_outPost_65_eq (t₀ : term.Terms) (env₀ : env.Environment) (ctx₀ : synthetic.Context)
    (tok₀ : limits.CancelToken) (x : In (65 : Fin 147)) (w : Out (65 : Fin 147)) :
    L014OutPost t₀ env₀ ctx₀ tok₀ 65 x w =
      ((∃ b b1, nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
          (HasWithToken.setTok tok₀ x.1) x.2 =
          Result.ok (w.1, HasWithToken.setTok tok₀ w.2.1, b, b1, w.2.2.2.2)) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ (w.2.2.2.2 w.2.1) ∧
        w.2.2.2.2 (HasWithToken.setTok tok₀ w.2.1) = HasWithToken.setTok tok₀ (w.2.2.2.2 w.2.1)) := rfl

end Layered.Stateful.EvalPollSim.L014
