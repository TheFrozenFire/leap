import Proof.Nbe.Judgments

open Aeneas Aeneas.Std

namespace Kernel.Proof.Nbe

/-- A constructor-tagged known successor has the validated Π signature from the known Nat to itself. Opaque axioms with the reserved display do not enable `succLit`. -/
def NatSuccSignature (W : World) : Prop :=
  ∀ n declaration, W.known.nat_succ = some n → W.decl n = some declaration →
    W.cls n = .Constructor →
    ∃ nat domain body domainArgs bodyArgs, W.Known W.known.nat nat ∧
      W.node declaration.ty = some (.Pi domain body) ∧
      W.node domain = some (.Const nat domainArgs) ∧ W.args domainArgs = some [] ∧
      W.node body = some (.Const nat bodyArgs) ∧ W.args bodyArgs = some []

private theorem eval_pi_inv {W Δ σ term dom body value}
    (node : W.node term = some (expr_ast.Node.Pi dom body)) (h : EvalD W Δ σ term value) :
    ∃ capture, value = .pi dom capture body := by
  cases h <;> simp_all

private theorem whnf_pi {W Δ dom capture body value}
    (h : WhnfD W Δ (.pi dom capture body) value) : value = .pi dom capture body := by
  cases h with
  | whnfRefl => rfl
  | whnfStep step _ => cases step

/-- Instantiating the validated known successor signature gives the type of every numeral, including the result of `succLit`. -/
theorem natSucc_instantiated_type {W Δ n us type pi argument result grade k}
    (signature : NatSuccSignature W)
    (known : W.known.nat_succ = some n) (tag : W.cls n = .Constructor)
    (checked : Derives W Δ (.constType n us type))
    (reduced : WhnfD W Δ type pi) (instantiated : InstD W Δ pi argument result) :
    VTypeD W Δ grade (.nat k) result := by
  cases checked with
  | constType declared _ evaluated =>
    obtain ⟨nat, domain, body, _, _, natKnown, node, _, _, codomain, bodyArgs⟩ :=
      signature _ _ known declared tag
    obtain ⟨capture, rfl⟩ := eval_pi_inv node evaluated
    cases whnf_pi reduced
    cases instantiated with
    | instPi evaluated =>
      have value : W.Named nat [] result := by
        cases evaluated with
        | const node args fits eq =>
          rw [codomain] at node
          cases node
          rw [bodyArgs] at args
          cases args
          exact ⟨_, fits, eq⟩
        | _ => simp_all
      exact .vNat natKnown value

/-- Contracting the known successor application to a numeral preserves its full or infer-only value type under the validated signature. -/
theorem succLit_preserves_value_type {W Δ n us k type grade}
    (signature : NatSuccSignature W)
    (known : W.known.nat_succ = some n) (tag : W.cls n = .Constructor)
    (checked : VTypeD W Δ grade
      (.neutral (.const n us .Constructor) [.app (.nat k)]) type) :
    VTypeD W Δ grade (.nat (k + 1)) type := by
  suffices h : ∀ f, Derives W Δ f → ∀ cls, f = .vtype grade (.neutral (.const n us cls) [.app (.nat k)]) type →
      VTypeD W Δ grade (.nat (k + 1)) type from h _ checked _ rfl
  clear checked
  intro f derived
  induction derived with
  | vPiIO pi _ => intro cls hf; cases hf; cases pi
  | vNeutral head spine =>
    intro cls hf
    cases hf
    cases head with
    | headConst _ _ _ constantType =>
      cases spine with
      | spineAppIO reduced _ instantiated rest =>
        cases rest
        exact natSucc_instantiated_type signature known tag constantType reduced instantiated
      | spineAppFull reduced _ _ _ _ _ instantiated rest =>
        cases rest
        exact natSucc_instantiated_type signature known tag constantType reduced instantiated
  | vtypeVariant variant _ ih =>
    intro cls hf
    cases hf
    obtain ⟨_, _, rfl, head, spine⟩ := variant.neutral_inv
    obtain ⟨cls', rfl, -, -⟩ := head.const_inv
    obtain ⟨_, _, rfl, argument, rest⟩ := spine.app_inv
    obtain rfl := argument.nat_inv
    obtain rfl := rest.nil_inv
    exact ih cls' rfl
  | _ => intro cls hf; cases hf

end Kernel.Proof.Nbe
