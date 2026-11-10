import Proof.Spec.CheckedDependencySafety
import Proof.Spec.ExecutionSupport

open Aeneas Aeneas.Std ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

/-- Syntax dependencies that are not explicit constant nodes. Literal
expansions and projection owners require their package or installer evidence;
they are not certified by the explicit-constant use guard alone. -/
inductive ImplicitDependencyOccurs (W : World) (environment : env.Environment) : U32 → Name → Prop
  | nat {term bytes value nm} : W.node term = some (.Nat bytes) →
      Spec.NatReads (alloc.sync.Arc.deref bytes) value →
      Spec.ExprUses (.lit (.natVal value)) nm → ImplicitDependencyOccurs W environment term nm
  | str {term text nm} : W.node term = some (.Str text) →
      Spec.ExprUses (.lit (.strVal (alloc.sync.Arc.deref text))) nm →
      ImplicitDependencyOccurs W environment term nm
  | projection {term owner index argument nm} : W.node term = some (.Proj owner index argument) →
      Spec.CNameReads environment owner nm → ImplicitDependencyOccurs W environment term nm
  | child {term node child nm} : W.node term = some node → child ∈ nodeChildren node →
      ImplicitDependencyOccurs W environment child nm → ImplicitDependencyOccurs W environment term nm

/-- Explicit constant occurrences lift through every stored syntax edge,
including discarded let annotations and binder domains. -/
theorem constOccurs_parent {W : World} {term node child nm}
    (stored : W.node term = some node) (member : child ∈ nodeChildren node)
    (occurs : ConstOccurs W child nm) : ConstOccurs W term nm := by
  cases node with
  | App fn arg =>
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .appLeft stored occurs
    · exact .appRight stored occurs
  | Lam domain body =>
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .lamType stored occurs
    · exact .lamBody stored occurs
  | Pi domain body =>
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .piType stored occurs
    · exact .piBody stored occurs
  | Let type value body =>
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact .letType stored occurs
    · exact .letValue stored occurs
    · exact .letBody stored occurs
  | Proj owner index argument =>
    simp only [nodeChildren, List.mem_singleton] at member
    subst child
    exact .projArg stored occurs
  | _ => cases member

private theorem dependency_child {W : World} {environment term node child nm}
    (stored : W.node term = some node) (member : child ∈ nodeChildren node)
    (covered : (∃ handle, Spec.CNameReads environment handle nm ∧ ConstOccurs W child handle) ∨
      ImplicitDependencyOccurs W environment child nm) :
    (∃ handle, Spec.CNameReads environment handle nm ∧ ConstOccurs W term handle) ∨
      ImplicitDependencyOccurs W environment term nm := by
  rcases covered with ⟨handle, named, occurs⟩ | implicitUse
  · exact .inl ⟨handle, named, constOccurs_parent stored member occurs⟩
  · exact .inr (.child stored member implicitUse)

universe v
variable {V : Type v}

/-- Every dependency of readable closed source syntax is either an explicit
constant occurrence or a literal/projection dependency. The classification
is exhaustive and uses the actual stored node at every syntax edge. -/
theorem closed_dependency_edge_coverage {W : World} {source : Reading V}
    (matching : ReadingMatches W source) {term expression}
    (reading : Spec.ExprReads source.t source.env Spec.noLocals term expression) :
    ∀ {nm}, Spec.ExprUses expression nm →
      (∃ handle, Spec.CNameReads source.env handle nm ∧ ConstOccurs W term handle) ∨
        ImplicitDependencyOccurs W source.env term nm := by
  induction reading with
  | bound indexed => intro nm use; cases use
  | free indexed absent => cases absent
  | sort indexed level => intro nm use; cases use
  | const indexed named levels =>
    intro nm use
    cases use
    exact .inl ⟨_, ⟨_, named, rfl⟩, .const (by rw [matching.nodes]; exact indexed)⟩
  | app indexed fn arg ihFn ihArg =>
    intro nm use
    have stored := indexed
    rw [← matching.nodes] at stored
    cases use with
    | appLeft use => exact dependency_child stored (by simp [nodeChildren]) (ihFn use)
    | appRight use => exact dependency_child stored (by simp [nodeChildren]) (ihArg use)
  | lam indexed domain body ihDomain ihBody =>
    intro nm use
    have stored := indexed
    rw [← matching.nodes] at stored
    cases use with
    | lamType use => exact dependency_child stored (by simp [nodeChildren]) (ihDomain use)
    | lamBody use => exact dependency_child stored (by simp [nodeChildren]) (ihBody use)
  | pi indexed domain body ihDomain ihBody =>
    intro nm use
    have stored := indexed
    rw [← matching.nodes] at stored
    cases use with
    | piType use => exact dependency_child stored (by simp [nodeChildren]) (ihDomain use)
    | piBody use => exact dependency_child stored (by simp [nodeChildren]) (ihBody use)
  | letE indexed type value body ihType ihValue ihBody =>
    intro nm use
    have stored := indexed
    rw [← matching.nodes] at stored
    cases use with
    | letType use => exact dependency_child stored (by simp [nodeChildren]) (ihType use)
    | letValue use => exact dependency_child stored (by simp [nodeChildren]) (ihValue use)
    | letBody use => exact dependency_child stored (by simp [nodeChildren]) (ihBody use)
  | proj indexed named argument ihArg =>
    intro nm use
    have stored := indexed
    rw [← matching.nodes] at stored
    cases use with
    | projName => exact .inr (.projection stored ⟨_, named, rfl⟩)
    | projArg use => exact dependency_child stored (by simp [nodeChildren]) (ihArg use)
  | nat indexed literal =>
    intro nm use
    exact .inr (.nat (by rw [matching.nodes]; exact indexed) literal use)
  | str indexed =>
    intro nm use
    exact .inr (.str (by rw [matching.nodes]; exact indexed) use)

/-- Actual full inference rules out flagged explicit dependencies. The
remaining syntax edges are precisely the implicit literal/projection cases;
the theorem assumes neither cleanliness nor history edge-guard coverage. -/
theorem checked_dependency_edge_cases {history snapshot : Spec.DeclHistory}
    {W names engine term expression nm frame captured result} {source : Reading V}
    (unique : (history.installed.map (fun entry => entry.declaration.name)).Nodup)
    (state : Spec.HistorySnapshot snapshot engine.t engine.env)
    (included : ∀ entry ∈ snapshot.installed, entry ∈ history.installed)
    (world : StructuralWorldMatches W names engine)
    (matching : ReadingMatches W source) (environment : source.env = engine.env)
    (reading : Spec.ExprReads source.t source.env Spec.noLocals term expression)
    (use : Spec.ExprUses expression nm)
    (checked : Derives W frame (.infer .full captured term result)) :
    ¬ Spec.Flagged history nm ∨ ImplicitDependencyOccurs W engine.env term nm := by
  rcases closed_dependency_edge_coverage matching reading use with ⟨handle, named, occurs⟩ | implicitUse
  · rw [environment] at named
    exact .inl (checked_constant_not_flagged unique state included world named occurs checked)
  · exact .inr (environment ▸ implicitUse)

end Kernel.Proof.ModelConstruction
