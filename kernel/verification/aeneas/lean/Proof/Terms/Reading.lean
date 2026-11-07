import Proof.Terms.ExprOps
import Proof.Levels.Invariant

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- A node's immediate expression, interpreting its children in the current store. -/
inductive NodeReads (t : term.Terms) (e : env.Environment)
    (locals : U32 → Option ConLeche.Expr) : expr_ast.Node → ConLeche.Expr → Prop
  | bound {i} : NodeReads t e locals (.Bound i) (.bvar i.val)
  | free {i ty} : locals i = some ty → NodeReads t e locals (.Free i) (.fvar i.val ty)
  | sort {i u} : LevelReads e.name_keys t.u.levels i u → NodeReads t e locals (.Sort i) (.sort u)
  | const {n us nm levels} : NameReads e.name_keys n nm →
      List.Forall₂ (LevelReads e.name_keys t.u.levels) (universeIds us) levels →
      NodeReads t e locals (.Const n us) (.const (ConLeche.Name.ofLeanName nm) levels)
  | app {f a F A} : ExprReads t e locals f F → ExprReads t e locals a A →
      NodeReads t e locals (.App f a) (.app F A)
  | lam {a b A B} : ExprReads t e locals a A → ExprReads t e locals b B →
      NodeReads t e locals (.Lam a b) (.lam A B)
  | pi {a b A B} : ExprReads t e locals a A → ExprReads t e locals b B →
      NodeReads t e locals (.Pi a b) (.forallE A B)
  | letE {a v b A V B} : ExprReads t e locals a A → ExprReads t e locals v V →
      ExprReads t e locals b B → NodeReads t e locals (.Let a v b) (.letE A V B)
  | proj {n i a nm A} : NameReads e.name_keys n nm → ExprReads t e locals a A →
      NodeReads t e locals (.Proj n i a) (.proj (ConLeche.Name.ofLeanName nm) i.val A)
  | nat {b n} : NatReads (alloc.sync.Arc.deref b) n →
      NodeReads t e locals (.Nat b) (.lit (.natVal n))
  | str {s} : NodeReads t e locals (.Str s) (.lit (.strVal (alloc.sync.Arc.deref s)))

theorem NodeReads.at {t e locals node x i} (h : NodeReads t e locals node x)
    (hi : (arenaData t.scope.nodes)[i.val]? = some node) : ExprReads t e locals i x := by
  cases h with
  | bound => exact .bound hi
  | free hl => exact .free hi hl
  | sort hu => exact .sort hi hu
  | const hn hu => exact .const hi hn hu
  | app hf ha => exact .app hi hf ha
  | lam ha hb => exact .lam hi ha hb
  | pi ha hb => exact .pi hi ha hb
  | letE ha hv hb => exact .letE hi ha hv hb
  | proj hn ha => exact .proj hi hn ha
  | nat hn => exact .nat hi hn
  | str => exact .str hi

theorem exprReads_node {t e locals i x} (h : ExprReads t e locals i x) :
    ∃ node, (arenaData t.scope.nodes)[i.val]? = some node ∧ NodeReads t e locals node x := by
  cases h with
  | bound hi => exact ⟨_, hi, .bound⟩
  | free hi hl => exact ⟨_, hi, .free hl⟩
  | sort hi hu => exact ⟨_, hi, .sort hu⟩
  | const hi hn hu => exact ⟨_, hi, .const hn hu⟩
  | app hi hf ha => exact ⟨_, hi, .app hf ha⟩
  | lam hi ha hb => exact ⟨_, hi, .lam ha hb⟩
  | pi hi ha hb => exact ⟨_, hi, .pi ha hb⟩
  | letE hi ha hv hb => exact ⟨_, hi, .letE ha hv hb⟩
  | proj hi hn ha => exact ⟨_, hi, .proj hn ha⟩
  | nat hi hn => exact ⟨_, hi, .nat hn⟩
  | str hi => exact ⟨_, hi, .str⟩

theorem NodeReads.mono {t t' e e' locals node x} (h : NodeReads t e locals node x)
    (he : ReadingExtends t t' e e') : NodeReads t' e' locals node x := by
  cases h with
  | bound => exact .bound
  | free hl => exact .free hl
  | sort hu => exact .sort (hu.mono he.names he.levels)
  | const hn hu => exact .const (hn.mono he.names) (hu.imp fun _ _ h => h.mono he.names he.levels)
  | app hf ha => exact .app (hf.mono he) (ha.mono he)
  | lam ha hb => exact .lam (ha.mono he) (hb.mono he)
  | pi ha hb => exact .pi (ha.mono he) (hb.mono he)
  | letE ha hv hb => exact .letE (ha.mono he) (hv.mono he) (hb.mono he)
  | proj hn ha => exact .proj (hn.mono he.names) (ha.mono he)
  | nat hn => exact .nat hn
  | str => exact .str

/-- Topological ordering of expression children; names, universe levels, and free locals have separate namespaces. -/
def Earlier (node : expr_ast.Node) (i : Nat) : Prop :=
  match node with
  | .App a b | .Lam a b | .Pi a b => a.val < i ∧ b.val < i
  | .Let a v b => a.val < i ∧ v.val < i ∧ b.val < i
  | .Proj _ _ a => a.val < i
  | _ => True

/-- Reflexive reading preservation for every namespace. -/
theorem readingExtends_refl (t : term.Terms) (e : env.Environment) : ReadingExtends t t e e :=
  ⟨.refl _, .refl _, .refl _⟩

theorem readingExtends_trans {t t' t'' e e' e''}
    (h : ReadingExtends t t' e e') (h' : ReadingExtends t' t'' e' e'') :
    ReadingExtends t t'' e e'' :=
  ⟨h.nodes.trans h'.nodes, h.levels.trans h'.levels, h.names.trans h'.names⟩

end Kernel.Proof.Terms
