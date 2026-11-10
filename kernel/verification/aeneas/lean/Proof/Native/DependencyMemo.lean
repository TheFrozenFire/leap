import Proof.Native.ExprTraceGraph

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- Every compared reference constant in the expression memo has its name
on the dependency worklist. This records the side effect of a first visit,
so a memo hit cannot hide a package dependency. -/
def ConstDependencyMemo (m : native.Match) : Prop :=
  ∀ a b n us, (a, b) ∈ cacheKeys m.expressions →
    (Spec.arenaData m.reference.input.t.scope.nodes)[b.val]? = some (.Const n us) →
    n ∈ m.dependencies.val

private theorem ConstDependencyMemo.transport {m out : native.Match}
    (h : ConstDependencyMemo m) (hf : MatchFrame m out)
    (he : out.expressions = m.expressions)
    (hd : ∀ n ∈ m.dependencies.val, n ∈ out.dependencies.val) : ConstDependencyMemo out := by
  intro a b n us hm hn
  exact hd n (h a b n us (by simpa only [he] using hm) (by simpa only [hf.2.2.1] using hn))

private theorem ConstDependencyMemo.insert {m : native.Match} {a b fresh hs deps}
    (h : ConstDependencyMemo m) (hi : ExprInsert m a b fresh hs)
    (hd : ∀ n ∈ m.dependencies.val, n ∈ deps.val)
    (hn : ∀ n us, (Spec.arenaData m.reference.input.t.scope.nodes)[b.val]? =
      some (.Const n us) → n ∈ deps.val) :
    ConstDependencyMemo {m with expressions := hs, dependencies := deps} := by
  obtain ⟨_, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
  intro p q n us hm hr
  rcases (hk (p, q)).mp hm with he | hm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hn n us hr
  · exact hd n (h p q n us hm hr)

private theorem ConstDependencyMemo.nonconst {m : native.Match} {a b fresh hs deps u v}
    (h : ConstDependencyMemo m) (hi : ExprInsert m a b fresh hs)
    (hd : ∀ n ∈ m.dependencies.val, n ∈ deps.val)
    (hr : ExprNodes m a b u v) (storage : MatchStorage m) (hn : ∀ n us, v ≠ .Const n us) :
    ConstDependencyMemo {m with expressions := hs, dependencies := deps} :=
  h.insert hi hd (fun n us hc => False.elim (hn n us (Option.some.inj ((hr.reads storage).2.symm.trans hc))))

/-- Returning finite expression traces retain the dependency recording of
every constant in their memo, including constants encountered before a hit. -/
theorem ExprTrace.constDependencies {m a b out} (h : ExprTrace m a b out)
    (storage : MatchStorage m) (hm : ConstDependencyMemo m) : ConstDependencyMemo out := by
  induction h generalizing storage with
  | hit hi =>
    obtain ⟨hf, hk⟩ := cache_insert_keys Terms.u32_pair_eq_spec hi
    have hseen := of_not_not (fun hn => Bool.noConfusion (hf.mpr hn))
    apply hm.insert hi (fun _ h => h)
    intro n us hn
    exact hm _ _ n us hseen hn
  | bound hi hr | str hi hr =>
    exact hm.nonconst hi (fun _ h => h) hr storage (by intros; intro he; cases he)
  | nat hi hr hd =>
    apply hm.nonconst hi ?_ hr storage (by intros; intro he; cases he)
    rcases hd with rfl | ⟨n, hd⟩
    · exact fun _ h => h
    · intro n hn; rw [hd.members]; exact List.mem_append_left _ hn
  | sort hi hr child =>
    have hm' := hm.nonconst hi (fun _ h => h) hr storage (by intros; intro he; cases he)
    exact hm'.transport child.frame child.memo.expressions
      (fun n hn => by simpa only [child.memo.dependencies] using hn)
  | const hi hr hd hn hlen seq =>
    have hm' := hm.insert hi
      (fun n hn => by rw [hd.members]; exact List.mem_append_left _ hn) (by
        intro n us hc
        cases Option.some.inj ((hr.reads storage).2.symm.trans hc)
        rw [hd.members]
        simp)
    exact hm'.transport seq.frame seq.memo.2.1
      (fun n hn => by simpa only [seq.memo.1] using hn)
  | app hi hr left right ih₁ ih₂ | lam hi hr left right ih₁ ih₂ | pi hi hr left right ih₁ ih₂ =>
    exact ih₂ (storage.frame ((MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ left.growth.1.frame)))
      (ih₁ (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) (hm.nonconst hi (fun _ h => h) hr storage (by intros; intro he; cases he)))
  | letE hi hr first second third ih₁ ih₂ ih₃ =>
    exact ih₃ (storage.frame (((MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ first.growth.1.frame).trans second.growth.1.frame)))
      (ih₂ (storage.frame ((MatchFrame.trans ⟨rfl, rfl, rfl, rfl, rfl⟩ first.growth.1.frame)))
      (ih₁ (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) (hm.nonconst hi (fun _ h => h) hr storage (by intros; intro he; cases he))))
  | proj hi hr hd hn child ih =>
    exact ih (storage.frame ⟨rfl, rfl, rfl, rfl, rfl⟩) (hm.nonconst hi
      (fun n hn => by rw [hd.members]; exact List.mem_append_left _ hn)
      hr storage (by intros; intro he; cases he))

end Kernel.Proof.Native
