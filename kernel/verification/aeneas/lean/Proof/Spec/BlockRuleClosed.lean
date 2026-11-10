import Proof.Spec.BlockRecursorPackage

open ConLeche ConLeche.SetTheory

namespace Kernel.Proof.ModelConstruction
open Semantics ConLeche.Term ConLeche.Verify
open Kernel.Proof.Inductive (Local GeneratedPackage Constructor ConstructorView Minor Rule Recursor Block
  LocalSupport Checking mentionsLocal bindLambda apps arguments generatedRule generatedRecursor ruleRight
  RecursorRulesChecked RulePreservesType)

/-- A phase's typed term mentions only locals of its telescope. -/
theorem interpretation_hasType_support {environment : env.Environment} {parameters : List Name}
    {Γ : List Local} {check : Bool} {e t : ConLeche.Expr}
    (h : (Checking.interpretation environment parameters).hasType Γ check e t) :
    LocalSupport (Γ.map Local.id) e := by
  obtain ⟨rename, he, -, -⟩ := h
  refine localSupport_of_rename rename.injective ?_
  simpa [List.map_map, Function.comp_def, Kernel.Proof.Inductive.Local.rename] using he

/-- Abstracting a local keeps every other local's mentions. -/
theorem mentionsLocal_abstract1_of_ne {y x : Nat} (hne : y ≠ x) :
    ∀ (e : ConLeche.Expr) (k : Nat), mentionsLocal y e = true → mentionsLocal y (e.abstract1 x k) = true := by
  intro e
  induction e with
  | fvar i t _ =>
    intro k h
    have hi : y = i := by simpa [mentionsLocal] using h
    subst hi
    simp only [ConLeche.Expr.abstract1]
    split
    · next heq => exact absurd heq hne
    · exact h
  | app a b iha ihb | lam a b iha ihb | forallE a b iha ihb =>
    intro k h
    simp only [mentionsLocal, Bool.or_eq_true] at h
    simp only [ConLeche.Expr.abstract1, mentionsLocal, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (iha _ h)
    · exact Or.inr (ihb _ h)
  | letE a v b iha ihv ihb =>
    intro k h
    simp only [mentionsLocal, Bool.or_eq_true] at h
    simp only [ConLeche.Expr.abstract1, mentionsLocal, Bool.or_eq_true]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (iha _ h))
    · exact Or.inl (Or.inr (ihv _ h))
    · exact Or.inr (ihb _ h)
  | proj n j a ih => intro k h; exact ih k h
  | bvar | sort | const | lit => intro k h; simp [mentionsLocal] at h

/-- A λ-telescope mentions every local its types or body mention, except its own locals. -/
theorem bindLambda_mentions_of_tele : ∀ (xs : List Local) (body : ConLeche.Expr) (y : Nat),
    TeleMentions xs body y → y ∉ xs.map Local.id → mentionsLocal y (bindLambda xs body) = true
  | [], body, y, h, _ => by
    rcases h with h | ⟨x, hx, -⟩
    · exact h
    · exact nomatch hx
  | x :: xs, body, y, h, hy => by
    simp only [List.map_cons, List.mem_cons, not_or] at hy
    show mentionsLocal y (.lam x.type ((bindLambda xs body).abstract1 x.id 0)) = true
    simp only [mentionsLocal, Bool.or_eq_true]
    rcases h with h | ⟨z, hz, hzy⟩
    · exact Or.inr (mentionsLocal_abstract1_of_ne hy.1 _ 0
        (bindLambda_mentions_of_tele xs body y (Or.inl h) hy.2))
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl hzy
      · exact Or.inr (mentionsLocal_abstract1_of_ne hy.1 _ 0
          (bindLambda_mentions_of_tele xs body y (Or.inr ⟨z, hz, hzy⟩) hy.2))

/-- A λ-telescope supported by its own locals mentions only them in its types and body. -/
theorem teleMentions_mem_of_support {xs : List Local} {body : ConLeche.Expr}
    (h : LocalSupport (xs.map Local.id) (bindLambda xs body)) {y : Nat} (hy : TeleMentions xs body y) :
    y ∈ xs.map Local.id := by
  by_contra hn
  exact hn (h.mentions y (bindLambda_mentions_of_tele xs body y hy hn))

namespace Pkg

variable (b : GeneratedPackage)

/-- The generated computation rule of the block's constructor `k`, with its minor premise. -/
def rule (ctor : Constructor) (m : Minor) : Rule :=
  generatedRule b.recnames (b.generation.universes.map Level.param) (params b) (motiveLocals b) (minorLocals b)
    ctor m

/-- The generated rule's body: the minor applied to the fields and the recursive calls. -/
def ruleBody (m : Minor) : ConLeche.Expr :=
  apps m.minor.expr (arguments m.fields ++ m.recursive.map fun (f, r) =>
    Kernel.Proof.Inductive.recursiveCall b.recnames (b.generation.universes.map Level.param) (params b)
      (motiveLocals b) (minorLocals b) f r)

end Pkg

theorem bindLambda_append (xs ys : List Local) (body : ConLeche.Expr) :
    bindLambda (xs ++ ys) body = bindLambda xs (bindLambda ys body) := by
  simp [bindLambda, List.foldr_append]

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {k : Nat} {x : α} {y : β},
      xs[k]? = some x → ys[k]? = some y → R x y
  | _, _, .nil, _, _, _, h, _ => nomatch h
  | _, _, .cons hr _, 0, _, _, hx, hy => by cases hx; cases hy; exact hr
  | _, _, .cons _ rest, k + 1, _, _, hx, hy => forall₂_getElem? rest hx hy

variable {b : GeneratedPackage}

theorem zip_getElem?_of_mem {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → ∃ k : Nat, xs[k]? = some p.1 ∧ ys[k]? = some p.2
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl, rfl⟩
    · obtain ⟨k, hx, hy⟩ := zip_getElem?_of_mem h
      exact ⟨k + 1, hx, hy⟩

/-- **The generated rule is checked**: the generated rule of a block constructor, at its view and minor, preserves the recursor redex's type over the prefix and the view's fields. -/
theorem Pkg.rule_checked {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) :
    ∃ lhs, RulePreservesType (Checking.interpretation b.phases.withRecursors b.recursorUniverses)
      (Pkg.prefixLocals b ++ view.fields) lhs
      (ruleRight (Pkg.rule b ctor m) (Pkg.params b) (Pkg.motiveLocals b) (Pkg.minorLocals b) view.fields) := by
  obtain ⟨-, -, -, hctors, -⟩ := b.generation.checked.shape
  obtain ⟨-, -, -, i, hi, hname, -⟩ := hctors ctor (List.mem_of_getElem? hc)
  obtain ⟨mo, hmo⟩ : ∃ mo, (i, mo) ∈ b.block.formers.zip b.generation.motives := by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
    have hlen := b.generation.motivesChecked.length_eq
    have hn' : n < b.generation.motives.length := by
      have := (List.getElem?_eq_some_iff.mp hn).1; omega
    refine ⟨b.generation.motives[n], ?_⟩
    rw [List.mem_iff_getElem?]
    exact ⟨n, by simp [List.getElem?_zip_eq_some, hn, List.getElem?_eq_getElem hn']⟩
  have hrec : generatedRecursor b.block b.recnames b.generation.universes (Pkg.params b)
      (b.generation.motives.map (·.motive)) (b.generation.minors.map (·.minor)) b.generation.k i mo
      (b.block.constructors.zip b.generation.minors) ∈ b.generated :=
    (congrArg (fun L => _ ∈ L) b.generation.declarations).mpr (List.mem_map.mpr ⟨(i, mo), hmo, rfl⟩)
  have hrule : Pkg.rule b ctor m ∈ (generatedRecursor b.block b.recnames b.generation.universes (Pkg.params b)
      (b.generation.motives.map (·.motive)) (b.generation.minors.map (·.minor)) b.generation.k i mo
      (b.block.constructors.zip b.generation.minors)).rules := by
    refine List.mem_map.mpr ⟨(ctor, m), List.mem_filter.mpr ⟨?_, by simp [hname]⟩, rfl⟩
    rw [List.mem_iff_getElem?]
    exact ⟨k, by simp [List.getElem?_zip_eq_some, hc, hm]⟩
  obtain ⟨c', view', hmem, hctor, -, -, hpres⟩ := b.generation.rulesChecked _ hrec _ hrule
  obtain ⟨k', hc', hv'⟩ := zip_getElem?_of_mem hmem
  have hk : k' = k := by
    have hnd := b.generation.checked.shape.2.1
    rw [List.nodup_append] at hnd
    have hnd' := hnd.2.1
    have h1 : (b.block.constructors.map (·.signature.name))[k']? = some ctor.signature.name := by
      simp [hc', ← hctor]; rfl
    have h2 : (b.block.constructors.map (·.signature.name))[k]? = some ctor.signature.name := by
      simp [hc]
    exact (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp hc').1) hnd').mp
      (h1.trans h2.symm)
  subst hk
  rw [hv] at hv'
  cases hv'
  exact ⟨_, hpres⟩

/-- The generated rule closes its body over the prefix and the constructor's fields. -/
theorem Pkg.rule_rhs (ctor : Constructor) (m : Minor) :
    (Pkg.rule b ctor m).rhs = bindLambda (Pkg.prefixLocals b ++ m.fields) (Pkg.ruleBody b m) := by
  simp only [Pkg.rule, generatedRule, Pkg.prefixLocals, bindLambda_append, Pkg.ruleBody]

/-- **The generated rule mentions only its own locals**: every local its binder types or body mention is a prefix local or one of the constructor's fields. -/
theorem Pkg.rule_teleMentions {k : Nat} {ctor : Constructor} {view : ConstructorView} {m : Minor}
    (hc : b.block.constructors[k]? = some ctor) (hv : b.generation.checked.views[k]? = some view)
    (hm : b.generation.minors[k]? = some m) {y : Nat}
    (hy : TeleMentions (Pkg.prefixLocals b ++ m.fields) (Pkg.ruleBody b m) y) :
    y ∈ (Pkg.prefixLocals b ++ m.fields).map Local.id := by
  have hmc := forall₂_getElem? b.generation.minorsChecked (k := k) (x := (ctor, view))
    (by simp [List.getElem?_zip_eq_some, hc, hv]) hm
  obtain ⟨lhs, expected, actual, -, hrhs, -⟩ := Pkg.rule_checked hc hv hm
  have hsup := (localSupport_apps _ _ (interpretation_hasType_support hrhs)).1
  rw [Pkg.rule_rhs, ← hmc.1] at hsup
  exact teleMentions_mem_of_support hsup hy

theorem map_sublist_flatMap {α β : Type} {g : α → β} {f : α → List β} (h : ∀ a, g a ∈ f a) :
    ∀ l : List α, (l.map g).Sublist (l.flatMap f)
  | [] => List.Sublist.slnil
  | a :: l => by
    simp only [List.map_cons, List.flatMap_cons]
    exact (List.singleton_sublist.mpr (h a)).append (map_sublist_flatMap h l)

theorem minor_mem_locals (m : Minor) : m.minor ∈ m.locals := by simp [Minor.locals]

/-- **Prefix locals and a minor's own locals are distinct**: the prefix with any sublist of one minor premise's locals that leaves out the minor itself has distinct ids. -/
theorem Pkg.prefix_nodup {k : Nat} {m : Minor} (hm : b.generation.minors[k]? = some m) {S : List Local}
    (hS : (S ++ [m.minor]).Sublist m.locals) :
    ((Pkg.prefixLocals b ++ S).map Local.id).Nodup := by
  have hd := b.generation.distinctLocals
  have hk : k < b.generation.minors.length := (List.getElem?_eq_some_iff.mp hm).1
  have hsplit : b.generation.minors =
      b.generation.minors.take k ++ m :: b.generation.minors.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k b.generation.minors]
    rw [List.drop_eq_getElem_cons hk, (List.getElem?_eq_some_iff.mp hm).2]
  set pre := b.generation.minors.take k
  set post := b.generation.minors.drop (k + 1)
  have hsub : (Pkg.params b ++ b.generation.motives.map (·.motive) ++
      (pre.map (·.minor) ++ (S ++ [m.minor]) ++ post.map (·.minor))).Sublist
      (b.generation.checked.params ++
        b.generation.motives.flatMap (fun m => m.indices ++ [m.major, m.motive]) ++
        b.generation.minors.flatMap Minor.locals) := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    refine ((List.Sublist.refl _).append (map_sublist_flatMap (fun a => by simp) _)).append ?_
    have h := ((map_sublist_flatMap minor_mem_locals pre).append hS).append
      (map_sublist_flatMap minor_mem_locals post)
    simpa only [List.append_assoc] using h
  have hperm : (Pkg.prefixLocals b ++ S).Perm (Pkg.params b ++ b.generation.motives.map (·.motive) ++
      (pre.map (·.minor) ++ (S ++ [m.minor]) ++ post.map (·.minor))) := by
    have hmin : Pkg.minorLocals b = pre.map (·.minor) ++ m.minor :: post.map (·.minor) := by
      simp only [Pkg.minorLocals]
      conv_lhs => rw [hsplit]
      simp
    rw [Pkg.prefixLocals, hmin, Pkg.motiveLocals, List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  exact (hperm.map Local.id).nodup_iff.mpr ((hsub.map Local.id).nodup hd)

end Kernel.Proof.ModelConstruction
