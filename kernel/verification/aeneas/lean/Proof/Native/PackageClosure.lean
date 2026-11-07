import Proof.Native.Worklist

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Native

/-- A finite set of checked declarations, closed under every dependency
recorded by their comparisons and every member of their loader groups. -/
def CheckedPackage (t : term.Terms) (e : env.Environment) (r : native.Reference)
    (members : List U32) : Prop :=
  ∀ n ∈ members, ∃ out, DeclarationCheck t e r n out ∧
    (∀ k ∈ out.dependencies.val, k ∈ members) ∧
    (∀ group, r.group.contents.lookup n = some group → ∀ k ∈ group.val, k ∈ members)

private def covered (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher
    alloc.alloc.Global) (members : List U32) (n : U32) : Prop :=
  n ∈ cacheKeys seen ∨ n ∈ members

/-- A finite successful traversal accounts for every pending name. Its newly
checked names are closed under dependencies and loader groups modulo names
already visited on entry. -/
theorem PackageTrace.checks {t e r todo seen} (h : PackageTrace t e r todo seen) :
    ∃ members : List U32,
      (∀ n ∈ todo.val, covered seen members n) ∧
      (∀ n ∈ members, ∃ out, DeclarationCheck t e r n out ∧
        (∀ k ∈ out.dependencies.val, covered seen members k) ∧
        (∀ group, r.group.contents.lookup n = some group →
          ∀ k ∈ group.val, covered seen members k)) := by
  induction h with
  | done hempty =>
    exact ⟨[], by simp [hempty], by simp⟩
  | @seen todo rest seen seen' n hp hi tail ih =>
    obtain ⟨members, pending, checked⟩ := ih
    obtain ⟨hfresh, hkeys⟩ := cache_insert_keys Terms.u32_eq_spec hi
    have hn : n ∈ cacheKeys seen := by
      by_contra hnot
      have := hfresh.mpr hnot
      contradiction
    have transport : ∀ k, covered seen' members k → covered seen members k := by
      intro k hk
      rcases hk with hk | hk
      · rcases (hkeys k).mp hk with rfl | hk
        · exact Or.inl hn
        · exact Or.inl hk
      · exact Or.inr hk
    refine ⟨members, ?_, ?_⟩
    · intro k hk
      rw [pop_contents hp] at hk
      rcases List.mem_append.mp hk with hk | hk
      · exact transport k (pending k hk)
      · have : k = n := by simpa using hk
        subst k
        exact Or.inl hn
    · intro k hk
      obtain ⟨out, hc, hd, hg⟩ := checked k hk
      exact ⟨out, hc, fun k hk => transport k (hd k hk),
        fun group hg' k hk => transport k (hg group hg' k hk)⟩
  | @checked todo rest seen seen' n out extended next hp hi hc he hg tail ih =>
    obtain ⟨members, pending, checked⟩ := ih
    obtain ⟨_, hkeys⟩ := cache_insert_keys Terms.u32_eq_spec hi
    have transport : ∀ k, covered seen' members k → covered seen (n :: members) k := by
      intro k hk
      rcases hk with hk | hk
      · rcases (hkeys k).mp hk with rfl | hk
        · exact Or.inr (by simp)
        · exact Or.inl hk
      · exact Or.inr (List.mem_cons_of_mem _ hk)
    have hrest : ∀ k ∈ rest.val, k ∈ next.val := by
      have he := extend_owned_contents he
      rcases hg with ⟨_, rfl⟩ | ⟨group, _, hg⟩
      · intro k hk; rw [he]; exact List.mem_append_left _ hk
      · intro k hk; rw [extend_group_contents hg, he]
        exact List.mem_append_left _ (List.mem_append_left _ hk)
    have hdeps : ∀ k ∈ out.dependencies.val, k ∈ next.val := by
      have he := extend_owned_contents he
      rcases hg with ⟨_, rfl⟩ | ⟨group, _, hg⟩
      · intro k hk; rw [he]; exact List.mem_append_right _ hk
      · intro k hk; rw [extend_group_contents hg, he]
        exact List.mem_append_left _ (List.mem_append_right _ hk)
    have hgroup : ∀ group, r.group.contents.lookup n = some group →
        ∀ k ∈ group.val, k ∈ next.val := by
      intro group hf k hk
      rcases hg with ⟨hno, _⟩ | ⟨group', hf', hg⟩
      · rw [hno] at hf; contradiction
      · cases Option.some.inj (hf.symm.trans hf')
        rw [extend_group_contents hg]
        exact List.mem_append_right _ hk
    refine ⟨n :: members, ?_, ?_⟩
    · intro k hk
      rw [pop_contents hp] at hk
      rcases List.mem_append.mp hk with hk | hk
      · exact transport k (pending k (hrest k hk))
      · have : k = n := by simpa using hk
        subst k
        exact Or.inr (by simp)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨out, hc, fun k hk => transport k (pending k (hdeps k hk)),
          fun group hf k hk => transport k (pending k (hgroup group hf k hk))⟩
      · obtain ⟨out, hc, hd, hg⟩ := checked k hk
        exact ⟨out, hc, fun k hk => transport k (hd k hk),
          fun group hf k hk => transport k (hg group hf k hk)⟩

/-- Starting with an empty visited set yields a closed checked package
containing every initial root, including all dependency and group members. -/
theorem PackageTrace.closed {t e r todo seen} (h : PackageTrace t e r todo seen)
    (hempty : cacheKeys seen = []) :
    ∃ members, (∀ n ∈ todo.val, n ∈ members) ∧ CheckedPackage t e r members := by
  obtain ⟨members, pending, checked⟩ := h.checks
  have transport : ∀ n, covered seen members n → n ∈ members := by
    simp [covered, hempty]
  exact ⟨members, fun n hn => transport n (pending n hn), fun n hn => by
    obtain ⟨out, hc, hd, hg⟩ := checked n hn
    exact ⟨out, hc, fun k hk => transport k (hd k hk),
      fun group hf k hk => transport k (hg group hf k hk)⟩⟩

end Kernel.Proof.Native
