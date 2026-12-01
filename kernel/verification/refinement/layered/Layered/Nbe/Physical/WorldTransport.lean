import Layered.Nbe.WorldMono
import Layered.Nbe.Physical.Inv

/-!
# Engine Invariants under World Extension

The evidence an engine store keeps is a set of derivations over the world; derivations stay valid in
every extension of the world, and so do the store tables that read the world's nodes, levels and
declarations.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe.Physical

variable {W W' : World}

theorem Evidence.mono_world (hX : WorldExtends W W') {T : LocalTable} {o : LocalOrigin} {f : Form}
    (h : Evidence W T o f) : Evidence W' T o f :=
  fun Δ hc ha => (h Δ hc ha).mono_world hX

theorem ConversionEvidence.mono_world (hX : WorldExtends W W') {T : LocalTable} {o : LocalOrigin}
    {a b : CVal} (h : ConversionEvidence W T o a b) : ConversionEvidence W' T o a b :=
  fun Δ hc ha => (h Δ hc ha).imp (·.mono_world hX) (·.mono_world hX)

theorem ScopedEvidence.mono_world (hX : WorldExtends W W') {G : Ghost} {o : LocalOrigin} {s : Nat}
    {f : Form} (h : ScopedEvidence W G o s f) : ScopedEvidence W' G o s f := by
  obtain ⟨info, hi, hd⟩ := h
  exact ⟨info, hi, fun Δ h1 h2 h3 h4 h5 h6 => (hd Δ h1 h2 h3 h4 h5 h6).mono_world hX⟩

theorem InferEvidence.mono_world (hX : WorldExtends W W') {G : Ghost} {o : LocalOrigin} {s : Nat}
    {σ : CEnv} {e : U32} {τ : CVal} (h : InferEvidence W G o s σ e τ) : InferEvidence W' G o s σ e τ :=
  ⟨fun h0 => (h.1 h0).mono_world hX, fun h0 => (h.2.1 h0).mono_world hX,
    fun h0 h1 => (h.2.2 h0 h1).mono_world hX⟩

theorem Avoids.node_some {e : U32} {i : Nat} (h : Avoids W e i) : ∃ n, W.node e = some n := by
  cases h <;> exact ⟨_, ‹_›⟩

/-- A term avoiding some index lies wholly in `W`, so the extension avoids no more indices of it. -/
theorem Avoids.of_world (hX : WorldExtends W W') {e : U32} {N : Nat} (hN : Avoids W e N) :
    ∀ i, Avoids W' e i → Avoids W e i := by
  induction hN with
  | bound hn _ =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all [Avoids.bound]
  | free hn => intro i _; exact .free hn
  | sort hn => intro i _; exact .sort hn
  | const hn => intro i _; exact .const hn
  | nat hn => intro i _; exact .nat hn
  | str hn => intro i _; exact .str hn
  | app hn _ _ iha ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hf ha
    exact .app hn (iha _ hf) (ihb _ ha)
  | lam hn _ _ iha ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hd hb
    exact .lam hn (iha _ hd) (ihb _ hb)
  | pi hn _ _ iha ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hd hb
    exact .pi hn (iha _ hd) (ihb _ hb)
  | letE hn _ _ _ iht ihv ihb =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i ht hv hb
    exact .letE hn (iht _ ht) (ihv _ hv) (ihb _ hb)
  | proj hn _ ihs =>
    intro i h'; have hn' := hX.node _ _ hn
    cases h' <;> simp_all
    rename_i hs
    exact .proj hn (ihs _ hs)

theorem ExactVarsEntry.mono_world (hX : WorldExtends W W') {e : U32} {vars : alloc.vec.Vec U32}
    (h : ExactVarsEntry W e vars) : ExactVarsEntry W' e vars := by
  obtain ⟨hp, hiff⟩ := h
  -- An index beyond every variable is avoided in `W`.
  have hNav : Avoids W e ((vars.val.map (·.val)).sum + 1) := by
    by_contra hna
    obtain ⟨x, hx, hxv⟩ := (hiff _).mpr hna
    have : x.val ≤ (vars.val.map (·.val)).sum := List.le_sum_of_mem (List.mem_map_of_mem hx)
    omega
  exact ⟨hp, fun i => ⟨fun hx ha => (hiff i).mp hx (Avoids.of_world hX hNav i ha),
    fun hn => (hiff i).mpr (fun ha => hn (ha.mono_world hX))⟩⟩

theorem _root_.Layered.Nbe.LvlMatchesSrc.mono_world (hX : WorldExtends W W') {a : verified_arena.Arena level_ast.Univ}
    {r l : U32} (h : LvlMatchesSrc W a r l) : LvlMatchesSrc W' a r l := by
  induction h with
  | zero h1 h2 => exact .zero h1 (hX.srcLevel _ _ h2)
  | param h1 h2 => exact .param h1 (hX.srcLevel _ _ h2)
  | succ h1 h2 _ ih => exact .succ h1 (hX.srcLevel _ _ h2) ih
  | max h1 h2 _ _ iha ihb => exact .max h1 (hX.srcLevel _ _ h2) iha ihb
  | imax h1 h2 _ _ iha ihb => exact .imax h1 (hX.srcLevel _ _ h2) iha ihb

theorem _root_.Layered.Nbe.LvlsMatchesSrc.mono_world (hX : WorldExtends W W') {R : Rd} {l : nbe.List} {js : List U32}
    (h : LvlsMatchesSrc W R l js) : LvlsMatchesSrc W' R l js := by
  obtain ⟨sl, hsl, hfor⟩ := h
  exact ⟨sl, hsl, hfor.imp (fun _ _ hm => hm.mono_world hX)⟩

/-- A declared name keeps its class. -/
theorem _root_.Layered.Nbe.WorldExtends.cls_of_decl (hX : WorldExtends W W') {n : U32} (h : (W.decl n).isSome) :
    W'.cls n = W.cls n := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  unfold World.cls
  rw [hX.decl _ _ hd, hd]

variable {R : Rd} {G : Ghost}

theorem _root_.Layered.Nbe.ImportedTableOK.mono_world (hX : WorldExtends W W') (h : ImportedTableOK W R) :
    ImportedTableOK W' R := fun k r hk => by
  obtain ⟨l, u, h1, h2, h3, h4⟩ := h k r hk
  exact ⟨l, u, h1, hX.level _ _ h2, h3, h4.mono_world hX⟩

theorem _root_.Layered.Nbe.ConstListsTableOK.mono_world (hX : WorldExtends W W') (h : ConstListsTableOK W R) :
    ConstListsTableOK W' R := fun k l hk => by
  obtain ⟨e, n, tus, ls, h1, h2, h3, h4, h5⟩ := h k l hk
  exact ⟨e, n, tus, ls, h1, hX.node _ _ h2, World.args_mono hX h3, h4, h5.mono_world hX⟩

theorem ConstSubstListsOK.mono_world (hX : WorldExtends W W') (h : ConstSubstListsOK W R) :
    ConstSubstListsOK W' R := fun k l hk => by
  obtain ⟨s, e, n, f, tus, us, h1, h2, h3, h4, h5⟩ := h k l hk
  exact ⟨s, e, n, f, tus, us, h1, h2, hX.node _ _ h3, World.args_mono hX h4, h5⟩

theorem LiteralsOK.mono_world (hX : WorldExtends W W') (h : LiteralsOK W R) : LiteralsOK W' R :=
  fun id v hm => (h id v hm).imp (fun ⟨k, h1, h2⟩ => ⟨k, hX.node _ _ h1, h2⟩)
    (fun ⟨s, h1, h2⟩ => ⟨s, hX.node _ _ h1, h2⟩)

theorem SubstIdsOK.mono_world (hX : WorldExtends W W') (h : SubstIdsOK W R) : SubstIdsOK W' R :=
  fun k s1 hk => by
    obtain ⟨n, ls, d, sb, h1, h2, h3, h4, h5, h6⟩ := h k s1 hk
    exact ⟨n, ls, d, sb, h1, h2, hX.decl _ _ h3, h4, h5, h6⟩

theorem KeyEnvCacheOK.mono_world (hX : WorldExtends W W') (h : KeyEnvCacheOK W G R) :
    KeyEnvCacheOK W' G R :=
  { h with
    exactVars := fun e vars hm => ExactVarsEntry.mono_world hX (h.exactVars e vars hm)
    sparseKeys := fun k keyEnv hk => by
      obtain ⟨env1, e, σ, σ', h1, h2, h3, h4, h5, h6⟩ := h.sparseKeys k keyEnv hk
      exact ⟨env1, e, σ, σ', h1, h2, h3, h4.mono_world hX, h5, h6⟩ }

theorem CacheOK.mono_world (hX : WorldExtends W W') (h : CacheOK W G R) : CacheOK W' G R :=
  { h with
    whnf := fun v slot hs hm => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.whnf v slot hs hm
      exact ⟨a, b, h1, h2, h3, h4, h5.mono_world hX⟩
    domain := fun v slot hs hm => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.domain v slot hs hm
      exact ⟨a, b, h1, h2, h3, h4, h5.mono_world hX⟩
    red := fun v slot hs hm hm' => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h.red v slot hs hm hm'
      exact ⟨a, b, h1, h2, h3, h4, h5.mono_world hX⟩
    props := fun v b hm => by
      obtain ⟨a, h1, h2⟩ := h.props v b hm
      exact ⟨a, h1, h2.mono_world hX⟩
    eval := fun k v hk => by
      obtain ⟨env, e, σ, a, h1, h2, h3, h4, h5, h6⟩ := h.eval k v hk
      exact ⟨env, e, σ, a, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    consts := fun k v hk => by
      obtain ⟨s, e, f, a, h1, h2, h3, h4, h5, h6⟩ := h.consts k v hk
      exact ⟨s, e, f, a, h1, h2, h3, h4, h5, fun σ hσ => (h6 σ hσ).mono_world hX⟩
    types := fun v t hm => by
      obtain ⟨a, τ, h1, h2, h3, h4, h5⟩ := h.types v t hm
      exact ⟨a, τ, h1, h2, h3, h4, h5.mono_world hX⟩
    checked := fun k t hk => by
      obtain ⟨sc, v, a, τ, h1, h2, h3, h4, h5, h6⟩ := h.checked k t hk
      exact ⟨sc, v, a, τ, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    infer := fun k entry hk => by
      obtain ⟨env, e, σ, τ, h1, h2, h3, h4, h5, h6⟩ := h.infer k entry hk
      exact ⟨env, e, σ, τ, h1, h2, h3, h4, h5, h6.mono_world hX⟩
    constTypes := fun n l t hm => by
      obtain ⟨us, τ, h1, h2, h3, h4, h5⟩ := h.constTypes n l t hm
      exact ⟨us, τ, h1, h2, h3, h4, h5.mono_world hX⟩
    unfolded := fun n l v hm => by
      obtain ⟨us, d, val, hints, a, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.unfolded n l v hm
      exact ⟨us, d, val, hints, a, σ₀, h1, hX.decl _ _ h2, h3, h4, h5, h6, h7, h8, h9, h10.mono_world hX⟩
    equal := fun idx tbl ht k u hk => by
      obtain ⟨x, y, a, b, h1, h2, h3, h4⟩ := h.equal idx tbl ht k u hk
      exact ⟨x, y, a, b, h1, h2, h3, h4.mono_world hX⟩
    stringTypes := fun e sc t hm => by
      obtain ⟨n, τ, h1, h2, h3, h4, h5, h6⟩ := h.stringTypes e sc t hm
      refine ⟨n, τ, by rw [hX.known]; exact h1.mono_world hX, ?_, h3, h4, h5, h6.mono_world hX⟩
      rw [hX.cls_of_decl h1.2]; exact h2
    insts := fun k v hk => by
      obtain ⟨p, a, vp, va, vr, h1, h2, h3, h4, h5, h6, h7⟩ := h.insts k v hk
      exact ⟨p, a, vp, va, vr, h1, h2, h3, h4, h5, h6, h7.mono_world hX⟩
    literals := LiteralsOK.mono_world hX h.literals
    imported := ImportedTableOK.mono_world hX h.imported
    constLists := ConstListsTableOK.mono_world hX h.constLists
    constSubstLists := ConstSubstListsOK.mono_world hX h.constSubstLists
    keyEnv := KeyEnvCacheOK.mono_world hX h.keyEnv
    substIds := SubstIdsOK.mono_world hX h.substIds }

end Layered.Nbe.Physical
