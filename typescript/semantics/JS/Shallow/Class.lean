import JS.Shallow.Inst

/-!
# Classes

The link of a method: a call of the method's closure with an instance of the class as its `this`
runs the method's body with that instance as the receiver (`link_method`); the caller sees the
instance's new fields (`callPost_exitM`). An instance at a location (`InstAt`) holds its fields,
has its class's prototype, and is, with its object fields, newer than the realm.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- An instance with the fields `fs` at `l`, with the prototype `P`, newer than the realm with its
object fields. -/
def InstAt (s realm : State) (l P : Loc) (fs : List (PropertyKey × SVal)) : Prop :=
  (SVal.inst fs).Holds s l ∧ (SVal.inst fs).Ok ∧ protoOf s l = some P ∧ realm.objs.size ≤ l ∧
    ∀ m ∈ (SVal.inst fs).inner s l, realm.objs.size ≤ m

section link

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ]

/-- A call of a method whose body simulates `m` from the shallow state `s₀` of its receiver `r`, an
instance at `thisL`, and its arguments, which hold no instances and none of the receiver's
objects. -/
theorem link_method {s realm : State} {l : Loc} {o : Obj} {cl : Closure} {body : List Stmt}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : SimpleCall cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    {r : ν} (hname : VarNames.name r = "this") {thisL P : Loc} {fs : List (PropertyKey × SVal)}
    (hfs : Vars.val s₀ r = .inst fs) (hrl : L r = thisL) (hinst : InstAt s realm thisL P fs)
    (hown : r ∈ writable → thisL ∈ owned ∧ ∀ m ∈ (SVal.inst fs).inner s thisL, m ∈ owned)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    (hflat : ∀ sl ∈ params, ∀ fs, Vars.val s₀ sl.var ≠ .inst fs)
    (hsep : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      L sl.var ≠ thisL ∧ L sl.var ∉ (SVal.inst fs).inner s thisL)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable) [params ++ lex]
      body m [scN] (FnA params))
    {α : Type} {onRet : ρ → σ → Option α} {onOk : σ → Option α} {a : α} (hm : runModel m s₀ onRet onOk = some a)
    {Q : Post Value}
    (hret : ∀ r' s', onRet r' s' = some a → ∀ L sc st' w, sc.take params.length = params →
      RepL (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable) L [s.envs.size] [sc] s' st' →
        Ret.rel s (pins.map Prod.snd) r' w st' → Q.ok w st')
    (hok : ∀ s', onOk s' = some a → ∀ L st',
      RepL (fnCtxR s realm l cl (.object thisL) (some r) [(r, P)] owned pins writable) L [s.envs.size] [scN] s' st' →
        Q.ok .undefined st') :
    Total (callFunction · (.object l) (.object thisL) (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by
  obtain ⟨hd, hok', hproto, hrealm, hinner⟩ := hinst
  have hlt : thisL < s.objs.size := hd.lt rfl
  have hlive : ∀ x, Live [params ++ lex] x → ∃ sl ∈ params, sl.var = x := by
    rintro x ⟨sl, hsl, rfl, hi⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · exact ⟨sl, hsl, rfl⟩
    · rw [hlinit sl hsl] at hi; cases hi
  have hpinner : ∀ sl ∈ params, ∀ (st : State) l, (Vars.val s₀ sl.var).inner st l = [] := by
    intro sl hsl st l
    cases hv : Vars.val s₀ sl.var with
    | inst fs' => exact absurd hv (hflat sl hsl fs')
    | _ => rfl
  have hfsi : (Vars.val s₀ r).inner s (L r) = (SVal.inst fs).inner s thisL := by rw [hfs, hrl]
  refine link_runR hw hrw hrx (by exact hlt) ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins writable hpins
    hoks hobjs hdistinct ?_ ?_ ?_ hbody hm hret hok
  · intro r' hr'
    cases hr'
    refine ⟨hname, by rw [hfs]; rfl, by rw [hfs]; exact hok', by rw [hfs, hrl]; exact hd, by rw [hrl]; exact hrealm,
      fun hwr => .inr (by rw [hrl]; exact (hown hwr).1), fun y hy hoy => ?_, fun p hp => by cases hp⟩
    obtain ⟨sl, hsl, rfl⟩ := hlive y hy
    rw [hrl]; exact (hsep sl hsl hoy).1
  · rintro x (hx | hx) k hk'
    · obtain ⟨sl, hsl, rfl⟩ := hlive x hx
      rw [hpinner sl hsl] at hk'; cases hk'
    · cases hx
      rw [hfsi] at hk'
      refine ⟨hinner k hk', fun hwr => .inr ((hown hwr).2 k hk'), fun y hy hoy => ?_, fun y hy hne => ?_,
        fun p hp => by cases hp⟩
      · rcases hy with hy | hy
        · obtain ⟨sl, hsl, rfl⟩ := hlive y hy
          exact fun e => (hsep sl hsl hoy).2 (e ▸ hk')
        · cases hy; rw [hrl]; exact fun e => hd.inner_ne hk' e.symm
      · rcases hy with hy | hy
        · obtain ⟨sl, hsl, rfl⟩ := hlive y hy
          rw [hpinner sl hsl]; exact List.not_mem_nil
        · cases hy; exact absurd rfl hne
  · intro p hp hx fs' hfs'
    have hp' : p = (r, P) := by simpa [fnCtxR] using hp
    subst hp'
    rw [hrl]; exact hproto

end link

end JS.Shallow
