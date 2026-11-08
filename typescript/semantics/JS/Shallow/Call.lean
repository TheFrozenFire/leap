import JS.Shallow.Loop

/-!
# Calls

`link_call`: a call of a simple function whose body simulates the shallow statement `m` from the
shallow state of its arguments completes the way `m` does. The body runs in the function
environment record of the call, which holds the function scope: the parameters, initialized to
the encodings of the arguments, and the body's declarations, uninitialized. The caller's arrays
passed as arguments are the call's `owned` cells, and its array parameters are pinned to them.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- Discharges that the parameters of a function hold no instances. -/
macro "link_flat" : tactic =>
  `(tactic| (simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]; repeat' first | exact (fun _ h => nomatch h) | constructor))

section

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ]

/-- The fixed parts of a call of the closure `cl` at `l` from `s`, with an earlier world `realm`. -/
def fnCtx (s realm : State) (l : Loc) (cl : Closure) (owned : List Loc) (pins : List (ν × Loc))
    (writable : List ν) : Fn ν :=
  ⟨s, realm, s.envs.size, cl.env, { value := some .undefined, functionObject := some l, newTarget := .undefined },
    s.objs.size, owned, pins, writable, [], none, []⟩

/-- The fixed parts of a call of the closure `cl` at `l` from `s` with the `this` value `thisV`,
the receiver `recv` and the prototypes `protos` of the instance variables. -/
def fnCtxR (s realm : State) (l : Loc) (cl : Closure) (thisV : Value) (recv : Option ν) (protos : List (ν × Loc))
    (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν) : Fn ν :=
  ⟨s, realm, s.envs.size, cl.env, { value := some thisV, functionObject := some l, newTarget := .undefined },
    s.objs.size, owned, pins, writable, [], recv, protos⟩

/-- The scopes of a function body's abrupt completions: the function scope, whose parameters
stay initialized. -/
def FnA (params : Scope ν) (x : List (Scope ν)) : Prop :=
  ∃ sc, x = [sc] ∧ sc.take params.length = params

/-- What the caller's postcondition must accept from the shallow outcome `r` of the body: a normal
completion returns `undefined`, a `return` the encoding of its value; either in a state the
function scope represents. -/
def FnExit (Δ : Fn ν) (params : Scope ν) (scN : Scope ν) (r : Res σ ρ Unit) (Q : Post Value) : Prop :=
  match r with
  | .ok () s' => ∀ L st', RepL Δ L [Δ.fenv] [scN] s' st' → Q.ok .undefined st'
  | .ret v s' => ∀ L sc st' w, sc.take params.length = params → RepL Δ L [Δ.fenv] [sc] s' st' →
      Ret.rel Δ.s₀ (Δ.pins.map Prod.snd) v w st' → Q.ok w st'
  | _ => False

theorem paramBindings_map {L : ν → Loc} {s : σ} (params : Scope ν)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true) :
    paramBindings (params.map fun sl => VarNames.name sl.var)
      (params.map fun sl => (Vars.val s sl.var).enc (L sl.var)) = params.map (bindingOf L s) := by
  induction params with
  | nil => rfl
  | cons sl ps ih =>
    obtain ⟨hi, hm⟩ := hp sl (by simp)
    simp only [List.map_cons, paramBindings, bindingOf, hi, hm, ↓reduceIte]
    rw [ih fun sl' h => hp sl' (by simp [h])]

/-- A call of a simple function whose body simulates `m` from the shallow state `s₀` of the
arguments. -/
theorem link_callR {s realm : State} {l : Loc} {o : Obj} {cl : Closure} {body : List Stmt}
    {thisV : Value} {recv : Option ν} {protos : List (ν × Loc)}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s) (hthis : thisV.Valid s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : SimpleCall cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    (hrecv : RecvOk (fnCtxR s realm l cl thisV recv protos owned pins writable) L [params ++ lex] s₀ s)
    (hinner : InnerOk (fnCtxR s realm l cl thisV recv protos owned pins writable) L [params ++ lex] s₀ s)
    (hprotos : ProtosOk (fnCtxR s realm l cl thisV recv protos owned pins writable) L [params ++ lex] s₀ s)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (fnCtxR s realm l cl thisV recv protos owned pins writable) [params ++ lex] body m [scN] (FnA params))
    (hns : m s₀ ≠ .stuck) {Q : Post Value} (hq : FnExit (fnCtxR s realm l cl thisV recv protos owned pins writable) params scN (m s₀) Q) :
    Total (callFunction · (.object l) thisV (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by
  let Δ : Fn ν := fnCtxR s realm l cl thisV recv protos owned pins writable
  have hvalid : ∀ a ∈ params.map (fun sl => (Vars.val s₀ sl.var).enc (L sl.var)), a.Valid s := by
    intro a ha
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 ha
    cases ho : (Vars.val s₀ sl.var).isObj
    · cases hv : Vars.val s₀ sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]
    · rw [SVal.enc_obj ho]; exact (hobjs sl hsl ho).1.lt ho
  refine callFunction_frame hw ho hk hc hthis hvalid fun σ' hF => ?_
  have hrec : σ'.env? Δ.fenv = some (Δ.record ((params ++ lex).map (bindingOf L s₀))) := by
    have := hF.record
    simp only [Ctx.call, Ctx.record, bodyVars, paramBindings_map params hp] at this
    show σ'.env? s.envs.size = _
    rw [this]
    simp only [Δ, fnCtxR, Fn.record, List.map_append, List.singleton_append, Option.some.injEq,
      EnvRec.mk.injEq, and_true]
    rw [hlex, List.map_map, List.cons_append]
    congr 2
    exact List.map_congr_left fun sl hsl => by simp [bindingOf, hlinit sl hsl]
  have hlive : ∀ x, Live [params ++ lex] x → ∃ sl ∈ params, sl.var = x := by
    rintro x ⟨sl, hsl, rfl, hi⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · exact ⟨sl, hsl, rfl⟩
    · rw [hlinit sl hsl] at hi; cases hi
  have hr : RepL Δ L [Δ.fenv] [params ++ lex] s₀ σ' := by
    refine ⟨hrw, hF.world, hrx.trans hF.ext, KeepsBut.of_extends hF.ext, hrx, Nat.le_refl _,
      hw.closure_env ho hk, .fn hrec, hnd, ?_, ?_, ?_, hpins, (fun p hp => by cases hp),
      RecvOk.kept hrecv hF.ext.kept, InnerOk.kept hinner hF.ext.kept ?_, ProtosOk.kept hprotos hF.ext.kept⟩
    · intro x hx
      obtain ⟨sl, hsl, rfl⟩ := hlive x hx
      exact hoks sl hsl
    · intro x hx hob
      obtain ⟨sl, hsl, rfl⟩ := hlive x hx
      obtain ⟨hd, h1, h2, h3⟩ := hobjs sl hsl hob
      exact ⟨hd.kept hF.ext.kept, h1, fun hw => .inr (h2 hw), .inr (List.mem_map.2 ⟨_, h3, rfl⟩)⟩
    · intro x y hx hy ha hb hne
      obtain ⟨sx, hsx, rfl⟩ := hlive x hx
      obtain ⟨sy, hsy, rfl⟩ := hlive y hy
      exact hdistinct sx hsx sy hsy ha hb hne
    · intro x hx fs hfs
      rcases hx with hx | hx
      · obtain ⟨sl, hsl, rfl⟩ := hlive x hx
        exact (hobjs sl hsl (by rw [hfs]; rfl)).1.lt (by rw [hfs]; rfl)
      · have := (hrecv x hx).2.2.2.1
        rw [hfs] at this
        exact this.lt rfl
  refine Total.mono (hbody Δ.fenv [] s₀ σ' ⟨L, hr⟩ hns) (fun cpl st' hcpl => ?_) (fun v st' hv => ?_)
  · revert hq hcpl
    cases m s₀ with
    | ok u s' =>
      intro hq hcpl
      cases cpl <;> simp only [outPost, StmtPost.post] at hcpl
      obtain ⟨L', hL'⟩ := hcpl
      exact hq L' st' hL'
    | ret r s' =>
      intro hq hcpl
      cases cpl <;> simp only [outPost, StmtPost.post] at hcpl
      obtain ⟨L', x, ⟨sc, rfl, hpre⟩, hL', hrel⟩ := hcpl
      exact hq L' sc st' _ hpre hL' hrel
    | brk => intro hq; exact hq.elim
    | cont => intro hq; exact hq.elim
    | stuck => intro hq; exact hq.elim
  · revert hq hv
    cases m s₀ <;> intro hq hv <;> simp only [outPost, StmtPost.post, StmtPost.ofCall] at hv ⊢ <;>
      first | exact hv.elim | exact hq.elim

/-- A call of a simple function, without receiver, whose body simulates `m` from the shallow state
`s₀` of its arguments, which hold no instances. -/
theorem link_call {s realm : State} {l : Loc} {o : Obj} {cl : Closure} {body : List Stmt}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : SimpleFunction cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    (hflat : ∀ sl ∈ params, ∀ fs, Vars.val s₀ sl.var ≠ .inst fs)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (fnCtx s realm l cl owned pins writable) [params ++ lex] body m [scN] (FnA params))
    (hns : m s₀ ≠ .stuck) {Q : Post Value} (hq : FnExit (fnCtx s realm l cl owned pins writable) params scN (m s₀) Q) :
    Total (callFunction · (.object l) .undefined (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by
  have hlive : ∀ x, LiveR (fnCtx s realm l cl owned pins writable) [params ++ lex] x → ∃ sl ∈ params, sl.var = x := by
    rintro x (⟨sl, hsl, rfl, hi⟩ | hx)
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hsl
      rcases hsl with hsl | hsl
      · exact ⟨sl, hsl, rfl⟩
      · rw [hlinit sl hsl] at hi; cases hi
    · cases hx
  refine link_callR (thisV := .undefined) (recv := none) (protos := []) hw hrw hrx trivial ho hk params lex hc.toCall hp
    hlex hlinit hnd L s₀ owned pins writable hpins hoks hobjs hdistinct (fun r hr => by cases hr) ?_
    (fun p hp => by cases hp) hbody hns hq
  intro x hx m hm
  obtain ⟨sl, hsl, rfl⟩ := hlive x hx
  have : (Vars.val s₀ sl.var).fieldLocs s (L sl.var) = [] := by
    cases hv : Vars.val s₀ sl.var with
    | inst fs => exact absurd hv (hflat sl hsl fs)
    | _ => rfl
  rw [this] at hm; cases hm

end

/-! ## The caller's view -/

/-- The outcome of a function's model from the shallow state `s₀` of its arguments: what `onRet`
makes of a returned value or `onOk` of a normal completion, with the final state. -/
def runModel {σ ρ α : Type} (m : SM σ ρ Unit) (s₀ : σ) (onRet : ρ → σ → Option α) (onOk : σ → Option α) :
    Option α :=
  match m s₀ with
  | .ret r s => onRet r s
  | .ok () s => onOk s
  | _ => none

theorem runModel_some {σ ρ α : Type} {m : SM σ ρ Unit} {s₀ : σ} {onRet : ρ → σ → Option α}
    {onOk : σ → Option α} {a : α} (h : runModel m s₀ onRet onOk = some a) :
    (∃ r s, m s₀ = .ret r s ∧ onRet r s = some a) ∨ (∃ s, m s₀ = .ok () s ∧ onOk s = some a) := by
  unfold runModel at h
  split at h
  · exact .inl ⟨_, _, by assumption, h⟩
  · exact .inr ⟨_, by assumption, h⟩
  · cases h

/-- `link_call` for a model whose outcome `runModel` turns into `some a`: the caller's postcondition
must accept what `onRet` or `onOk` describes. -/
theorem link_run {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {s realm : State} {l : Loc} {o : Obj}
    {cl : Closure} {body : List Stmt}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : SimpleFunction cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (fnCtx s realm l cl owned pins writable) [params ++ lex] body m [scN] (FnA params))
    {α : Type} {onRet : ρ → σ → Option α} {onOk : σ → Option α} {a : α} (hm : runModel m s₀ onRet onOk = some a)
    {Q : Post Value}
    (hret : ∀ r s', onRet r s' = some a → ∀ L sc st' w, sc.take params.length = params →
      RepL (fnCtx s realm l cl owned pins writable) L [s.envs.size] [sc] s' st' →
        Ret.rel s (pins.map Prod.snd) r w st' → Q.ok w st')
    (hok : ∀ s', onOk s' = some a → ∀ L st',
      RepL (fnCtx s realm l cl owned pins writable) L [s.envs.size] [scN] s' st' → Q.ok .undefined st')
    (hflat : ∀ sl ∈ params, ∀ fs, Vars.val s₀ sl.var ≠ .inst fs := by link_flat) :
    Total (callFunction · (.object l) .undefined (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by
  rcases runModel_some hm with ⟨r, s', hb, hout⟩ | ⟨s', hb, hout⟩
  · exact link_call hw hrw hrx ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins writable hpins hoks hobjs
      hdistinct hflat hbody (by rw [hb]; simp) (by rw [hb]; exact hret r s' hout)
  · exact link_call hw hrw hrx ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins writable hpins hoks hobjs
      hdistinct hflat hbody (by rw [hb]; simp) (by rw [hb]; exact hok s' hout)

/-- `link_callR` for a model whose outcome `runModel` turns into `some a`. -/
theorem link_runR {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {s realm : State} {l : Loc} {o : Obj}
    {cl : Closure} {body : List Stmt} {thisV : Value} {recv : Option ν} {protos : List (ν × Loc)}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s) (hthis : thisV.Valid s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : SimpleCall cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    (hrecv : RecvOk (fnCtxR s realm l cl thisV recv protos owned pins writable) L [params ++ lex] s₀ s)
    (hinner : InnerOk (fnCtxR s realm l cl thisV recv protos owned pins writable) L [params ++ lex] s₀ s)
    (hprotos : ProtosOk (fnCtxR s realm l cl thisV recv protos owned pins writable) L [params ++ lex] s₀ s)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (fnCtxR s realm l cl thisV recv protos owned pins writable) [params ++ lex] body m [scN] (FnA params))
    {α : Type} {onRet : ρ → σ → Option α} {onOk : σ → Option α} {a : α} (hm : runModel m s₀ onRet onOk = some a)
    {Q : Post Value}
    (hret : ∀ r s', onRet r s' = some a → ∀ L sc st' w, sc.take params.length = params →
      RepL (fnCtxR s realm l cl thisV recv protos owned pins writable) L [s.envs.size] [sc] s' st' →
        Ret.rel s (pins.map Prod.snd) r w st' → Q.ok w st')
    (hok : ∀ s', onOk s' = some a → ∀ L st',
      RepL (fnCtxR s realm l cl thisV recv protos owned pins writable) L [s.envs.size] [scN] s' st' → Q.ok .undefined st') :
    Total (callFunction · (.object l) thisV (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by
  rcases runModel_some hm with ⟨r, s', hb, hout⟩ | ⟨s', hb, hout⟩
  · exact link_callR hw hrw hrx hthis ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins writable hpins hoks hobjs
      hdistinct hrecv hinner hprotos hbody (by rw [hb]; simp) (by rw [hb]; exact hret r s' hout)
  · exact link_callR hw hrw hrx hthis ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins writable hpins hoks hobjs
      hdistinct hrecv hinner hprotos hbody (by rw [hb]; simp) (by rw [hb]; exact hok s' hout)

/-- The locations a call may write for the objects `owned`: theirs and their object fields'. -/
def ownedLocs (s : State) (owned : List (Loc × SVal)) : List Loc :=
  owned.flatMap fun p => p.1 :: p.2.fieldLocs s p.1

@[simp] theorem ownedLocs_nil (s : State) : ownedLocs s [] = [] := rfl

/-- A call returns a value satisfying `ret`, in a world that keeps the realm and every cell of the
caller's state except the objects `owned` and their object fields, which hold the given contents,
the fields new objects or ones the instance had. -/
def CallPost (s realm : State) (owned : List (Loc × SVal)) (ret : Value → State → Prop) : Post Value :=
  ⟨fun v s' => ret v s' ∧ World s' ∧ Extends realm s' ∧ KeepsBut s s' (ownedLocs s owned) ∧
    ∀ p ∈ owned, p.2.Holds s' p.1 ∧ p.2.Ok ∧ ∀ m ∈ p.2.fieldLocs s' p.1, s.objs.size ≤ m ∨ m ∈ p.2.fieldLocs s p.1,
    fun _ _ => False⟩

section exit

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The caller's view of a function exit: the function scope's parameters are live, and the
pinned object parameters the function writes hold their final contents at the caller's
locations. -/
theorem callPost_exit {s realm : State} {l : Loc} {cl : Closure} {pins wpins : List (ν × Loc)} {writable : List ν}
    {params : Scope ν} {L : ν → Loc} {sc : Scope ν} {s' : σ} {st' : State}
    (h : RepL (fnCtx s realm l cl (wpins.map Prod.snd) pins writable) L [s.envs.size] [sc] s' st')
    (hpre : sc.take params.length = params) (hw : ∀ p ∈ wpins, p ∈ pins)
    (hpins : ∀ p ∈ wpins, ∃ sl ∈ params, sl.var = p.1 ∧ sl.init = true ∧ (Vars.val s' p.1).isObj = true)
    {ret : Value → State → Prop} {v : Value} (hret : ret v st')
    (hwr : ∀ p ∈ wpins, p.1 ∈ writable := by simp) :
    (CallPost s realm (wpins.map fun p => (p.2, Vars.val s' p.1)) ret).ok v st' := by
  refine ⟨hret, h.world, h.realm, ?_, fun p hp => ?_⟩
  · have := h.keeps
    simp only [fnCtx] at this
    refine this.mono fun l hl => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hq, List.mem_cons_self⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨sl, hsl, hv, hi, ho⟩ := hpins q hq
  have hmem : sl ∈ sc := by
    rw [← hpre] at hsl
    exact List.mem_of_mem_take hsl
  have hlive : Live [sc] q.1 := ⟨sl, by simpa using hmem, hv, hi⟩
  have := (h.objs q.1 hlive ho).1
  rw [h.pins q (hw q hq)] at this
  refine ⟨this, h.oks q.1 hlive, fun m hm => .inl ?_⟩
  rw [← h.pins q (hw q hq)] at hm
  obtain ⟨-, h2, h3, -⟩ := h.inner q.1 (.inl hlive) m hm
  rcases h2 (hwr q hq) with h' | h'
  · exact h'
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h'
    obtain ⟨sl', hsl', hv', hi', ho'⟩ := hpins q' hq'
    have hmem' : sl' ∈ sc := by
      rw [← hpre] at hsl'
      exact List.mem_of_mem_take hsl'
    exact absurd (h.pins q' (hw q' hq')) (h3 q'.1 (.inl ⟨sl', by simpa using hmem', hv', hi'⟩) ho')

end exit

end JS.Shallow
