import JS.Shallow.ForOf
import JS.Shallow.Shift

/-!
# Instances

The receiver of a method is the instance its `this` binding holds (`Fn.recv`), represented by
`SVal.inst`: an ordinary object whose own data properties are the fields, with the object fields
at locations of their own. `this` evaluates to the receiver's object (`RepL.evalP_this`), and a
field of an instance variable to its value (`RepL.evalP_field`).

Arrays a body reads and writes are given by an expression and the array's contents in the shallow
state (`ArrW`): an array variable (`ArrW.var`) or an array field of the receiver (`ArrW.this`).
The array lemmas (`pure_indexA`, `pure_lengthA`, `eff_pushA`, `eff_indexAssignA`, `eff_swapA`,
`simE_popA`, `simE_shiftA`) hold for both.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section fields

/-- The fields of an instance with the field at index `i` replaced. -/
theorem objLocs_set {fs : List (PropertyKey × SVal)} {ls : List Loc} {i : Nat} {p : PropertyKey × SVal}
    (hi : i < fs.length) (hlen : ls.length = fs.length) (hp : p.2.isObj = (fs[i]'hi).2.isObj) :
    objLocs (fs.set i p) ls = objLocs fs ls := by
  induction fs generalizing i ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hlen
    | cons m ls =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hp
        simp only [objLocs, List.set_cons_zero, List.zip_cons_cons, List.filter_cons, hp]
        split <;> simp
      | succ i =>
        have := ih (i := i) (ls := ls) (by simpa using hi) (by simpa using hlen) (by simpa using hp)
        simp only [objLocs] at this
        simp only [objLocs, List.set_cons_succ, List.zip_cons_cons, List.filter_cons]
        split <;> simp [this]

theorem instProps_lookup {fs : List (PropertyKey × SVal)} {ls : List Loc} (hlen : ls.length = fs.length)
    (hnd : (fs.map Prod.fst).Nodup) {i : Nat} (hi : i < fs.length) :
    (instProps fs ls).lookup (fs[i]'hi).1 = some (.data ((fs[i]'hi).2.enc (ls[i]'(hlen ▸ hi)))) := by
  induction fs generalizing i ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hlen
    | cons m ls =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases i with
      | zero => simp [instProps]
      | succ i =>
        have hne : (fs[i]'(by simpa using hi)).1 ≠ f.1 := fun e =>
          hnd.1 (e ▸ List.mem_map_of_mem (List.getElem_mem _))
        have := ih (ls := ls) (by simpa using hlen) hnd.2 (i := i) (by simpa using hi)
        simp only [instProps, List.zip_cons_cons, List.map_cons, List.lookup, List.getElem_cons_succ] at this ⊢
        rw [beq_false_of_ne hne]
        exact this

theorem zip_getElem_mem {fs : List (PropertyKey × SVal)} {ls : List Loc} (hlen : ls.length = fs.length)
    {i : Nat} (hi : i < fs.length) : ((fs[i]'hi), (ls[i]'(hlen ▸ hi))) ∈ fs.zip ls := by
  have : (fs.zip ls)[i]'(by simp [hlen, hi]) = ((fs[i]'hi), (ls[i]'(hlen ▸ hi))) := by simp
  rw [← this]; exact List.getElem_mem _

/-- A field of an instance: the property of its key holds the encoding of its value, and an object
field holds its contents at a location of its own, one of the instance's object fields. -/
theorem SVal.Holds.field {st : State} {l : Loc} {fs : List (PropertyKey × SVal)} (h : (SVal.inst fs).Holds st l)
    {i : Nat} (hi : i < fs.length) :
    ∃ m o, st.obj? l = some o ∧ o.ownProperty? (fs[i]'hi).1 = some (.data ((fs[i]'hi).2.enc m)) ∧
      o.unmodelled = [] ∧ o.kind = .ordinary ∧
      ((fs[i]'hi).2.isObj = true → (fs[i]'hi).2.FieldHolds st m ∧ m ≠ l ∧ m ∈ (SVal.inst fs).inner st l) := by
  obtain ⟨P, ls, hlen, ho, hf, hnd, hkeys⟩ := h
  refine ⟨ls[i]'(hlen ▸ hi), _, ho, ?_, rfl, rfl, fun hob => ⟨(hf _ (zip_getElem_mem hlen hi) hob).1,
    (hf _ (zip_getElem_mem hlen hi) hob).2, ?_⟩⟩
  · simp only [Obj.ownProperty?, recordObject]
    exact instProps_lookup hlen hkeys hi
  · rw [SVal.inner_inst ho]; exact mem_objLocs (zip_getElem_mem hlen hi) hob

end fields

/-! ## The receiver -/

section recv

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν}

/-- The `this` binding of the code of a call is the call's. -/
theorem Chain.thisBindingP {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs) : thisBindingP st E = some (Δ.fenv, Δ.this) := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | fn he => cases hE; exact thisBindingP_here he rfl
  | blk he hlt _ ih => cases hE; rw [thisBindingP_outer he rfl rfl hlt]; exact ih rfl

/-- `this` evaluates to the value of the call's `this` binding. -/
theorem RepL.evalP_this {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st) {v : Value} (hv : Δ.this.value = some v) :
    evalP st E .this = some v := by
  simp [evalP, thisValueP, h.chain.thisBindingP, hv]

/-- The receiver's `this` binding: the instance at the location the receiver is pinned to. -/
def RecvAt (Δ : Fn ν) (r : ν) : Prop :=
  Δ.recv = some r ∧ ∃ l, Δ.this.value = some (.object l) ∧ (r, l) ∈ Δ.pins

theorem RepL.evalP_recv {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st) {r : ν} (hr : RecvAt Δ r) :
    evalP st E .this = some (.object (L r)) := by
  obtain ⟨-, l, hl, hp⟩ := hr
  rw [h.pins _ hp]; exact h.evalP_this hl

/-- A field of an instance variable: its value. -/
theorem RepL.getMemberP_field {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc}
    {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs) {i : Nat} (hi : i < fs.length)
    {k : String} (hk : (fs[i]'hi).1 = .string (ofString k)) :
    ∃ m, getMemberP st (.object (L x)) (.string (ofString k)) = some ((fs[i]'hi).2.enc m) ∧
      ((fs[i]'hi).2.isObj = true → (fs[i]'hi).2.FieldHolds st m ∧ m ≠ L x ∧
        m ∈ (Vars.val s x).inner st (L x)) := by
  have hd := h.holdsR hx (by rw [hfs]; rfl)
  rw [hfs] at hd ⊢
  obtain ⟨m, o, ho, hp, hu, -, hob⟩ := hd.field hi
  refine ⟨m, ?_, hob⟩
  simp only [getMemberP, propertyKeyP, Option.bind_some]
  rw [← hk]
  exact getPropP_own ho hp

/-- The location of an object field of an instance, from the property of its key. -/
theorem SVal.Holds.fieldLoc {st : State} {l : Loc} {fs : List (PropertyKey × SVal)} (h : (SVal.inst fs).Holds st l)
    {i : Nat} (hi : i < fs.length) (hob : (fs[i]'hi).2.isObj = true) {m : Loc} {o : Obj} (ho : st.obj? l = some o)
    (hm : o.ownProperty? (fs[i]'hi).1 = some (.data (.object m))) :
    ∃ P ls, ls.length = fs.length ∧ st.obj? l = some (recordObject P (instProps fs ls)) ∧
      (∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.1.2.FieldHolds st p.2 ∧ p.2 ≠ l) ∧ (objLocs fs ls).Nodup ∧
      (fs.map Prod.fst).Nodup ∧ ls[i]? = some m := by
  obtain ⟨P, ls, hlen, ho', hf, hnd, hkeys⟩ := h
  refine ⟨P, ls, hlen, ho', hf, hnd, hkeys, ?_⟩
  rw [ho'] at ho; cases ho
  simp only [Obj.ownProperty?, recordObject] at hm
  rw [instProps_lookup hlen hkeys hi, SVal.enc_obj hob] at hm
  simp only [Option.some.injEq, Property.data.injEq, Value.object.injEq, and_true] at hm
  rw [List.getElem?_eq_getElem (hlen ▸ hi), hm]

theorem instProps_set {fs : List (PropertyKey × SVal)} {ls : List Loc} {i : Nat} {v : SVal} (hi : i < fs.length)
    (hlen : ls.length = fs.length) (hv : ∀ m, v.enc m = (fs[i]'hi).2.enc m) :
    instProps (fs.set i ((fs[i]'hi).1, v)) ls = instProps fs ls := by
  induction fs generalizing i ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hlen
    | cons m ls =>
      cases i with
      | zero => simp only [List.getElem_cons_zero] at hv; simp [instProps, hv]
      | succ i =>
        have := ih (i := i) (ls := ls) (by simpa using hi) (by simpa using hlen) (by simpa using hv)
        simp only [instProps] at this
        simp [instProps, this]

theorem zip_set_mem {fs : List (PropertyKey × SVal)} {ls : List Loc} {i : Nat} {p : PropertyKey × SVal}
    {q : (PropertyKey × SVal) × Loc} (hq : q ∈ (fs.set i p).zip ls) :
    (∃ m, ls[i]? = some m ∧ q = (p, m)) ∨
      ∃ j, ∃ hj : j < fs.length, ∃ hj' : j < ls.length, j ≠ i ∧ q = (fs[j], ls[j]) := by
  induction fs generalizing i ls with
  | nil => simp at hq
  | cons f fs ih =>
    cases ls with
    | nil => simp at hq
    | cons m ls =>
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact .inl ⟨m, rfl, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          simp only [List.getElem_zip] at hj ⊢
          refine .inr ⟨j + 1, by simp at hj ⊢; omega, by simp at hj ⊢; omega, by omega, by simp⟩
      | succ i =>
        simp only [List.set_cons_succ, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact .inr ⟨0, by simp, by simp, by omega, by simp⟩
        · rcases ih hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
          · exact .inl ⟨m', by simpa using hm', rfl⟩
          · exact .inr ⟨j + 1, by simpa using hj, by simpa using hj', by omega, by simp⟩

/-- Distinct object fields of an instance are at distinct locations. -/
theorem objLocs_inj {fs : List (PropertyKey × SVal)} {ls : List Loc} (hlen : ls.length = fs.length)
    (hnd : (objLocs fs ls).Nodup)
    {i j : Nat} (hi : i < fs.length) (hj : j < fs.length) (hi' : i < ls.length) (hj' : j < ls.length)
    (hoi : (fs[i]'hi).2.isObj = true) (hoj : (fs[j]'hj).2.isObj = true) (he : ls[i] = ls[j]) : i = j := by
  induction fs generalizing i j ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hi'
    | cons m ls =>
      have hnd' : (objLocs fs ls).Nodup ∧ (f.2.isObj = true → m ∉ objLocs fs ls) := by
        simp only [objLocs, List.zip_cons_cons, List.filter_cons] at hnd ⊢
        split at hnd
        · rename_i hf
          simp only [List.map_cons, List.nodup_cons] at hnd
          exact ⟨hnd.2, fun _ => hnd.1⟩
        · rename_i hf
          exact ⟨hnd, fun h => absurd h (by simpa using hf)⟩
      have hlen' : ls.length = fs.length := by simpa using hlen
      have hmem : ∀ k (hk : k < fs.length) (hk' : k < ls.length), (fs[k]'hk).2.isObj = true →
          ls[k] ∈ objLocs fs ls := fun k hk hk' hok => mem_objLocs (zip_getElem_mem hlen' hk) hok
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hoi hoj he
          exact absurd (he ▸ hmem j (by simpa using hj) (by simpa using hj') hoj) (hnd'.2 hoi)
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hoi hoj he
          exact absurd (he ▸ hmem i (by simpa using hi) (by simpa using hi') hoi) (hnd'.2 hoj)
        | succ j =>
          simp only [List.getElem_cons_succ] at hoi hoj he
          rw [ih hlen' hnd'.1 (by simpa using hi) (by simpa using hj) (by simpa using hi') (by simpa using hj') hoi hoj he]

/-- Writing the array of an array field of an instance variable, which may be written: the
representation with the new contents. -/
theorem RepL.writeFieldArr {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) (hwr : x ∈ Δ.writable)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs) {i : Nat} (hi : i < fs.length)
    {vs : List Value} (hfi : (fs[i]'hi).2 = .arr vs) {m : Loc}
    (hm : ∃ o, st.obj? (L x) = some o ∧ o.ownProperty? (fs[i]'hi).1 = some (.data (.object m)))
    {vs' : List Value} (hsize : vs'.length ≤ 2^32 - 1) (hvalid : ∀ v ∈ vs', v.Valid st)
    {s' : σ} (hx' : Vars.val s' x = .inst (fs.set i ((fs[i]'hi).1, .arr vs')))
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) :
    RepL Δ L Es scs s' (RepL.arrayWrite st m vs') := by
  have hobx : (Vars.val s x).isObj = true := by rw [hfs]; rfl
  have hd := h.holdsR hx hobx
  rw [hfs] at hd
  have hob : (fs[i]'hi).2.isObj = true := by rw [hfi]; rfl
  obtain ⟨o, ho, hmo⟩ := hm
  obtain ⟨P, ls, hlen, ho', hf, hnd, hkeys, hmi⟩ := hd.fieldLoc hi hob ho hmo
  have hmem : ((fs[i]'hi), m) ∈ fs.zip ls := by
    have := zip_getElem_mem hlen hi
    rwa [show ls[i]'(hlen ▸ hi) = m from by rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hmi; exact Option.some.inj hmi] at this
  have hfm : DenseArray st m vs := by have := (hf _ hmem hob).1; rw [hfi] at this; exact this
  have hmx : m ≠ L x := (hf _ hmem hob).2
  have hminner : m ∈ (Vars.val s x).inner st (L x) := by
    rw [hfs, SVal.inner_inst ho']; exact mem_objLocs hmem hob
  obtain ⟨hmr, hmw, hmL, hmI, hmT⟩ := h.inner x hx m hminner
  have hlt : m < st.objs.size := lt_of_obj? hfm
  have hwf : ObjWF st m (denseArray st.intrinsics.arrayPrototype vs') :=
    ObjWF.denseArray (hfm.proto_lt h.world) hsize hvalid
  obtain ⟨hw, hxr⟩ := World.setObj h.realmWorld h.realm h.world.cells hmr hwf
  have hst : ∀ k, k ≠ m → (RepL.arrayWrite st m vs').obj? k = st.obj? k := by
    intro k hk; simp [RepL.arrayWrite, Ne.symm hk]
  have hst' : ∀ k, k < st.objs.size → k ∉ [m] → (RepL.arrayWrite st m vs').obj? k = st.obj? k :=
    fun k _ hk => hst k (by simpa using hk)
  have hint : (RepL.arrayWrite st m vs').intrinsics = st.intrinsics := rfl
  -- the instance after the write
  have hnew : (SVal.inst (fs.set i ((fs[i]'hi).1, .arr vs'))).Holds (RepL.arrayWrite st m vs') (L x) := by
    refine ⟨P, ls, by simpa using hlen, ?_, fun q hq hqo => ?_, ?_, ?_⟩
    · rw [hst _ (Ne.symm hmx), ho', instProps_set hi hlen (fun m => by rw [hfi]; rfl)]
    · rcases zip_set_mem hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
      · rw [hmi] at hm'; cases hm'
        refine ⟨by simp [SVal.FieldHolds, DenseArray, RepL.arrayWrite, hlt], hmx⟩
      · have hmem' : ((fs[j]'hj), (ls[j]'hj')) ∈ fs.zip ls := by
          have := zip_getElem_mem hlen hj; exact this
        have hq2 : ls[j]'hj' ≠ m := by
          intro e
          have hmi' : ls[i]'(hlen ▸ hi) = m := by
            rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hmi; exact Option.some.inj hmi
          exact hji (objLocs_inj hlen hnd hj hi hj' (hlen ▸ hi) hqo hob (e.trans hmi'.symm))
        exact ⟨(hf _ hmem' hqo).1.setObj hq2, (hf _ hmem' hqo).2⟩
    · rw [objLocs_set hi hlen (by rw [hfi]; rfl)]; exact hnd
    · have : (fs.map Prod.fst).set i (fs[i]'hi).1 = fs.map Prod.fst := by
        conv => rhs; rw [← List.set_getElem_self (as := fs.map Prod.fst) (i := i) (by simpa using hi)]
        simp
      simpa [this] using hkeys
  have hok' : (Vars.val s' x).Ok := by
    have hok : (Vars.val s x).Ok := by
      rcases hx with hx | hx
      · exact h.oks x hx
      · exact (h.recv x hx).2.2.1
    rw [hfs] at hok; rw [hx']
    intro q hq k hk
    rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact hok q hq k hk
    · cases hk
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hx', hfs]; rfl
    · rw [hother y hy]
  have hneL : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → L y ≠ m := hmL
  have hframe : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x →
      (Vars.val s y).Holds st (L y) → (Vars.val s y).Holds (RepL.arrayWrite st m vs') (L y) :=
    fun y hy hoy hne hv => hv.frame hst' hint (by simpa using hneL y hy hoy)
      (fun _ _ k hk fs' => by simp at hk; subst hk; exact DenseArray.not_record hfm fs')
      (fun k hk => by simp at hk; subst hk; exact hmI y hy hne)
  have hin : ∀ y, LiveR Δ scs y →
      (Vars.val s' y).inner (RepL.arrayWrite st m vs') (L y) = (Vars.val s y).inner st (L y) := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx; rw [hx', hfs]; simp only [SVal.inner, hst _ (Ne.symm hmx)]
    · rw [hother y hyx]
      cases hv : Vars.val s y with
      | inst fs' => exact SVal.inner_kept (hst _ (hneL y hy (by rw [hv]; rfl)))
      | _ => rfl
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, hx', hfs, SVal.enc]
    · simp [bindingOf, hother _ hv]
  refine ⟨h.realmWorld, hw, hxr, h.keeps.setObj (hmw hwr) hlt (fun _ => by
      unfold DenseArray at hfm; simp [protoOf, hfm, denseArray]), h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend fun _ _ => rfl, h.nodup, ?_, ?_, ?_, h.pins, ?_, ?_, ?_, ?_⟩
  · intro y hy
    by_cases hye : y = x
    · subst hye; exact hok'
    · rw [hother y hye]; exact h.oks y hy
  · intro y hy hoy
    by_cases hye : y = x
    · subst hye
      obtain ⟨-, h2, h3, h4⟩ := h.objs y hy hobx
      rw [hx']; exact ⟨hnew, h2, h3, h4⟩
    · rw [hother y hye] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      exact ⟨hframe y (.inl hy) hoy hye hdy, h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by rw [hst _ (fun e => hmT p hp e.symm)]; exact h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩
  · intro r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    by_cases hrx : r = x
    · subst hrx
      refine ⟨h1, by rw [hkind]; exact h2, hok', by rw [hx']; exact hnew, h5, h6,
        fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
    · rw [hother r hrx]
      exact ⟨h1, h2, h3, hframe r (.inr hr) h2 hrx h4, h5, h6,
        fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
  · intro y hy k hk
    rw [hin y hy] at hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.inner y hy k hk
    exact ⟨h1, h2, fun z hz hoz => by rw [hkind] at hoz; exact h3 z hz hoz,
      fun z hz hzy => by rw [hin z hz]; exact h4 z hz hzy, h5⟩
  · intro p hp hy fs' hfs'
    have hold : ∃ fs'', Vars.val s p.1 = .inst fs'' := by
      by_cases hpx : p.1 = x
      · exact ⟨fs, by rw [hpx, hfs]⟩
      · exact ⟨fs', by rw [← hother _ hpx]; exact hfs'⟩
    obtain ⟨fs'', hfs''⟩ := hold
    have hne := hneL p.1 hy (by rw [hfs'']; rfl)
    simp only [protoOf, hst _ hne]
    exact h.protos p hp hy fs'' hfs''

end recv

/-! ## Calls of methods -/

section calls

variable {s : State} {env : EnvLoc} {Q : Post Value}

/-- A call of a method found as a data property of an object an expression without effects
evaluates to: its `this` is the object. -/
theorem evalExpr_call_memberP {obj : Expr} {name : String} {args : List ArrayElem} {l : Loc}
    {f : Value} (hobj : evalP s env obj = some (.object l))
    (hf : getPropP s l (ofString name) = some f)
    (h : Total (evalArgs · env args) (Q.call f (.object l)) s) :
    Total (evalExpr · env (.call (.member obj name) args)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]
  apply Total.bind
  refine ⟨_, evalP_converges obj hobj, ?_⟩
  show Total _ Q s
  conv => enter [1, k]; simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_toPropertyKey (key := .string (ofString name)) rfl) ?_
  refine Total.bind_run (fun _ => run_getPropOf hf) ?_
  exact total_call_tail (Post.call_succ h)

set_option maxRecDepth 100000 in
theorem findBuiltin_pop :
    findBuiltin "Array.prototype.pop" = some { name := "Array.prototype.pop", call := fun _ => Builtins.Array.pop } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_shift :
    findBuiltin "Array.prototype.shift" =
      some { name := "Array.prototype.shift", call := fun _ => Builtins.Array.shift } := rfl

/-- `a.pop()` on a dense array: the last element, `undefined` for an empty array, and the array
without it. -/
theorem evalExpr_call_pop (hw : World s) {obj : Expr} {l : Loc} {vals : List Value}
    (hobj : evalP s env obj = some (.object l)) (hd : DenseArray s l vals)
    (hq : Q.ok (vals.getLast?.getD .undefined)
      { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype vals.dropLast) }) :
    Total (evalExpr · env (.call (.member obj "pop") [])) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "pop"))
    (name := "Array.prototype.pop") hw (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, hpop, _⟩ := hw.realm.arrayPopShift
      rw [hao] at ho; cases ho; exact hpop)
  refine evalExpr_call_memberP hobj hf (evalArgs_pure (vs := []) (by simp [evalPureArgs]) ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_pop ?_⟩
  have hlen := hd.length_le hw
  rcases List.eq_nil_or_concat vals with rfl | ⟨init, v, rfl⟩
  · refine Total.of_forall (fun _ => run_pop_nil hd) ?_
    have hst : ({ s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype []) } : State) = s := by
      simp only [Array.set!_eq_setIfInBounds, setIfInBounds_self hd]
    simp only [List.getLast?_nil, Option.getD_none, List.dropLast_nil] at hq
    rw [hst] at hq; exact hq
  · rw [List.concat_eq_append] at hd hq hlen
    refine Total.of_forall (fun _ => run_pop hd (by simp at hlen; omega)) ?_
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some,
      List.dropLast_concat] at hq
    exact hq

/-- `a.shift()` on a dense array: the first element, `undefined` for an empty array, and the array
without it. -/
theorem evalExpr_call_shift (hw : World s) {obj : Expr} {l : Loc} {vals : List Value}
    (hobj : evalP s env obj = some (.object l)) (hd : DenseArray s l vals)
    (hq : Q.ok (vals.head?.getD .undefined)
      { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype vals.tail) }) :
    Total (evalExpr · env (.call (.member obj "shift") [])) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "shift"))
    (name := "Array.prototype.shift") hw (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, hshift⟩ := hw.realm.arrayPopShift
      rw [hao] at ho; cases ho; exact hshift)
  refine evalExpr_call_memberP hobj hf (evalArgs_pure (vs := []) (by simp [evalPureArgs]) ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_shift ?_⟩
  have hlen := hd.length_le hw
  cases vals with
  | nil =>
    refine Total.of_forall (fun _ => run_shift_nil hd) ?_
    have hst : ({ s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype []) } : State) = s := by
      simp only [Array.set!_eq_setIfInBounds, setIfInBounds_self hd]
    simp only [List.head?_nil, Option.getD_none, List.tail_nil] at hq
    rw [hst] at hq; exact hq
  | cons v rest =>
    refine Total.of_forall (fun _ => run_shift hd (by simp at hlen; omega)) ?_
    exact hq

end calls

/-! ## Arrays of variables and fields -/

section arrays

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- The expression `ae` reads, without effects, the array `get s`. -/
def ArrR {α : Type} [Prim α] (Δ : Fn ν) (scs : List (Scope ν)) (ae : Expr) (get : σ → Array α) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st → ∃ m, evalP st E ae = some (.object m) ∧
    DenseArray st m ((get s).toList.map Enc.enc)

/-- The expression `ae` reads, without effects, the array `get s`, whose object the body may write:
writing it with the contents of an array `a` represents the state `set s a`. -/
def ArrW {α : Type} [Prim α] (Δ : Fn ν) (scs : List (Scope ν)) (ae : Expr) (get : σ → Array α)
    (set : σ → Array α → σ) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st → ∃ m, evalP st E ae = some (.object m) ∧
    DenseArray st m ((get s).toList.map Enc.enc) ∧
    ∀ a : Array α, a.size ≤ 2^32 - 1 →
      RepL Δ L (E :: es) scs (set s a) (RepL.arrayWrite st m (a.toList.map Enc.enc))

theorem ArrW.toR {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (h : ArrW Δ scs ae get set) : ArrR Δ scs ae get := fun L E es s st hr => by
  obtain ⟨m, h1, h2, -⟩ := h L E es s st hr
  exact ⟨m, h1, h2⟩

/-- An array variable. -/
theorem ArrR.var {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc)) :
    ArrR Δ scs (.ident (VarNames.name sl.var)) get := fun L E es s st hr =>
  ⟨L sl.var, by simp [evalP, hr.read_obj hsl hinit (hget s) rfl], hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl⟩

/-- An array variable the body may write. -/
theorem ArrW.var {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hwr : sl.var ∈ Δ.writable)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    (set : σ → Array α → σ) (hval : ∀ s a, Vars.val (set s a) sl.var = .arr (a.toList.map Enc.enc))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (set s a) y = Vars.val s y) :
    ArrW Δ scs (.ident (VarNames.name sl.var)) get set := fun L E es s st hr =>
  ⟨L sl.var, by simp [evalP, hr.read_obj hsl hinit (hget s) rfl], hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl,
    fun a ha => hr.writeArr ⟨sl, hsl, rfl, hinit⟩ hwr (hget s) (by simpa using ha)
      (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x st) (hval s a) (hother s a)⟩

/-- An array field of the receiver. -/
theorem ArrR.this {α : Type} [Prim α] {r : ν} (hrecv : RecvAt Δ r) (F : σ → List (PropertyKey × SVal))
    (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String) (get : σ → Array α)
    (hi : ∀ s, (F s)[i]? = some (.string (ofString key), .arr ((get s).toList.map Enc.enc))) :
    ArrR Δ scs (.member .this key) get := fun L E es s st hr => by
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), .arr ((get s).toList.map Enc.enc)) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  obtain ⟨m, hm, hob⟩ := hr.getMemberP_field (.inr hrecv.1) (hF s) hlt (by rw [hfi])
  rw [hfi] at hm hob
  have he := hr.evalP_recv hrecv
  simp only [evalP] at he
  refine ⟨m, by simp only [evalP]; rw [he]; simpa [SVal.enc] using hm, (hob rfl).1⟩

/-- An array field of the receiver, which the body may write. -/
theorem ArrW.this {α : Type} [Prim α] {r : ν} (hrecv : RecvAt Δ r) (hwr : r ∈ Δ.writable)
    (F : σ → List (PropertyKey × SVal))
    (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String) (get : σ → Array α)
    (hi : ∀ s, (F s)[i]? = some (.string (ofString key), .arr ((get s).toList.map Enc.enc)))
    (set : σ → Array α → σ)
    (hset : ∀ s a, F (set s a) = (F s).set i (.string (ofString key), .arr (a.toList.map Enc.enc)))
    (hother : ∀ s a y, y ≠ r → Vars.val (set s a) y = Vars.val s y) :
    ArrW Δ scs (.member .this key) get set := fun L E es s st hr => by
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), .arr ((get s).toList.map Enc.enc)) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  obtain ⟨m, hm, hob⟩ := hr.getMemberP_field (.inr hrecv.1) (hF s) hlt (by rw [hfi])
  rw [hfi] at hm hob
  have he := hr.evalP_recv hrecv
  simp only [evalP] at he
  refine ⟨m, by simp only [evalP]; rw [he]; simpa [SVal.enc] using hm, (hob rfl).1, fun a ha => ?_⟩
  have hd := hr.holdsR (.inr hrecv.1) (by rw [hF s]; rfl)
  rw [hF s] at hd
  obtain ⟨_, o, ho, hp, -, -, -⟩ := hd.field hlt
  rw [hfi] at hp
  have hm' : getMemberP st (.object (L r)) (.string (ofString key)) = some (.object m) := by simpa [SVal.enc] using hm
  have hpm : o.ownProperty? (F s)[i].1 = some (.data (.object m)) := by
    rw [hfi]
    simp only [getMemberP, propertyKeyP, Option.bind_some] at hm'
    rw [getPropP_own ho hp] at hm'
    simp only [SVal.enc, Option.some.injEq] at hm'
    rw [← hm']; simpa [SVal.enc] using hp
  exact hr.writeFieldArr (.inr hrecv.1) hwr (hF s) hlt (by rw [hfi]) ⟨o, ho, hpm⟩ (by simpa using ha)
    (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x st)
    (by rw [hF, hset, hfi]) (hother s a)

end arrays

end JS.Shallow
