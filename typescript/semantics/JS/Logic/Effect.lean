import JS.Logic.Record

namespace JS.Logic

def replaceObject (s : State) (l : Loc) (o : Obj) : State :=
  { s with objs := s.objs.set! l o }

/-- Updating the same existing cell in two related states keeps their extension relation. -/
theorem Extends.overwrite {s σ : State} (hx : Extends s σ) {l : Loc}
    (hl : l < s.objs.size) (o : Obj) :
    Extends (replaceObject s l o) (replaceObject σ l o) := by
  refine ⟨by simpa [replaceObject] using hx.objs_size, hx.envs_size, ?_, hx.env,
    hx.intrinsics, hx.globalEnv⟩
  intro j hj
  simp only [replaceObject, obj?_setObj]
  by_cases h : l = j
  · subst j
    simp [hl, Nat.lt_of_lt_of_le hl hx.objs_size]
  · simpa [h] using hx.obj j (by simpa [replaceObject] using hj)

/-- A frame after an explicit caller-cell write is based on the correspondingly updated caller. -/
theorem Frame.overwrite {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State}
    (hF : Frame c Γ env σ) {l : Loc} {o : Obj} (hl : l < c.s₀.objs.size)
    (hb : World (replaceObject c.s₀ l o)) (ho : ObjWF σ l o) :
    Frame { c with s₀ := replaceObject c.s₀ l o } Γ env (replaceObject σ l o) := by
  have hx := hF.ext.overwrite hl o
  exact ⟨hb, hb.of_extends hx (hF.world.cells.setObj ho), hx, hF.fresh, hF.menv,
    hF.record, hF.chain.mono fun _ _ _ => rfl⟩

/-- A dense numeric argument array after its stated effect. All other caller cells are kept. -/
def arrayEffect (s : State) (l : Loc) (xs : Array Number) : State :=
  replaceObject s l (denseArray s.intrinsics.arrayPrototype (xs.toList.map .number))

/-- Push to a caller-owned dense array. The realm is kept by an earlier world whose objects
precede the borrowed cell. The updated frame records the write in its caller state. -/
theorem Frame.pushEffect {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State}
    {Q : StmtPost} {obj argE : Expr} {l : Loc} {vals : List Value} {v : Value}
    {realm : State} (hF : Frame c Γ env σ)
    (hr : World realm) (hx : Extends realm c.s₀) (hborrow : realm.objs.size ≤ l)
    (hbase : DenseArray c.s₀ l vals)
    (hobj : evalPure σ env obj = some (.object l)) (hd : DenseArray σ l vals)
    (harg : evalPure σ env argE = some v) (hv : v.Valid c.s₀)
    (hs : vals.length < 2^32 - 1)
    (hk : ∀ σ', Frame { c with s₀ := replaceObject c.s₀ l (denseArray c.s₀.intrinsics.arrayPrototype (vals ++ [v])) } Γ env σ' →
      DenseArray σ' l (vals ++ [v]) →
      (∀ j, j ≠ l → σ'.obj? j = σ.obj? j) → Q.normal σ') :
    Total (evalStmt · env (.expr (.call (.member obj "push") [.expr argE]))) Q.post σ := by
  have hb : ObjWF c.s₀ l (denseArray c.s₀.intrinsics.arrayPrototype (vals ++ [v])) :=
    ObjWF.denseArray (hbase.proto_lt hF.base) (by simp; omega) fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hbase.valid hF.base w hw
      · exact hv
  have hwb := hr.of_extends (hx.setObj hborrow _) (hF.base.cells.setObj hb)
  have ho : ObjWF σ l (denseArray c.s₀.intrinsics.arrayPrototype (vals ++ [v])) :=
    hb.mono hF.ext.objs_size hF.ext.envs_size
  refine evalStmt_labeled (evalLabeled_expr (evalExpr_call_push hF.world hobj hd harg hs ?_))
  have hf := hF.overwrite (lt_of_obj? hbase) hwb ho
  have hobjEq : denseArray σ.intrinsics.arrayPrototype (vals ++ [v]) =
      denseArray c.s₀.intrinsics.arrayPrototype (vals ++ [v]) := by rw [hF.ext.intrinsics]
  rw [hobjEq]
  refine hk _ hf ?_ ?_
  · change ({ σ with objs := σ.objs.set! l (denseArray c.s₀.intrinsics.arrayPrototype (vals ++ [v])) } : State).obj? l = _
    rw [obj?_setObj]
    simp only [ite_true, lt_of_obj? hd]
    exact congrArg some hobjEq.symm
  · intro j hj
    simp [Ne.symm hj]

end JS.Logic
