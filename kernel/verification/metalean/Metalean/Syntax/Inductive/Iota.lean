/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Recursor

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {ℓ ℓ' n nfields arity : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} {target : ι.SortIdx} {csig : CtorSig ι.nsorts ι.nnested}
  {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}

variable (recFd : RecField ζ₁ ι nfields arity target)
  (ctor : Ctor ζ₁ ι s csig)
  (ac : AuxCtor ζ₁ ι a asig)
  (I : Inductive ζ₁ ι)
  (E : Env ζ₁)
  {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  (pre : ζ₁ ⟶ ζ₂)
  (η : Head ζ₁ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (l : Level ℓ)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
  (ms : ι.SortIdx → Expr ζ₁ ℓ n)
  (mins : (s : ι.SortIdx) → Fin (ι.allNctors s) → Expr ζ₁ ℓ n)
  (fieldSubst : Subst ζ₁ ℓ (ι.nparams + nfields) n)
  (r : Expr ζ₁ ℓ n)
  (ls' : Param ℓ → Level ℓ')

namespace RecField

def iotaIH : Expr ζ₁ ℓ n :=
  Ctx.lam
    (.recr η target ls l
      (fun i => (ps i).wkN arity)
      (fun s => (ms s).wkN arity)
      (fun s c => (mins s c).wkN arity)
      (recFd.instantiatedIndices η ls fieldSubst) (r.applyBound arity))
    (recFd.instantiatedTelescope ls fieldSubst)

@[simp] theorem iotaIH_map :
    (recFd.iotaIH η ls l ps ms mins fieldSubst r).map pre =
      (recFd.map pre).iotaIH (η.map pre) ls l
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre)
        (fun s ctor => (mins s ctor).map pre)
        (fieldSubst.map pre) (r.map pre) := by
  refine (Ctx.map_lam pre _ _).trans
    (congrArg₂ Ctx.lam ?_
      (instantiatedTelescope_map pre recFd ls fieldSubst))
  simp [instantiatedIndices_map]

@[simp] theorem iotaIH_instL :
    (recFd.iotaIH η ls l ps ms mins fieldSubst r){ls'} =
      recFd.iotaIH η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s ctor => (mins s ctor){ls'}) fieldSubst{ls'} r{ls'} := by
  simp [iotaIH, InstLevel.inst_tuple]
  congr 2
  funext s
  change ((ms s).wkN arity){ls'} = _
  simp

end RecField

namespace Ctor

def iotaIH
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (recFds : Fin csig.nrecFields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) : Expr ζ₁ ℓ n :=
  (ctor.recursive f).iotaIH η ls l
    ps ms mins (Fin.append ps fds) (recFds f)

@[simp] theorem iotaIH_map
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (recFds : Fin csig.nrecFields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) :
    (ctor.iotaIH η ls l ps ms mins fds recFds f).map pre =
      (ctor.map pre).iotaIH (η.map pre) ls l
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre)
        (fun s c => (mins s c).map pre)
        (fun i => (fds i).map pre)
        (fun i => (recFds i).map pre) f := by
  simp [iotaIH, map]

@[simp] theorem iotaIH_instL
    (fds : Fin csig.nfields → Expr ζ₁ ℓ n)
    (recFds : Fin csig.nrecFields → Expr ζ₁ ℓ n)
    (f : Fin csig.nrecFields) :
    (ctor.iotaIH η ls l ps ms mins fds recFds f){ls'} =
      ctor.iotaIH η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) fds{ls'} recFds{ls'} f := by
  simp [iotaIH]

end Ctor

namespace AuxCtor

def iotaIH
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) : Expr ζ₁ ℓ n :=
  let σ := Fin.append (Fin.append ps fds) recFds
  let k := asig.ihArity f
  Ctx.lam
    (.recr η (asig.ihTarget f) ls l
      (fun i => (ps i).wkN k)
      (fun s => (ms s).wkN k)
      (fun s c => (mins s c).wkN k)
      (ac.instantiatedIhIndices η ls σ f)
      ((Fin.append fds recFds (asig.ihFieldPos f)).applyBound k))
    (ac.instantiatedIhTele η ls σ f)

@[simp] theorem iotaIH_map
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) :
    (ac.iotaIH η ls l ps ms mins fds recFds f).map pre =
      (ac.map pre).iotaIH (η.map pre) ls l
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre)
        (fun s c => (mins s c).map pre)
        (fun i => (fds i).map pre)
        (fun i => (recFds i).map pre) f := by
  refine (Ctx.map_lam pre _ _).trans (congrArg₂ Ctx.lam ?_ ?_)
  · have hpos := congrFun (Fin.append_comp fds recFds (Expr.map pre)) (asig.ihFieldPos f)
    simp [instantiatedIhIndices_map, Fin.append_comp, hpos]
  · simp [instantiatedIhTele_map, Fin.append_comp]

@[simp] theorem iotaIH_instL
    (fds : Fin asig.ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin asig.ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin asig.nIhs) :
    (ac.iotaIH η ls l ps ms mins fds recFds f){ls'} =
      ac.iotaIH η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) fds{ls'} recFds{ls'} f := by
  have hpos := congrFun (Fin.append_comp fds recFds (·{ls'})) (asig.ihFieldPos f)
  simp [iotaIH, InstLevel.inst_tuple, Fin.append_comp, hpos]
  congr 2
  funext s
  change ((ms s).wkN (asig.ihArity f)){ls'} = _
  simp

end AuxCtor

namespace Inductive

def iotaIHs
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n :=
  (I.ctors s c).iotaIH η ls l ps ms mins fds recFds

theorem iotaIHs_map
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (fun f => (I.iotaIHs η ls l ps ms mins s c
      fds recFds f).map pre) =
      (I.map pre).iotaIHs (η.map pre) ls l
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre)
        (fun s c => (mins s c).map pre) s c
        (fun i => (fds i).map pre)
        fun i => (recFds i).map pre :=
  funext <| Ctor.iotaIH_map _ pre η ls l ps ms mins fds recFds

@[simp] theorem iotaIHs_instL
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n)
    (f : Fin (ι.ctors s c).nrecFields) :
    (I.iotaIHs η ls l ps ms mins s c fds recFds f){ls'} =
      I.iotaIHs η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) s c fds{ls'} recFds{ls'} f := by
  simp [iotaIHs]

def iotaLhs
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  .recr η (.inl s) ls l ps ms mins
    (fun index => (I.ctors s c).targetIndex ls ps fds index)
    (.ctor η s c ls ps fds recFds)

@[simp] theorem iotaLhs_map
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaLhs η ls l ps ms mins s c fds recFds).map pre =
      (I.map pre).iotaLhs (η.map pre) ls l
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre)
        (fun s c => (mins s c).map pre) s c
        (fun i => (fds i).map pre)
        fun i => (recFds i).map pre := by
  simp! [iotaLhs, map]

@[simp] theorem iotaLhs_instL
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaLhs η ls l ps ms mins s c fds recFds){ls'} =
      I.iotaLhs η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) s c fds{ls'} recFds{ls'} := by
  simp [iotaLhs]

def iotaRhs
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  (mins (.inl s) c).apps fds
    |>.apps recFds
    |>.apps (I.iotaIHs η ls l ps ms mins s c fds recFds)

@[simp] theorem iotaRhs_map
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaRhs η ls l ps ms mins s c fds recFds).map pre =
      (I.map pre).iotaRhs (η.map pre) ls l
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre)
        (fun s c => (mins s c).map pre) s c
        (fun i => (fds i).map pre)
        fun i => (recFds i).map pre := by
  simp [iotaRhs, iotaIHs_map I pre η ls l ps ms mins s c fds recFds]

@[simp] theorem iotaRhs_instL
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaRhs η ls l ps ms mins s c fds recFds){ls'} =
      I.iotaRhs η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) s c fds{ls'} recFds{ls'} := by
  simp [iotaRhs, InstLevel.inst_tuple]

def iotaType
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  motiveResult (ms (.inl s)) (fun index => (I.ctors s c).targetIndex ls ps fds index)
    (.ctor η s c ls ps fds recFds)

@[simp] theorem iotaType_map
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaType η ls ps ms s c fds recFds).map pre =
      (I.map pre).iotaType (η.map pre) ls
        (fun i => (ps i).map pre)
        (fun s => (ms s).map pre) s c
        (fun i => (fds i).map pre)
        fun i => (recFds i).map pre := by
  simp! [iotaType, map]

@[simp] theorem iotaType_instL
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fds : Fin (ι.ctors s c).nfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ₁ ℓ n) :
    (I.iotaType η ls ps ms s c fds recFds){ls'} =
      I.iotaType η ls{ls'} ps{ls'} ms{ls'} s c fds{ls'} recFds{ls'} := by
  simp [iotaType]

/-- Auxiliary-view induction hypotheses for `(a, c)`. -/
def auxIotaIHs
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    Fin (ι.auxCtors a c).nIhs → Expr ζ₁ ℓ n :=
  ((I.auxSorts a).ctors c).iotaIH η ls l ps ms mins fds recFds

theorem auxIotaIHs_map
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (fun f => (I.auxIotaIHs η ls l ps ms mins a c fds recFds f).map pre) =
      (I.map pre).auxIotaIHs (η.map pre) ls l
        (fun i => (ps i).map pre) (fun s => (ms s).map pre)
        (fun s c => (mins s c).map pre) a c
        (fun i => (fds i).map pre) (fun i => (recFds i).map pre) :=
  funext <| AuxCtor.iotaIH_map _ pre η ls l ps ms mins fds recFds

@[simp] theorem auxIotaIHs_instL
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n)
    (f : Fin (ι.auxCtors a c).nIhs) :
    (I.auxIotaIHs η ls l ps ms mins a c fds recFds f){ls'} =
      I.auxIotaIHs η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) a c fds{ls'} recFds{ls'} f := by
  simp [auxIotaIHs]

/-- Right-hand side of auxiliary ι-reduction for `(a, c)`. -/
def auxIotaRhs
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  (mins (.inr a) c).apps fds
    |>.apps recFds
    |>.apps (I.auxIotaIHs η ls l ps ms mins a c fds recFds)

@[simp] theorem auxIotaRhs_map
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (I.auxIotaRhs η ls l ps ms mins a c fds recFds).map pre =
      (I.map pre).auxIotaRhs (η.map pre) ls l
        (fun i => (ps i).map pre) (fun s => (ms s).map pre)
        (fun s c => (mins s c).map pre) a c
        (fun i => (fds i).map pre) (fun i => (recFds i).map pre) := by
  simp [auxIotaRhs, auxIotaIHs_map I pre η ls l ps ms mins a c fds recFds]

@[simp] theorem auxIotaRhs_instL
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (I.auxIotaRhs η ls l ps ms mins a c fds recFds){ls'} =
      I.auxIotaRhs η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) a c fds{ls'} recFds{ls'} := by
  simp [auxIotaRhs, InstLevel.inst_tuple]

end Inductive

namespace Env

/-- Left-hand side of auxiliary ι-reduction for `(a, c)`. -/
def auxIotaLhs
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  .recr η (.inr a) ls l ps ms mins
    (fun index => E.allTargetIndex η ls ps (.inr a) c fds index)
    ((E.get η).block.auxCtorTerm η ls ps a c fds recFds)

@[simp] theorem auxIotaLhs_map (pre : E₁.as ⟶ E₂.as)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (E₁.auxIotaLhs η ls l ps ms mins a c fds recFds).map pre.sigs =
      E₂.auxIotaLhs (η.map pre.sigs) ls l
        (fun i => (ps i).map pre.sigs) (fun s => (ms s).map pre.sigs)
        (fun s c => (mins s c).map pre.sigs) a c
        (fun i => (fds i).map pre.sigs) (fun i => (recFds i).map pre.sigs) := by
  simp [auxIotaLhs, Env.get_map pre, Entry.block_map]

@[simp] theorem auxIotaLhs_instL
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (E.auxIotaLhs η ls l ps ms mins a c fds recFds){ls'} =
      E.auxIotaLhs η ls{ls'} l{ls'} ps{ls'} ms{ls'}
        (fun s c => (mins s c){ls'}) a c fds{ls'} recFds{ls'} := by
  simp [auxIotaLhs, InstLevel.inst_tuple]

/-- Result type of auxiliary ι-reduction for `(a, c)`. -/
def auxIotaType
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) : Expr ζ₁ ℓ n :=
  Inductive.motiveResult (ms (.inr a))
    (fun index => E.allTargetIndex η ls ps (.inr a) c fds index)
    ((E.get η).block.auxCtorTerm η ls ps a c fds recFds)

@[simp] theorem auxIotaType_map (pre : E₁.as ⟶ E₂.as)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (E₁.auxIotaType η ls ps ms a c fds recFds).map pre.sigs =
      E₂.auxIotaType (η.map pre.sigs) ls
        (fun i => (ps i).map pre.sigs) (fun s => (ms s).map pre.sigs) a c
        (fun i => (fds i).map pre.sigs) (fun i => (recFds i).map pre.sigs) := by
  simp [auxIotaType, Env.get_map pre, Entry.block_map]

@[simp] theorem auxIotaType_instL
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ₁ ℓ n)
    (recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ₁ ℓ n) :
    (E.auxIotaType η ls ps ms a c fds recFds){ls'} =
      E.auxIotaType η ls{ls'} ps{ls'} ms{ls'} a c fds{ls'} recFds{ls'} := by
  simp [auxIotaType, InstLevel.inst_tuple]

end Env

end Metalean
