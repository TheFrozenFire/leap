/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.CheckSound
meta import Metalean.Checker.Value.CheckSound

/-!
# Asserted Executable Tests for the Value-Based Kernel

Every test in this file is asserted at compile time via `#guard` (no `native_decide`).
Negative tests verify that the precursor environment is accepted (`isSome`) and adding
the single offending declaration is rejected (`isNone`).

Coverage:
1. Base ordinary declarations (`False`, `True`, `Nat`, `List`, `Vec`, `Eq`, `Quot`, `def`, `theorem`),
   `KEntry.theorem` vs `KEntry.opaque` distinction, and `KEnv.admittedAxioms` observability.
2. Positive features: mutual primary block (`Even`/`Odd`), nested-of-nested container (`Rose`/`BRose`),
   structure-η observation (non-`Prop` `Unit`), quotient elimination (`Quot.lift` + `Quot.ind`),
   K-like reduction on a neutral `Eq` proof, auxiliary ι actually computing (`Tree`/`List` size),
   omitted IH slot on a valid positive child, indexed nested (`VT`/`Vec`), β-specialized container
   (`AppBox`), phantom parameter (`Phantom`), universe-polymorphic `Type u` nested block, and
   memoisation cache hits (`equalCache` / `evalCache`).
3. Rejected counterexamples: `Neg`, `Cont`, `D`, `Stamp`, `PBox`, `Small`/`Big`, `Bad`, `Evil`,
   oversized recursive binder (`BigBranch : (Type → D) → D`), transitive nested negativity (`W`/`BW`),
   level-zero nested block (`PropBox`/`TProp`), `Sort u` nested block (`Box`/`PolySortT`), and
   non-`Prop` theorem.
-/

@[expose] public section

namespace Metalean.Checker.Value.Test

set_option linter.hashCommand false

open Metalean.Checker.Fast (FLevel)

abbrev lZero : FLevel := .zero
abbrev lOne : FLevel := .succ .zero
abbrev lTwo : FLevel := .succ (.succ .zero)

/-! ### Base ordinary declarations (positions 0..8) -/

/-- `False : Prop` (pos 0). -/
def kFalse : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lZero
  ctors := #[#[]]
  auxSorts := #[]
}

/-- `True : Prop | intro : True` (pos 1). -/
def kTrue : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lZero
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

/-- `Nat : Type | zero : Nat | succ : Nat → Nat` (pos 2). -/
def kNat : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]]
  auxSorts := #[]
}

/-- `List (A : Type) : Type | nil : List A | cons : A → List A → List A` (pos 3). -/
def kList : KInductive := {
  nlevels := 0
  params := #[.sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[{ type := .bvar 0, level := lOne }],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[] }],
      targetIndices := #[] }
  ]]
  auxSorts := #[]
}

/-- `Vec (A : Type) : Nat → Type | nil : Vec A 0 | cons : (n : Nat) → A → Vec A n → Vec A (succ n)` (pos 4). -/
def kVec : KInductive :=
  let natTy := KExpr.ind 2 0 #[] #[] #[]
  let natZero := KExpr.ctor 2 0 0 #[] #[] #[] #[]
  let natSucc (x : KExpr) := KExpr.ctor 2 0 1 #[] #[] #[] #[x]
  { nlevels := 0
    params := #[.sort lOne]
    indices := #[#[natTy]]
    level := lOne
    ctors := #[#[
      { ordinary := #[], recursive := #[], targetIndices := #[natZero] },
      { ordinary := #[{ type := natTy, level := lOne }, { type := .bvar 1, level := lOne }],
        recursive := #[{ target := .inl 0, tele := #[], indices := #[.bvar 1] }],
        targetIndices := #[natSucc (.bvar 1)] }
    ]]
    auxSorts := #[] }

/-- `Eq.{u} (α : Sort u) (a : α) : α → Prop | refl : Eq α a a` (pos 5). -/
def kEq : KInductive := {
  nlevels := 1
  params := #[.sort (.param 0), .bvar 0]
  indices := #[#[.bvar 1]]
  level := lZero
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]]
  auxSorts := #[]
}

abbrev natTy : KExpr := KExpr.ind 2 0 #[] #[] #[]
abbrev natZero : KExpr := KExpr.ctor 2 0 0 #[] #[] #[] #[]
def natSucc (x : KExpr) : KExpr := KExpr.ctor 2 0 1 #[] #[] #[] #[x]
abbrev trueTy : KExpr := KExpr.ind 1 0 #[] #[] #[]
abbrev trueIntro : KExpr := KExpr.ctor 1 0 0 #[] #[] #[] #[]
def eqTy (l : FLevel) (α a b : KExpr) : KExpr := KExpr.ind 5 0 #[l] #[α, a] #[b]
def eqRefl (l : FLevel) (α a : KExpr) : KExpr := KExpr.ctor 5 0 0 #[l] #[α, a] #[] #[]

/-- Base stream of axiom-free ordinary declarations (pos 0..8):
`False`, `True`, `Nat`, `List`, `Vec`, `Eq`, `Quot`, `idNat`, `idNat_zero`. -/
def baseDecls : List KDecl :=
  let idNatTy := KExpr.forallE natTy natTy
  let idNatVal := KExpr.lam natTy (.bvar 0)
  let eqZeroTy := eqTy lOne natTy (.app (.const 7 #[]) natZero) natZero
  let eqZeroVal := eqRefl lOne natTy natZero
  KDecl.«inductive» kFalse ::
  KDecl.«inductive» kTrue ::
  KDecl.«inductive» kNat ::
  KDecl.«inductive» kList ::
  KDecl.«inductive» kVec ::
  KDecl.«inductive» kEq ::
  KDecl.quot 5 ::
  KDecl.«def» 0 idNatTy idNatVal ::
  KDecl.«theorem» 0 eqZeroTy eqZeroVal :: List.nil

def baseEnv? : Option KEnv := checkDeclsSmall 200 #[] baseDecls

def testBaseDecls : Bool := baseEnv?.isSome
#guard testBaseDecls

/-- Theorems stay distinct from opaques in `KEnv`, and `baseEnv` has no admitted axioms. -/
def testTheoremOpaqueAxiom : Bool :=
  match baseEnv? with
  | none => false
  | some kE =>
    let thmDistinct := match (kE[8]? : Option KEntry) with | some (.«theorem» 0 _) => true | _ => false
    let noAx := kE.admittedAxioms.isEmpty
    let opqOk := match checkDecl 200 kE (.«opaque» 0 natTy natZero) with
      | some kE' => (match (kE'[9]? : Option KEntry) with | some (.«opaque» 0 _) => true | _ => false) && kE'.admittedAxioms.isEmpty
      | none => false
    let axOk := match checkDecl 200 kE (.«axiom» 0 natTy) with
      | some kE' => kE'.admittedAxioms == [(9, 0, natTy)]
      | none => false
    thmDistinct && noAx && opqOk && axOk
#guard testTheoremOpaqueAxiom

/-- A `theorem` whose type is in `Type` (`Nat`) instead of `Prop` is rejected. -/
def testNonPropTheoremRejected : Bool :=
  baseEnv?.isSome && (baseEnv?.bind (checkDecl 200 · (.«theorem» 0 natTy natZero))).isNone
#guard testNonPropTheoremRejected

/-! ### Positive tests: nested inductives, mutual, nested-of-nested, structure-η, Quot, K, aux ι -/

/-- `Tree : Type | node : List Tree → Tree` (pos 9 on `baseEnv`). -/
def kTree : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 3
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 9 0 #[] #[] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[], #[]] }
    ]
  }]
}

def testTree : Bool := (baseEnv?.bind (checkDecl 200 · (.«inductive» kTree))).isSome
#guard testTree

/-- `Tree`/`List` omitting the IH on the head of `cons` is a legitimate positive presentation and is accepted. -/
def kTreeOmitHeadIH : KInductive := {
  kTree with
  auxSorts := #[{
    containerPos := 3
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 9 0 #[] #[] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[1],
        ihTarget := #[.inr 0],
        ihTele := #[#[]],
        ihIndices := #[#[]] }
    ]
  }]
}

def testTreeOmitHeadIH : Bool := (baseEnv?.bind (checkDecl 200 · (.«inductive» kTreeOmitHeadIH))).isSome
#guard testTreeOmitHeadIH

/-- Auxiliary ι actually computing: defines `addNat`, `treeSize` (primary `Tree.rec`), and
`listTreeSize` (auxiliary `Tree.rec` `.inr 0`), and proves by `Eq.refl` that
`treeSize (node [node [], node []]) = 3` and `listTreeSize [node [], node []] = 2`. -/
def testAuxIotaCompute : Bool :=
  let treeTy := KExpr.ind 9 0 #[] #[] #[]
  let listTreeTy := KExpr.ind 3 0 #[] #[treeTy] #[]
  -- pos 10: addNat : Nat → Nat → Nat
  let addNatTy := KExpr.forallE natTy (KExpr.forallE natTy natTy)
  let addNatVal := KExpr.lam natTy (KExpr.lam natTy
    (KExpr.recr 2 (.inl 0) #[] lOne #[] #[.lam natTy natTy]
      #[.bvar 0, .lam natTy (.lam natTy (natSucc (.bvar 0)))] #[] (.bvar 1)))
  -- motives & minors for Tree/List size
  let m0 := KExpr.lam treeTy natTy
  let m1 := KExpr.lam listTreeTy natTy
  let minNode := KExpr.lam listTreeTy (KExpr.lam natTy (natSucc (.bvar 0)))
  let minNil := natZero
  let minCons := KExpr.lam treeTy (KExpr.lam listTreeTy (KExpr.lam natTy (KExpr.lam natTy
    (.app (.app (.const 10 #[]) (.bvar 1)) (.bvar 0)))))
  -- pos 11: treeSize : Tree → Nat
  let treeSizeTy := KExpr.forallE treeTy natTy
  let treeSizeVal := KExpr.lam treeTy
    (KExpr.recr 9 (.inl 0) #[] lOne #[] #[m0, m1] #[minNode, minNil, minCons] #[] (.bvar 0))
  -- pos 12: listTreeSize : List Tree → Nat (top-level auxiliary recursor `.inr 0`)
  let listTreeSizeTy := KExpr.forallE listTreeTy natTy
  let listTreeSizeVal := KExpr.lam listTreeTy
    (KExpr.recr 9 (.inr 0) #[] lOne #[] #[m0, m1] #[minNode, minNil, minCons] #[] (.bvar 0))
  let nilT := KExpr.ctor 3 0 0 #[] #[treeTy] #[] #[]
  let consT (x xs : KExpr) := KExpr.ctor 3 0 1 #[] #[treeTy] #[x] #[xs]
  let leaf := KExpr.ctor 9 0 0 #[] #[] #[] #[nilT]
  let twoLeaves := consT leaf (consT leaf nilT)
  let bigTree := KExpr.ctor 9 0 0 #[] #[] #[] #[twoLeaves]
  let nat2 := natSucc (natSucc natZero)
  let nat3 := natSucc nat2
  -- pos 13: theorem treeSize bigTree = 3
  let thmTreeTy := eqTy lOne natTy (.app (.const 11 #[]) bigTree) nat3
  let thmTreeVal := eqRefl lOne natTy nat3
  -- pos 14: theorem listTreeSize twoLeaves = 2
  let thmListTy := eqTy lOne natTy (.app (.const 12 #[]) twoLeaves) nat2
  let thmListVal := eqRefl lOne natTy nat2
  let ds : List KDecl :=
    KDecl.«inductive» kTree ::
    KDecl.«def» 0 addNatTy addNatVal ::
    KDecl.«def» 0 treeSizeTy treeSizeVal ::
    KDecl.«def» 0 listTreeSizeTy listTreeSizeVal ::
    KDecl.«theorem» 0 thmTreeTy thmTreeVal ::
    KDecl.«theorem» 0 thmListTy thmListVal :: List.nil
  (baseEnv?.bind (checkDecls 300 · ds)).isSome
#guard testAuxIotaCompute

/-- `VT : Nat → Type | fork : (n : Nat) → Vec (VT 0) n → VT n` (pos 9 on `baseEnv`). -/
def kVT : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[natTy]]
  level := lOne
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.bvar 0] }]
    targetIndices := #[.bvar 0]
  }]]
  auxSorts := #[{
    containerPos := 4
    sort := 0
    nindices := 1
    levels := #[]
    params := #[.ind 9 0 #[] #[] #[natZero]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 2, ctorNrecFields := 1,
        ihFieldPos := #[1, 2],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[natZero], #[.bvar 2]] }
    ]
  }]
}

def testVT : Bool := (baseEnv?.bind (checkDecl 200 · (.«inductive» kVT))).isSome
#guard testVT

/-- `AppBox (F : Type → Type) (A : Type) : Type | box : F A → AppBox F A` (pos 9)
and `TApp : Type | mk : AppBox (fun Y : Type => Y) TApp → TApp` (pos 10). -/
def kAppBox : KInductive := {
  nlevels := 0
  params := #[.forallE (.sort lOne) (.sort lOne), .sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[{ type := .app (.bvar 1) (.bvar 0), level := lOne }]
    recursive := #[]
    targetIndices := #[]
  }]]
  auxSorts := #[]
}

def kTApp : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.lam (.sort lOne) (.bvar 0), .ind 10 0 #[] #[] #[]]
    ctors := #[{
      ctorNfields := 1, ctorNrecFields := 0,
      ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]]
    }]
  }]
}

def testAppBox : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kAppBox :: KDecl.«inductive» kTApp :: List.nil))).isSome
#guard testAppBox

/-- `Phantom (A : Type) : Type | star : Phantom A` (pos 9)
and `TPhantom : Type | roll : Phantom (TPhantom → Nat) → TPhantom` (pos 10). -/
def kPhantom : KInductive := {
  nlevels := 0
  params := #[.sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

def kTPhantom : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.forallE (.ind 10 0 #[] #[] #[]) natTy]
    ctors := #[{
      ctorNfields := 0, ctorNrecFields := 0,
      ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[]
    }]
  }]
}

def testPhantom : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kPhantom :: KDecl.«inductive» kTPhantom :: List.nil))).isSome
#guard testPhantom

/-- Mutual primary block `Even`/`Odd : Type` (`ezero : Even`, `esucc : Odd → Even`, `osucc : Even → Odd`)
plus a theorem computing `count (esucc (osucc ezero)) = 2` via mutual `EvenOdd.rec`. -/
def kEvenOdd : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[], #[]]
  level := lOne
  ctors := #[
    #[
      { ordinary := #[], recursive := #[], targetIndices := #[] },
      { ordinary := #[], recursive := #[{ target := .inl 1, tele := #[], indices := #[] }], targetIndices := #[] }
    ],
    #[
      { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[], indices := #[] }], targetIndices := #[] }
    ]
  ]
  auxSorts := #[]
}

def testMutualPrimary : Bool :=
  let evenTy := KExpr.ind 9 0 #[] #[] #[]
  let oddTy := KExpr.ind 9 1 #[] #[] #[]
  let ezero := KExpr.ctor 9 0 0 #[] #[] #[] #[]
  let osucc (e : KExpr) := KExpr.ctor 9 1 0 #[] #[] #[] #[e]
  let esucc (o : KExpr) := KExpr.ctor 9 0 1 #[] #[] #[] #[o]
  let countExpr (e : KExpr) := KExpr.recr 9 (.inl 0) #[] lOne #[]
    #[.lam evenTy natTy, .lam oddTy natTy]
    #[natZero, .lam oddTy (.lam natTy (natSucc (.bvar 0))), .lam evenTy (.lam natTy (natSucc (.bvar 0)))]
    #[] e
  let nat2 := natSucc (natSucc natZero)
  let thmTy := eqTy lOne natTy (countExpr (esucc (osucc ezero))) nat2
  let thmVal := eqRefl lOne natTy nat2
  (baseEnv?.bind (checkDeclsSmall 200 · (KDecl.«inductive» kEvenOdd :: KDecl.«theorem» 0 thmTy thmVal :: List.nil))).isSome
#guard testMutualPrimary

/-- Nested-of-nested container:
`Rose (A : Type) : Type | tip : A → Rose A | branch : List (Rose A) → Rose A` (pos 9),
then `BRose : Type | node : Rose BRose → BRose` (pos 10). -/
def kRose : KInductive := {
  nlevels := 0
  params := #[.sort lOne]
  indices := #[#[]]
  level := lOne
  ctors := #[#[
    { ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]]
  auxSorts := #[{
    containerPos := 3
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 9 0 #[] #[.bvar 0] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[], #[]] }
    ]
  }]
}

def kBRose : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 10 0 #[] #[] #[]]
    ctors := #[
      { ctorNfields := 1, ctorNrecFields := 0,
        ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] },
      { ctorNfields := 0, ctorNrecFields := 1,
        ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }
    ]
  }]
}

def testNestedOfNested : Bool :=
  (baseEnv?.bind (checkDecls 300 · (KDecl.«inductive» kRose :: KDecl.«inductive» kBRose :: List.nil))).isSome
#guard testNestedOfNested

/-- Structure-η observation on a non-`Prop` structure `Unit : Type | star : Unit`:
`∀ u : Unit, Eq Unit u Unit.star` proved by `fun u => Eq.refl Unit u`.
Proof irrelevance cannot apply (`Unit : Type`); only `structure_eta` discharges `u ≡ Unit.star`. -/
def kUnit : KInductive := {
  nlevels := 0
  params := #[]
  indices := #[#[]]
  level := lOne
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

def testStructureEta : Bool :=
  let unitTy := KExpr.ind 9 0 #[] #[] #[]
  let unitStar := KExpr.ctor 9 0 0 #[] #[] #[] #[]
  let thmTy := KExpr.forallE unitTy (eqTy lOne unitTy (.bvar 0) unitStar)
  let thmVal := KExpr.lam unitTy (eqRefl lOne unitTy (.bvar 0))
  (baseEnv?.bind (checkDeclsSmall 200 · (KDecl.«inductive» kUnit :: KDecl.«theorem» 0 thmTy thmVal :: List.nil))).isSome
#guard testStructureEta

/-- Quotient elimination (`Quot.lift` reducing via `quotIota` on `Quot.mk`, plus `Quot.ind`). -/
def testQuotientElim : Bool :=
  let r := KExpr.lam natTy (KExpr.lam natTy trueTy)
  let f := KExpr.lam natTy natZero
  let h := KExpr.lam natTy (KExpr.lam natTy (KExpr.lam trueTy (eqRefl lOne natTy natZero)))
  let qTy := KExpr.quot 6 lOne natTy r
  let q1 := KExpr.quotMk 6 lOne natTy r (natSucc natZero)
  let lifted := KExpr.quotLift 6 lOne lOne natTy r natTy f h q1
  let thmLiftTy := eqTy lOne natTy lifted natZero
  let thmLiftVal := eqRefl lOne natTy natZero
  let thmIndTy := KExpr.forallE qTy trueTy
  let thmIndVal := KExpr.lam qTy (KExpr.quotInd 6 lOne natTy r (.lam qTy trueTy) (.lam natTy trueIntro) (.bvar 0))
  (baseEnv?.bind (checkDeclsSmall 200 · (KDecl.«theorem» 0 thmLiftTy thmLiftVal :: KDecl.«theorem» 0 thmIndTy thmIndVal :: List.nil))).isSome
#guard testQuotientElim

/-- K-like reduction on a neutral proof `h : Eq Nat 0 0`:
`∀ h : Eq Nat 0 0, Eq Nat (Eq.rec Nat 0 (fun _ _ => Nat) 1 0 h) 1` proved by `fun _ => Eq.refl Nat 1`.
Because `h` is a neutral variable, ordinary ι cannot fire; only K-like reduction succeeds. -/
def testKLikeReduction : Bool :=
  let eq00 := eqTy lOne natTy natZero natZero
  let mot := KExpr.lam natTy (KExpr.lam (eqTy lOne natTy natZero (.bvar 0)) natTy)
  let nat1 := natSucc natZero
  let recApp := KExpr.recr 5 (.inl 0) #[lOne] lOne #[natTy, natZero] #[mot] #[nat1] #[natZero] (.bvar 0)
  let thmTy := KExpr.forallE eq00 (eqTy lOne natTy recApp nat1)
  let thmVal := KExpr.lam eq00 (eqRefl lOne natTy nat1)
  (baseEnv?.bind (checkDeclSmall 200 · (KDecl.«theorem» 0 thmTy thmVal))).isSome
#guard testKLikeReduction

/-- Universe-polymorphic `Type u` nested inductive (`PolyList.{u}` + `PolyTree.{u} : Type u`)
is accepted because `1 ≤ u + 1` holds at every valuation. -/
def kPolyList : KInductive := {
  nlevels := 1
  params := #[.sort (.succ (.param 0))]
  indices := #[#[]]
  level := .succ (.param 0)
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[{ type := .bvar 0, level := .succ (.param 0) }],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[] }],
      targetIndices := #[] }
  ]]
  auxSorts := #[]
}

def kPolyTree : KInductive := {
  nlevels := 1
  params := #[]
  indices := #[#[]]
  level := .succ (.param 0)
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 9
    sort := 0
    nindices := 0
    levels := #[.param 0]
    params := #[.ind 10 0 #[.param 0] #[] #[]]
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1],
        ihTarget := #[.inl 0, .inr 0],
        ihTele := #[#[], #[]],
        ihIndices := #[#[], #[]] }
    ]
  }]
}

def testPolyTypeNested : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kPolyList :: KDecl.«inductive» kPolyTree :: List.nil))).isSome
#guard testPolyTypeNested

/-! ### Rejected inconsistent / excluded counterexamples
Every negative test verifies that the precursor stream is ACCEPTED (`isSome`)
and adding the single offending declaration is REJECTED (`isNone`). -/

/-- Helper: verify precursor stream `pre` is accepted on `baseEnv`, and adding `bad` is rejected. -/
def rejectsAfter (fuel : Nat) (pre : List KDecl) (bad : KDecl) : Bool :=
  match baseEnv?.bind (checkDecls fuel · pre) with
  | none => false
  | some kE => (checkDecl fuel kE bad).isNone

/-- Counterexample 1: `Neg (A : Type) | mk : (A → False) → Neg A`, then `B | node : Neg B → B`. -/
def kNeg : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.bvar 0) (.ind 0 0 #[] #[] #[]), level := lZero }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kBNeg : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testNegRejected : Bool := rejectsAfter 200 (KDecl.«inductive» kNeg :: List.nil) (KDecl.«inductive» kBNeg)
#guard testNegRejected

/-- Counterexample 2: `Cont (X : Type) | mk : ((X → Prop) → Prop) → Cont X`, then `C | node : Cont C → C`. -/
def kCont : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.forallE (.bvar 0) (.sort lZero)) (.sort lZero), level := lOne }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kCCont : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testContRejected : Bool := rejectsAfter 200 (KDecl.«inductive» kCont :: List.nil) (KDecl.«inductive» kCCont)
#guard testContRejected

/-- Counterexample 3: `D (A : Type) | lo | hi | branch : (A → D A) → D A`, then `BD | node : D BD → BD`. -/
def kD : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[.bvar 0], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def kBD : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }
    ]
  }]
}

def testDRejected : Bool := rejectsAfter 200 (KDecl.«inductive» kD :: List.nil) (KDecl.«inductive» kBD)
#guard testDRejected

/-- Counterexample 4: `Stamp (A : Type) : Type → Type | mk : Stamp A A`, then `BStamp | node : Stamp BStamp BStamp → BStamp`. -/
def kStamp : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.sort lOne]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]],
  auxSorts := #[]
}

def kBStamp : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[.ind 10 0 #[] #[] #[]] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testStampRejected : Bool := rejectsAfter 200 (KDecl.«inductive» kStamp :: List.nil) (KDecl.«inductive» kBStamp)
#guard testStampRejected

/-- Counterexample 5: `PBox (A : Type) : Prop | mk : A → PBox A`, then `BPBox : Type | leaf : Nat → BPBox | node : PBox BPBox → BPBox`. -/
def kPBox : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lZero,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kBPBox : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[{ type := natTy, level := lOne }], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testPBoxRejected : Bool := rejectsAfter 200 (KDecl.«inductive» kPBox :: List.nil) (KDecl.«inductive» kBPBox)
#guard testPBoxRejected

/-- Counterexample 6: `Big (X : Type) : Type 1 | mk : Type → X → Big X`,
then `Small : Type | base : Small | node : Big Small → Small`. -/
def kBig : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lTwo,
  ctors := #[#[{
    ordinary := #[{ type := .sort lOne, level := lTwo }, { type := .bvar 1, level := lOne }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def kSmall : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 2, ctorNrecFields := 0, ihFieldPos := #[1], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testSmallBigRejected : Bool := rejectsAfter 200 (KDecl.«inductive» kBig :: List.nil) (KDecl.«inductive» kSmall)
#guard testSmallBigRejected

/-- Counterexample 7: `Bad : Prop → Prop | base : Bad False | flip : Bad (Bad True) → Bad True`. -/
def kBad : KInductive := {
  nlevels := 0, params := #[], indices := #[#[.sort lZero]], level := lZero,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[.ind 0 0 #[] #[] #[]] },
    { ordinary := #[],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[.ind 9 0 #[] #[] #[.ind 1 0 #[] #[] #[]]] }],
      targetIndices := #[.ind 1 0 #[] #[] #[]] }
  ]],
  auxSorts := #[]
}

def testBadRejected : Bool := rejectsAfter 200 List.nil (KDecl.«inductive» kBad)
#guard testBadRejected

/-- Counterexample 8: `Evil (X : Type) : (X → Prop) → Type | mk : Evil X (fun _ => True)`,
then `TEvil | node : Evil TEvil (fun _ => True) → TEvil`. -/
def kEvil : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.forallE (.bvar 0) (.sort lZero)]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.lam (.bvar 0) (.ind 1 0 #[] #[] #[])] }]],
  auxSorts := #[]
}

def kTEvil : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.lam (.ind 10 0 #[] #[] #[]) (.ind 1 0 #[] #[] #[])] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testEvilRejected : Bool := rejectsAfter 200 (KDecl.«inductive» kEvil :: List.nil) (KDecl.«inductive» kTEvil)
#guard testEvilRejected

/-- Counterexample 9 (a): `BigBranch : Type | leaf | sup : (Type → BigBranch) → BigBranch`.
Oversized recursive binder (`Type : Type 1` > `Type 0`) must be rejected by `checkDecl`. -/
def kBigBranch : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[.sort lOne], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def testBigBranchRejected : Bool := rejectsAfter 200 List.nil (KDecl.«inductive» kBigBranch)
#guard testBigBranchRejected

/-- Counterexample 10 (b): `Bool` (pos 9), `Sum (A B : Type) : Type` (pos 10),
`W (A : Type) : Type | roll : Sum (A → Bool) (W A) → W A` (pos 11, ACCEPTED!),
followed by `BW : Type | node : W BW → BW` (pos 12, 1 `W` view, 0 IHs — REJECTED because
following `W.roll`'s recursive target `Sum (BW → Bool) (W BW)` exposes negative `BW → Bool`!). -/
def kBool : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def kSum : KInductive := {
  nlevels := 0, params := #[.sort lOne, .sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[{ type := .bvar 1, level := lOne }], recursive := #[], targetIndices := #[] },
    { ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def kW : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 10
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.forallE (.bvar 0) (.ind 9 0 #[] #[] #[]), .ind 11 0 #[] #[.bvar 0] #[]]
    ctors := #[
      { ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }
    ]
  }]
}

def kBW : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 11
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 12 0 #[] #[] #[]]
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testWTransitiveNegRejected : Bool :=
  rejectsAfter 300
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kW :: List.nil)
    (KDecl.«inductive» kBW)
#guard testWTransitiveNegRejected

/-- Counterexample 11 (c1): Nested block at level zero (`Prop`), rejected until the zero-level
set model is proved (`PropBox (P : Prop) : Type | mk : P → PropBox P` accepted,
then `TProp : Prop | seed : TProp | node : PropBox TProp → TProp` rejected). -/
def kPropBox : KInductive := {
  nlevels := 0, params := #[.sort lZero], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lZero }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kTProp : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lZero,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testLevelZeroNestedRejected : Bool :=
  rejectsAfter 200 (KDecl.«inductive» kPropBox :: List.nil) (KDecl.«inductive» kTProp)
#guard testLevelZeroNestedRejected

/-- Counterexample 12 (c2): Universe-polymorphic nested block at `Sort u` (admits zero valuation `u := 0`),
rejected (`Box.{u} (A : Sort u) : Sort u | mk : A → Box A` accepted,
then `PolySortT.{u} : Sort u | node : Box.{u} PolySortT.{u} → PolySortT.{u}` rejected). -/
def kSortBox : KInductive := {
  nlevels := 1, params := #[.sort (.param 0)], indices := #[#[]], level := .param 0,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := .param 0 }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kPolySortT : KInductive := {
  nlevels := 1, params := #[], indices := #[#[]], level := .param 0,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[.param 0], params := #[.ind 10 0 #[.param 0] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testPolySortZeroNestedRejected : Bool :=
  rejectsAfter 200 (KDecl.«inductive» kSortBox :: List.nil) (KDecl.«inductive» kPolySortT)
#guard testPolySortZeroNestedRejected

/-! ### Stage 3 Memoisation Cache Test -/

/-- Verifies that `convM` populates and hits `equalCache` (including symmetrically and at
opened lambda body roots, removable check #4), and that `evalM` populates `evalCache`. -/
def testMemoCache : Bool :=
  match baseEnv? with
  | none => false
  | some kE =>
    let idApp := KExpr.app (.const 7 #[]) natZero
    let lam1 := KExpr.lam natTy (.app (.const 7 #[]) (.bvar 0))
    let lam2 := KExpr.lam natTy (.bvar 0)
    let ρ0 := VEnv.mk #[] List.nil
    match evalM kE 0 100 idApp ρ0 Store.empty with
    | none => false
    | some (v1, st1) =>
      match evalM kE 0 100 natZero ρ0 st1 with
      | none => false
      | some (v2, st2) =>
        let (ok1, st3) := convM kE 0 100 0 v1 v2 st2
        -- Symmetric cache hit with fuel = 1 (insufficient to unfold `idNat` from scratch!)
        let (okSymHit, _) := convM kE 0 1 0 v2 v1 st3
        match evalM kE 0 100 lam1 ρ0 st3 with
        | none => false
        | some (vl1, st4) =>
          match evalM kE 0 100 lam2 ρ0 st4 with
          | none => false
          | some (vl2, st5) =>
            let (okLam, st6) := convM kE 0 100 0 vl1 vl2 st5
            -- Opened lambda body pair must be cached at depth 1 and hit with fuel = 1
            let (okLamHit, _) := convM kE 0 1 0 vl2 vl1 st6
            ok1 && okSymHit && okLam && okLamHit &&
              (st6.equalCache.size > 0) && (st6.evalCache.size > 0)
#guard testMemoCache

end Metalean.Checker.Value.Test
