/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Check
public import Metalean.Checker.Value.AccelVerify
public import Metalean.Checker.Value.Raw
meta import Metalean.Checker.Value.AccelVerify
meta import Metalean.Checker.Value.CheckSound
meta import Metalean.Checker.Value.Raw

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
Every negative test verifies:
1. the precursor stream is ACCEPTED (`isSome`),
2. adding the single offending declaration is REJECTED by `checkDecl` (`isNone`),
3. the EXACT rejecting clause fires (e.g. `checkGeneralInductive` passes while
   `checkNestedConsistency` fails, or `checkOrdinaryInductive` / `checkGeneralInductive` fails),
4. a minimal accepted control differing only in the offending feature is ACCEPTED. -/

/-- Helper: verify precursor `pre` is accepted, `bad` is rejected by `checkDecl`, and
`pin kE` holds (isolating the exact rejecting clause). -/
def rejectsPinned (fuel : Nat) (pre : List KDecl) (bad : KDecl) (pin : KEnv → Bool) : Bool :=
  match baseEnv?.bind (checkDecls fuel · pre) with
  | none => false
  | some kE => (checkDecl fuel kE bad).isNone && pin kE

/-- Helper: verify precursor `pre` followed by control `good` is accepted by `checkDecl`. -/
def acceptsAfter (fuel : Nat) (pre : List KDecl) (good : KDecl) : Bool :=
  match baseEnv?.bind (checkDecls fuel · pre) with
  | none => false
  | some kE => (checkDecl fuel kE good).isSome

/-- Counterexample 1: `Neg (A : Type) | mk : (A → False) → Neg A`, then `B | node : Neg B → B`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (negative field). -/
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

/-- Control 1: flip arrow to positive `Pos (A : Type) | mk : (False → A) → Pos A`. -/
def kPosCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.ind 0 0 #[] #[] #[]) (.bvar 1), level := lOne }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def testNegRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kNeg :: List.nil) (KDecl.«inductive» kBNeg)
    (fun kE => checkGeneralInductive 200 kE kBNeg && !checkNestedConsistency 200 kE kBNeg) &&
  acceptsAfter 200 (KDecl.«inductive» kPosCtrl :: List.nil) (KDecl.«inductive» kBNeg)
#guard testNegRejected

/-- Counterexample 2: `Cont (X : Type) | mk : ((X → Prop) → Prop) → Cont X`, then `C | node : Cont C → C`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (double-negation field). -/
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

/-- Control 2: positive field `(Prop → X)` instead of `((X → Prop) → Prop)`. -/
def kContCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .forallE (.sort lZero) (.bvar 1), level := lOne }],
                 recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def testContRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kCont :: List.nil) (KDecl.«inductive» kCCont)
    (fun kE => checkGeneralInductive 200 kE kCCont && !checkNestedConsistency 200 kE kCCont) &&
  acceptsAfter 200 (KDecl.«inductive» kContCtrl :: List.nil) (KDecl.«inductive» kCCont)
#guard testContRejected

/-- Counterexample 3: `D (A : Type) | lo | hi | branch : (A → D A) → D A`, then `BD | node : D BD → BD`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (recursive binder mentions `BD`). -/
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

/-- Control 3: recursive binder is `Nat` instead of `A`. -/
def kDCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[natTy], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def testDRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kD :: List.nil) (KDecl.«inductive» kBD)
    (fun kE => checkGeneralInductive 200 kE kBD && !checkNestedConsistency 200 kE kBD) &&
  acceptsAfter 200 (KDecl.«inductive» kDCtrl :: List.nil) (KDecl.«inductive» kBD)
#guard testDRejected

/-- Counterexample 4: `Stamp (A : Type) : Type → Type | mk : Stamp A A`, then `BStamp | node : Stamp BStamp BStamp → BStamp`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (self-mentioning index). -/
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

/-- Control 4: target index is `Nat` instead of `A`/`BStamp`. -/
def kStampCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.sort lOne]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[natTy] }]],
  auxSorts := #[]
}

def kBStampCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[natTy] }], targetIndices := #[] }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testStampRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kStamp :: List.nil) (KDecl.«inductive» kBStamp)
    (fun kE => checkGeneralInductive 200 kE kBStamp && !checkNestedConsistency 200 kE kBStamp) &&
  acceptsAfter 200 (KDecl.«inductive» kStampCtrl :: List.nil) (KDecl.«inductive» kBStampCtrl)
#guard testStampRejected

/-- Counterexample 5: `PBox (A : Type) : Prop | mk : A → PBox A`, then `BPBox : Type | leaf : Nat → BPBox | node : PBox BPBox → BPBox`.
Pinned: rejected by both `checkGeneralInductive` (M7: `1 ≤ imax 1 0`) and `checkNestedConsistency` (container level 0). -/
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

/-- Control 5: `TBox (A : Type) : Type | mk : A → TBox A` (container level `Type` instead of `Prop`). -/
def kTBoxCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def testPBoxRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kPBox :: List.nil) (KDecl.«inductive» kBPBox)
    (fun kE => !checkGeneralInductive 200 kE kBPBox && !checkNestedConsistency 200 kE kBPBox) &&
  acceptsAfter 200 (KDecl.«inductive» kTBoxCtrl :: List.nil) (KDecl.«inductive» kBPBox)
#guard testPBoxRejected

/-- Counterexample 6: `Big (X : Type) : Type 1 | mk : Type → X → Big X`,
then `Small : Type | base : Small | node : Big Small → Small`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (container level `2 ≤ 1` fails). -/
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

/-- Control 6: `SmallBox (X : Type) : Type | mk : Nat → X → SmallBox X` (container at level `Type`). -/
def kSmallBoxCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }, { type := .bvar 1, level := lOne }],
    recursive := #[], targetIndices := #[]
  }]],
  auxSorts := #[]
}

def testSmallBigRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kBig :: List.nil) (KDecl.«inductive» kSmall)
    (fun kE => checkGeneralInductive 200 kE kSmall && !checkNestedConsistency 200 kE kSmall) &&
  acceptsAfter 200 (KDecl.«inductive» kSmallBoxCtrl :: List.nil) (KDecl.«inductive» kSmall)
#guard testSmallBigRejected

/-- Counterexample 7: `Bad : Prop → Prop | base : Bad False | flip : Bad (Bad True) → Bad True`.
Pinned: ordinary path (`checkOrdinaryInductive`) rejects self-occurrence in recursive index. -/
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

/-- Control 7: `Good : Prop → Prop | base : Good False | step : Good True → Good True`. -/
def kGoodIdxCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[.sort lZero]], level := lZero,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[.ind 0 0 #[] #[] #[]] },
    { ordinary := #[],
      recursive := #[{ target := .inl 0, tele := #[], indices := #[.ind 1 0 #[] #[] #[]] }],
      targetIndices := #[.ind 1 0 #[] #[] #[]] }
  ]],
  auxSorts := #[]
}

def testBadRejected : Bool :=
  rejectsPinned 200 List.nil (KDecl.«inductive» kBad)
    (fun kE => !checkOrdinaryInductive 200 kE kBad) &&
  acceptsAfter 200 List.nil (KDecl.«inductive» kGoodIdxCtrl)
#guard testBadRejected

/-- Counterexample 8: `Evil (X : Type) : (X → Prop) → Type | mk : Evil X (fun _ => True)`,
then `TEvil | node : Evil TEvil (fun _ => True) → TEvil`.
Pinned: passes `checkGeneralInductive`, rejected by `checkNestedConsistency` (index telescope mentions `TEvil`). -/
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

/-- Control 8: index type `(Nat → Prop)` independent of `X`. -/
def kEvilCtrl : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[.forallE natTy (.sort lZero)]], level := lOne,
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.lam natTy (.ind 1 0 #[] #[] #[])] }]],
  auxSorts := #[]
}

def kTEvilCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[],
    recursive := #[{ target := .inr 0, tele := #[], indices := #[.lam natTy (.ind 1 0 #[] #[] #[])] }],
    targetIndices := #[]
  }]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 1, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testEvilRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kEvil :: List.nil) (KDecl.«inductive» kTEvil)
    (fun kE => checkGeneralInductive 200 kE kTEvil && !checkNestedConsistency 200 kE kTEvil) &&
  acceptsAfter 200 (KDecl.«inductive» kEvilCtrl :: List.nil) (KDecl.«inductive» kTEvilCtrl)
#guard testEvilRejected

/-- Counterexample 9 (a): `BigBranch : Type | leaf | sup : (Type → BigBranch) → BigBranch`.
Pinned: ordinary path (`checkOrdinaryInductive`) rejects oversized recursive binder (`Type : Type 1`). -/
def kBigBranch : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[.sort lOne], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

/-- Control 9 (a): binder `Nat : Type 0` fits `imax 1 1 ≤ 1`. -/
def kSmallBranchCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[natTy], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[]
}

def testBigBranchRejected : Bool :=
  rejectsPinned 200 List.nil (KDecl.«inductive» kBigBranch)
    (fun kE => !checkOrdinaryInductive 200 kE kBigBranch) &&
  acceptsAfter 200 List.nil (KDecl.«inductive» kSmallBranchCtrl)
#guard testBigBranchRejected

/-- Counterexample 9 (b): Nested oversized recursive binder exercising `checkGeneralInductive`'s
`checkKTeleTypesM (some kI.level)` guard (`RecBindersSmall`):
`NestedBigBranch : Type | leaf | sup : (Type → NestedBigBranch) → NestedBigBranch | wrap : List NestedBigBranch → NestedBigBranch`.
Pinned: rejected specifically by `checkGeneralInductive`, while `checkNestedConsistency` alone passes. -/
def kNestedBigBranch : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[.sort lOne], indices := #[] }], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 3, sort := 0, nindices := 0, levels := #[], params := #[.ind 9 0 #[] #[] #[]],
    ctors := #[
      { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
      { ctorNfields := 1, ctorNrecFields := 1,
        ihFieldPos := #[0, 1], ihTarget := #[.inl 0, .inr 0], ihTele := #[#[], #[]], ihIndices := #[#[], #[]] }
    ]
  }]
}

/-- Control 9 (b): replace binder `Type` with `Nat : Type 0`. -/
def kNestedSmallBranchCtrl : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inl 0, tele := #[natTy], indices := #[] }], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := kNestedBigBranch.auxSorts
}

def testNestedBigBranchRejected : Bool :=
  rejectsPinned 200 List.nil (KDecl.«inductive» kNestedBigBranch)
    (fun kE => !checkGeneralInductive 200 kE kNestedBigBranch && checkNestedConsistency 200 kE kNestedBigBranch) &&
  acceptsAfter 200 List.nil (KDecl.«inductive» kNestedSmallBranchCtrl)
#guard testNestedBigBranchRejected

/-- Counterexample 10 (a): `Bool` (pos 9), `Sum (A B : Type) : Type` (pos 10),
`W (A : Type) : Type | roll : Sum (A → Bool) (W A) → W A` (pos 11, ACCEPTED!),
followed by `BW : Type | node : W BW → BW` (pos 12, 1 `W` view, 0 IHs — REJECTED because
following `W.roll`'s recursive target `Sum (BW → Bool) (W BW)` exposes negative `BW → Bool`!).
Pinned: passes `checkGeneralInductive`, fails `checkNestedConsistency`. -/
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

/-- Control 10 (a): `WPos (A : Type) : Type | roll : Sum (Bool → A) (WPos A) → WPos A` (positive arrow). -/
def kWPos : KInductive := {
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
    params := #[.forallE (.ind 9 0 #[] #[] #[]) (.bvar 1), .ind 11 0 #[] #[.bvar 0] #[]]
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
  rejectsPinned 300
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kW :: List.nil)
    (KDecl.«inductive» kBW)
    (fun kE => checkGeneralInductive 300 kE kBW && !checkNestedConsistency 300 kE kBW) &&
  acceptsAfter 300
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kWPos :: List.nil)
    (KDecl.«inductive» kBW)
#guard testWTransitiveNegRejected

/-- Counterexample 10 (b): Depth-2 nested container rejection.
`W2 (A : Type) : Type | box : W A → W2 A` (pos 12, ACCEPTED; its own auxiliary view points to `W` at pos 11),
then `BW2 : Type | node : W2 BW2 → BW2` (pos 13, REJECTED at depth 2: `W2 BW2` → `W BW2` → `Sum (BW2 → Bool) (W BW2)`).
Control: replacing `W` with `WPos` accepts `BW2` at depth 2. -/
def kW2 : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lOne,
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
    params := #[.bvar 0]
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def kBW2 : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[{
    ordinary := #[]
    recursive := #[{ target := .inr 0, tele := #[], indices := #[] }]
    targetIndices := #[]
  }]]
  auxSorts := #[{
    containerPos := 12
    sort := 0
    nindices := 0
    levels := #[]
    params := #[.ind 13 0 #[] #[] #[]]
    ctors := #[{ ctorNfields := 0, ctorNrecFields := 1, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] }]
  }]
}

def testW2Depth2NegRejected : Bool :=
  rejectsPinned 400
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kW :: KDecl.«inductive» kW2 :: List.nil)
    (KDecl.«inductive» kBW2)
    (fun kE => checkGeneralInductive 400 kE kBW2 && !checkNestedConsistency 400 kE kBW2) &&
  acceptsAfter 400
    (KDecl.«inductive» kBool :: KDecl.«inductive» kSum :: KDecl.«inductive» kWPos :: KDecl.«inductive» kW2 :: List.nil)
    (KDecl.«inductive» kBW2)
#guard testW2Depth2NegRejected

/-- Counterexample 11 (c1): Nested block at level zero (`Prop`), rejected until the zero-level
set model is proved (`PropBox (P : Prop) : Type | mk : P → PropBox P` accepted,
then `TProp : Prop | seed : TProp | node : PropBox TProp → TProp` rejected).
Pinned: passes `checkGeneralInductive`, fails `checkNestedConsistency` (`1 ≤ 0`).
Control: `TType : Type` using `TBoxCtrl` at level 1 is accepted. -/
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

def kTTypeCtrl : KInductive := { kTProp with level := lOne }

def testLevelZeroNestedRejected : Bool :=
  rejectsPinned 200 (KDecl.«inductive» kPropBox :: List.nil) (KDecl.«inductive» kTProp)
    (fun kE => checkGeneralInductive 200 kE kTProp && !checkNestedConsistency 200 kE kTProp) &&
  acceptsAfter 200 (KDecl.«inductive» kTBoxCtrl :: List.nil) (KDecl.«inductive» kTTypeCtrl)
#guard testLevelZeroNestedRejected

/-- Counterexample 12 (c2): Universe-polymorphic nested block at `Sort u` (admits zero valuation `u := 0`),
rejected (`Box.{u} (A : Sort u) : Sort u | mk : A → Box A` accepted,
then `PolySortT.{u} : Sort u | node : Box.{u} PolySortT.{u} → PolySortT.{u}` rejected).
Pinned: passes `checkGeneralInductive`, fails `checkNestedConsistency` (`1 ≤ u`).
Control: `testPolyTypeNested` (at `Type u = Sort (u + 1)`). -/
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
  rejectsPinned 200 (KDecl.«inductive» kSortBox :: List.nil) (KDecl.«inductive» kPolySortT)
    (fun kE => checkGeneralInductive 200 kE kPolySortT && !checkNestedConsistency 200 kE kPolySortT) &&
  testPolyTypeNested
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
    match evalM kE {} 0 100 idApp ρ0 Store.empty with
    | none => false
    | some (v1, st1) =>
      match evalM kE {} 0 100 natZero ρ0 st1 with
      | none => false
      | some (v2, st2) =>
        let (ok1, st3) := convM kE {} 0 100 VCtx.empty v1 v2 st2
        -- Symmetric cache hit with fuel = 1 (insufficient to unfold `idNat` from scratch!)
        let (okSymHit, _) := convM kE {} 0 1 VCtx.empty v2 v1 st3
        match evalM kE {} 0 100 lam1 ρ0 st3 with
        | none => false
        | some (vl1, st4) =>
          match evalM kE {} 0 100 lam2 ρ0 st4 with
          | none => false
          | some (vl2, st5) =>
            let (okLam, st6) := convM kE {} 0 100 VCtx.empty vl1 vl2 st5
            -- Opened lambda body pair must be cached at depth 1 and hit with fuel = 1
            let (okLamHit, _) := convM kE {} 0 1 VCtx.empty vl2 vl1 st6
            ok1 && okSymHit && okLam && okLamHit &&
              (st6.equalCache.size > 0) && (st6.evalCache.size > 0)
#guard testMemoCache

/-! ### Stage 4 Tests: Partial-Arity Heads, `Nat` Literals, and Generalized Derived Projections -/

/-- Partial-arity named heads (`.head`) and `Nat` literals (`.natLit`):
1. `Nat.succ` as bare `.head (.ctor 2 0 1 #[])` has type `Nat → Nat` and converts to `fun n => Nat.succ n` (η).
2. Applying `.head (.ctor 2 0 1 #[])` to `.natLit 2 2` converts to `.natLit 2 3` and to `succ (succ (succ zero))`.
3. Partial `.head (.ind 4 0 #[])` (Vec) applied to `Nat` then `0` converts to `Vec Nat 0`. -/
def testPartialHeadsAndNatLit : Bool :=
  let ka : KAccel := { natPos? := some 2 }
  let succHead := KExpr.head (.ctor 2 0 1 #[])
  let succLam := KExpr.lam natTy (natSucc (.bvar 0))
  let thmEtaTy := eqTy lOne (KExpr.forallE natTy natTy) succHead succLam
  let thmEtaVal := eqRefl lOne (KExpr.forallE natTy natTy) succLam
  let nat3 := natSucc (natSucc (natSucc natZero))
  let thmLitTy := eqTy lOne natTy (.app succHead (.natLit 2 2)) nat3
  let thmLitVal := eqRefl lOne natTy (.natLit 2 3)
  let vecPart := KExpr.app (.app (.head (.ind 4 0 #[])) natTy) (.natLit 2 0)
  let vecSat := KExpr.ind 4 0 #[] #[natTy] #[natZero]
  let thmVecTy := eqTy lTwo (.sort lOne) vecPart vecSat
  let thmVecVal := eqRefl lTwo (.sort lOne) vecSat
  let ds : List KDecl :=
    KDecl.«theorem» 0 thmEtaTy thmEtaVal ::
    KDecl.«theorem» 0 thmLitTy thmLitVal ::
    KDecl.«theorem» 0 thmVecTy thmVecVal :: List.nil
  (baseEnv?.bind (fun kE => checkDecls 200 kE ds ka)).isSome
#guard testPartialHeadsAndNatLit

/-- Generalized derived projections (`KExpr.proj`):
1. Recursive/nested owner `Tree : Type | node : List Tree → Tree`: projecting field `.inr 0`
   recovers the stored `List Tree`.
2. Prop-masked owner `Masked (P : Prop) : Prop | mk : Nat → P → Masked P`: projecting the
   proof field `.inl 1` is accepted, while projecting the data field `.inl 0` (`Nat : Type`)
   from `Prop` is rejected. -/
def kPUnit : KInductive := {
  nlevels := 1
  params := #[]
  indices := #[#[]]
  level := .param 0
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]
}

def kMasked : KInductive := {
  nlevels := 0
  params := #[.sort lZero]
  indices := #[#[]]
  level := lZero
  ctors := #[#[{
    ordinary := #[{ type := natTy, level := lOne }, { type := .bvar 1, level := lZero }]
    recursive := #[]
    targetIndices := #[]
  }]]
  auxSorts := #[]
}

def testGeneralizedProj : Bool :=
  let ka : KAccel := { punitPos? := some 9 }
  -- pos 9: PUnit, pos 10: Tree (nested)
  let kTree10 : KInductive := {
    kTree with
    auxSorts := #[{
      containerPos := 3, sort := 0, nindices := 0, levels := #[]
      params := #[.ind 10 0 #[] #[] #[]]
      ctors := #[
        { ctorNfields := 0, ctorNrecFields := 0, ihFieldPos := #[], ihTarget := #[], ihTele := #[], ihIndices := #[] },
        { ctorNfields := 1, ctorNrecFields := 1, ihFieldPos := #[0, 1], ihTarget := #[.inl 0, .inr 0],
          ihTele := #[#[], #[]], ihIndices := #[#[], #[]] }
      ]
    }]
  }
  let treeTy := KExpr.ind 10 0 #[] #[] #[]
  let listTreeTy := KExpr.ind 3 0 #[] #[treeTy] #[]
  let nilT := KExpr.ctor 3 0 0 #[] #[treeTy] #[] #[]
  let leaf := KExpr.ctor 10 0 0 #[] #[] #[] #[nilT]
  let thmTreeProjTy := eqTy lOne listTreeTy (.proj 9 10 0 (.inr 0) leaf) nilT
  let thmTreeProjVal := eqRefl lOne listTreeTy nilT
  let treeOk := (baseEnv?.bind (fun kE =>
    checkDecls 300 kE (KDecl.«inductive» kPUnit :: KDecl.«inductive» kTree10 ::
      KDecl.«theorem» 0 thmTreeProjTy thmTreeProjVal :: List.nil) ka)).isSome
  -- pos 9: PUnit, pos 10: Masked (Prop with Nat and P fields)
  let maskedVal := KExpr.ctor 10 0 0 #[] #[trueTy] #[natZero, trueIntro] #[]
  let goodProjDecl := KDecl.«theorem» 0 trueTy (.proj 9 10 0 (.inl 1) maskedVal)
  let badProjDecl := KDecl.«def» 0 natTy (.proj 9 10 0 (.inl 0) maskedVal)
  let maskedEnv? := baseEnv?.bind (fun kE =>
    checkDecls 200 kE (KDecl.«inductive» kPUnit :: KDecl.«inductive» kMasked :: List.nil) ka)
  let maskedOk := match maskedEnv? with
    | none => false
    | some kE => (checkDecl 200 kE goodProjDecl ka).isSome && (checkDecl 200 kE badProjDecl ka).isNone
  treeOk && maskedOk
#guard testGeneralizedProj

/-! ### Stage 4 Verified Acceleration Test (`verifyNatAdd`: real vs fake `Nat.add`) -/

/-- Verified arithmetic acceleration (`AccelVerify.verifyNatAdd`):
1. Real `Nat.add` (via `Nat.rec`) passes `verifyNatAdd`, activating `addPos?`, and proves `2 + 3 = 5`.
2. Fake `Nat.add := fun _ _ => 0` fails `verifyNatAdd`, leaving `addPos? = none`, so
   `2 + 3 = 5` is REJECTED while `2 + 3 = 0` is ACCEPTED. -/
def testVerifiedNatAdd : Bool :=
  match baseEnv? with
  | none => false
  | some kE =>
    -- pos 2 is `Nat`, pos 9 will be `Nat.add`
    let addTy : KExpr := .forallE natTy (.forallE natTy natTy)
    let addRealVal : KExpr :=
      .lam natTy (.lam natTy
        (.recr 2 (.inl 0) #[] lOne #[] #[.lam natTy natTy] #[.bvar 1, .lam natTy (.lam natTy (natSucc (.bvar 0)))] #[] (.bvar 0)))
    let addFakeVal : KExpr := .lam natTy (.lam natTy natZero)
    let kaNat : KAccel := { natPos? := some 2 }
    let thm23eq5 : KDecl := KDecl.«theorem» 0
      (eqTy lOne natTy (.app (.app (.const 9 #[]) (.natLit 2 2)) (.natLit 2 3)) (.natLit 2 5))
      (eqRefl lOne natTy (.natLit 2 5))
    let thm23eq0 : KDecl := KDecl.«theorem» 0
      (eqTy lOne natTy (.app (.app (.const 9 #[]) (.natLit 2 2)) (.natLit 2 3)) (.natLit 2 0))
      (eqRefl lOne natTy (.natLit 2 0))
    let realOk := match checkDecl 300 kE (KDecl.«def» 0 addTy addRealVal) kaNat with
      | none => false
      | some kE1 =>
        verifyNatAdd 300 kE1 kaNat 2 9 &&
        (checkDecl 300 kE1 thm23eq5 { kaNat with addPos? := some 9 }).isSome
    let fakeOk := match checkDecl 300 kE (KDecl.«def» 0 addTy addFakeVal) kaNat with
      | none => false
      | some kE1 =>
        !verifyNatAdd 300 kE1 kaNat 2 9 &&
        (checkDecl 300 kE1 thm23eq5 kaNat).isNone &&
        (checkDecl 300 kE1 thm23eq0 kaNat).isSome
    realOk && fakeOk
#guard testVerifiedNatAdd

/-! ### Stage 4 Raw `Export.Decl` Tests: U1–U4, W4 Recursor Checks, Extra-Ctor Pinning, Fuelled WHNF -/

def eProp : Export.Expr := .sort .zero
def eType : Export.Expr := .sort (.succ .zero)
def eNat : Export.Expr := .const ``Nat List.nil
def eNatZero : Export.Expr := .const ``Nat.zero List.nil
def eNatSucc : Export.Expr := .const ``Nat.succ List.nil

def rawNatRecType : Export.Expr :=
  -- (motive : Nat → Sort u) → motive Nat.zero → ((n : Nat) → motive n → motive (Nat.succ n)) → (t : Nat) → motive t
  .forallE (.forallE eNat (.sort (.param `u)))
    (.forallE (.app (.bvar 0) eNatZero)
      (.forallE (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
        (.forallE eNat (.app (.bvar 3) (.bvar 0)))))

def rawNatDecl : Export.Decl :=
  .inductive
    ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
       ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
    ({ name := ``Nat.zero, levelParams := List.nil, type := eNat } ::
     { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat } :: List.nil)
    ({ name := `Nat.rec, levelParams := `u :: List.nil, type := rawNatRecType } :: List.nil)

/-- U1: Inductive header visibility before reduction.
1. Valid `T : Type | T.mk : T` with `T.rec` is accepted.
2. `T : (let x : T := T.mk; Type)` (erased `let` mentioning own type/ctor) is rejected.
3. `T.mk : (let x : T := T.mk; T)` (ctor mentioning own ctor under erased `let`) is rejected.
4. `T.rec : (let x := T.rec; <valid rec type>)` (recursor type mentioning itself) is rejected.
5. `T : (let x : U := U.u; Type)` (mentioning an already-admitted earlier block) is accepted. -/
def testRawU1Scope : Bool :=
  let eT : Export.Expr := .const `T List.nil
  let eTmk : Export.Expr := .const `T.mk List.nil
  let eTrec : Export.Expr := .const `T.rec (.param `u :: List.nil)
  let validTRecTy : Export.Expr :=
    .forallE (.forallE eT (.sort (.param `u)))
      (.forallE (.app (.bvar 0) eTmk)
        (.forallE eT (.app (.bvar 2) (.bvar 0))))
  let mkT (tTy mkTy recTy : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `T, levelParams := List.nil, type := tTy, numParams := 0, numIndices := 0,
         ctors := `T.mk :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := `T.mk, levelParams := List.nil, type := mkTy } :: List.nil)
      ({ name := `T.rec, levelParams := `u :: List.nil, type := recTy } :: List.nil)
  let okBase := (checkRawDecls 200 (mkT eType eT validTRecTy :: List.nil)).isOk
  let badFormer := (checkRawDecls 200 (mkT (.letE eT eTmk eType) eT validTRecTy :: List.nil)).isOk
  let badCtor := (checkRawDecls 200 (mkT eType (.letE eT eTmk eT) validTRecTy :: List.nil)).isOk
  let badRec := (checkRawDecls 200 (mkT eType eT (.letE validTRecTy eTrec validTRecTy) :: List.nil)).isOk
  let uDecl : Export.Decl :=
    .inductive
      ({ name := `U, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := `U.u :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := `U.u, levelParams := List.nil, type := .const `U List.nil } :: List.nil)
      List.nil
  let okEarlierLet :=
    (checkRawDecls 200
      (uDecl :: mkT (.letE (.const `U List.nil) (.const `U.u List.nil) eType) eT validTRecTy :: List.nil)).isOk
  okBase && !badFormer && !badCtor && !badRec && okEarlierLet
#guard testRawU1Scope

/-- U2: `String` acceleration carries its exact sort index in a mutual block.
With `D` at sort 0 and `String` at sort 1:
1. Defining `String.ofList : List Char → D` does NOT activate `strPos?`, so `def d : D := ""`
   is rejected (while the prefix through `String.ofList` is accepted).
2. Defining `String.ofList : List Char → String` DOES activate `strPos?` with sort 1, so
   `def s : String := ""` is accepted and `def d : D := ""` is rejected. -/
def testRawU2StringSort : Bool :=
  let eList (u : Export.Level) (α : Export.Expr) : Export.Expr := .app (.const ``List (u :: List.nil)) α
  let eChar : Export.Expr := .const ``Char List.nil
  let eCharMk : Export.Expr := .const ``Char.mk List.nil
  let eD : Export.Expr := .const `D List.nil
  let eDmk : Export.Expr := .const `D.mk List.nil
  let eStr : Export.Expr := .const ``String List.nil
  let eStrMk : Export.Expr := .const `String.mk List.nil
  let listDecl : Export.Decl :=
    .inductive
      ({ name := ``List, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u))) (.sort (.succ (.param `u))),
         numParams := 1, numIndices := 0, ctors := ``List.nil :: ``List.cons :: List.nil,
         numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := ``List.nil, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u))) (eList (.param `u) (.bvar 0)) } ::
       { name := ``List.cons, levelParams := `u :: List.nil,
         type := .forallE (.sort (.succ (.param `u)))
           (.forallE (.bvar 0)
             (.forallE (eList (.param `u) (.bvar 1)) (eList (.param `u) (.bvar 2)))) } :: List.nil)
      List.nil
  let charDecl : Export.Decl :=
    .inductive
      ({ name := ``Char, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := ``Char.mk :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := ``Char.mk, levelParams := List.nil, type := .forallE eNat (.forallE eNat eChar) } :: List.nil)
      List.nil
  let charOfNatDecl : Export.Decl :=
    .def { name := ``Char.ofNat, levelParams := List.nil, type := .forallE eNat eChar }
      (.lam eNat (.app (.app eCharMk (.bvar 0)) (.bvar 0))) .safe .opaque
  let mutualDStr : Export.Decl :=
    .inductive
      ({ name := `D, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := `D.mk :: List.nil, numNested := 0, isUnsafe := false } ::
       { name := ``String, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := `String.mk :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := `D.mk, levelParams := List.nil, type := eD } ::
       { name := `String.mk, levelParams := List.nil, type := eStr } :: List.nil)
      List.nil
  let base := rawNatDecl :: listDecl :: charDecl :: charOfNatDecl :: mutualDStr :: List.nil
  let fakeOfList : Export.Decl :=
    .def { name := ``String.ofList, levelParams := List.nil,
           type := .forallE (eList .zero eChar) eD }
      (.lam (eList .zero eChar) eDmk) .safe .opaque
  let goodOfList : Export.Decl :=
    .def { name := ``String.ofList, levelParams := List.nil,
           type := .forallE (eList .zero eChar) eStr }
      (.lam (eList .zero eChar) eStrMk) .safe .opaque
  let defD : Export.Decl :=
    .def { name := `d, levelParams := List.nil, type := eD } (.stringLit "") .safe .opaque
  let defS : Export.Decl :=
    .def { name := `s, levelParams := List.nil, type := eStr } (.stringLit "") .safe .opaque
  let fakePreOk := match checkRawDecls 300 (base ++ (fakeOfList :: List.nil)) with
    | .ok st => st.ka.strPos?.isNone
    | .error _ => false
  let fakeLitRej := !(checkRawDecls 300 (base ++ (fakeOfList :: defD :: List.nil))).isOk
  let goodLitOk := (checkRawDecls 300 (base ++ (goodOfList :: defS :: List.nil))).isOk
  let goodLitWrongTyRej := !(checkRawDecls 300 (base ++ (goodOfList :: defD :: List.nil))).isOk
  fakePreOk && fakeLitRej && goodLitOk && goodLitWrongTyRej
#guard testRawU2StringSort

/-- U3: Recursor universe arity matches large-elimination eligibility.
1. `Nat.rec` (large-eliminating, `nlevels = 0`) accepts `[.zero]` and rejects `[]`.
2. `Or.rec` (`Prop`-only, `nlevels = 0`) accepts `[]` and rejects `[.zero]`. -/
def testRawU3RecArity : Bool :=
  let natRecPropTy : Export.Expr :=
    .forallE (.forallE eNat eProp)
      (.forallE (.app (.bvar 0) eNatZero)
        (.forallE (.forallE eNat (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app eNatSucc (.bvar 1)))))
          (.forallE eNat (.app (.bvar 3) (.bvar 0)))))
  let goodNatRecUse : Export.Decl :=
    .def { name := `okNatRec, levelParams := List.nil, type := natRecPropTy }
      (.const `Nat.rec (.zero :: List.nil)) .safe .opaque
  let badNatRecUse : Export.Decl :=
    .def { name := `badNatRec, levelParams := List.nil, type := natRecPropTy }
      (.const `Nat.rec List.nil) .safe .opaque
  let eOr : Export.Expr := .const `Or List.nil
  let eOrInl : Export.Expr := .const `Or.inl List.nil
  let eOrInr : Export.Expr := .const `Or.inr List.nil
  let orRecTy : Export.Expr :=
    .forallE eProp (.forallE eProp
      (.forallE (.forallE (.app (.app eOr (.bvar 1)) (.bvar 0)) eProp)
        (.forallE (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app eOrInl (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.forallE (.forallE (.bvar 2) (.app (.bvar 2) (.app (.app (.app eOrInr (.bvar 4)) (.bvar 3)) (.bvar 0))))
            (.forallE (.app (.app eOr (.bvar 4)) (.bvar 3))
              (.app (.bvar 3) (.bvar 0)))))))
  let orDecl : Export.Decl :=
    .inductive
      ({ name := `Or, levelParams := List.nil, type := .forallE eProp (.forallE eProp eProp),
         numParams := 2, numIndices := 0, ctors := `Or.inl :: `Or.inr :: List.nil,
         numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := `Or.inl, levelParams := List.nil,
         type := .forallE eProp (.forallE eProp (.forallE (.bvar 1) (.app (.app eOr (.bvar 2)) (.bvar 1)))) } ::
       { name := `Or.inr, levelParams := List.nil,
         type := .forallE eProp (.forallE eProp (.forallE (.bvar 0) (.app (.app eOr (.bvar 2)) (.bvar 1)))) } :: List.nil)
      ({ name := `Or.rec, levelParams := List.nil, type := orRecTy } :: List.nil)
  let goodOrRecUse : Export.Decl :=
    .def { name := `okOrRec, levelParams := List.nil, type := orRecTy }
      (.const `Or.rec List.nil) .safe .opaque
  let badOrRecUse : Export.Decl :=
    .def { name := `badOrRec, levelParams := List.nil, type := orRecTy }
      (.const `Or.rec (.zero :: List.nil)) .safe .opaque
  (checkRawDecls 200 (rawNatDecl :: goodNatRecUse :: List.nil)).isOk &&
  !(checkRawDecls 200 (rawNatDecl :: badNatRecUse :: List.nil)).isOk &&
  (checkRawDecls 200 (orDecl :: goodOrRecUse :: List.nil)).isOk &&
  !(checkRawDecls 200 (orDecl :: badOrRecUse :: List.nil)).isOk
#guard testRawU3RecArity

/-- U4: Literal acceleration requires the public Lean constructor names in order.
1. `Nat` with renamed constructors `z`/`s` does NOT activate `natPos?`, so `def n : Nat := 0`
   is rejected (whereas real `Nat.zero`/`Nat.succ` accepts it).
2. `Bool` with swapped `Bool.true` / `Bool.false` does NOT activate `boolPos?` (whereas
   `Bool.false` first, `Bool.true` second activates it). -/
def testRawU4CtorNames : Bool :=
  let fakeNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := `Nat.z :: `Nat.s :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := `Nat.z, levelParams := List.nil, type := eNat } ::
       { name := `Nat.s, levelParams := List.nil, type := .forallE eNat eNat } :: List.nil)
      List.nil
  let defZeroLit : Export.Decl :=
    .def { name := `n, levelParams := List.nil, type := eNat } (.natLit 0) .safe .opaque
  let fakeNatOk := (checkRawDecls 200 (fakeNat :: List.nil)).isOk
  let fakeNatLitRej := !(checkRawDecls 200 (fakeNat :: defZeroLit :: List.nil)).isOk
  let realNatLitOk := (checkRawDecls 200 (rawNatDecl :: defZeroLit :: List.nil)).isOk
  let eBool : Export.Expr := .const ``Bool List.nil
  let swappedBool : Export.Decl :=
    .inductive
      ({ name := ``Bool, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := ``Bool.true :: ``Bool.false :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := ``Bool.true, levelParams := List.nil, type := eBool } ::
       { name := ``Bool.false, levelParams := List.nil, type := eBool } :: List.nil)
      List.nil
  let realBool : Export.Decl :=
    .inductive
      ({ name := ``Bool, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := ``Bool.false :: ``Bool.true :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := ``Bool.false, levelParams := List.nil, type := eBool } ::
       { name := ``Bool.true, levelParams := List.nil, type := eBool } :: List.nil)
      List.nil
  let swappedBoolNoAccel := match checkRawDecls 200 (swappedBool :: List.nil) with
    | .ok st => st.ka.boolPos?.isNone
    | .error _ => false
  let realBoolAccel := match checkRawDecls 200 (realBool :: List.nil) with
    | .ok st => st.ka.boolPos? == some 1
    | .error _ => false
  fakeNatOk && fakeNatLitRej && realNatLitOk && swappedBoolNoAccel && realBoolAccel
#guard testRawU4CtorNames

/-- W4: Exported recursor types are checked against the kernel's recursor (including through
the permutation wrapper for interleaved constructor fields).
1. Forged `Nat.rec` type is rejected.
2. Interleaved `Pair (α : Type) : Type | Pair.mk : Pair α → α → Pair α` (recursive field
   before ordinary field) accepts its Lean-order `Pair.rec` type and rejects a forged one. -/
def testRawW4RecursorType : Bool :=
  let forgedNat : Export.Decl :=
    .inductive
      ({ name := ``Nat, levelParams := List.nil, type := eType, numParams := 0, numIndices := 0,
         ctors := ``Nat.zero :: ``Nat.succ :: List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := ``Nat.zero, levelParams := List.nil, type := eNat } ::
       { name := ``Nat.succ, levelParams := List.nil, type := .forallE eNat eNat } :: List.nil)
      ({ name := `Nat.rec, levelParams := `u :: List.nil, type := .forallE eNat eNat } :: List.nil)
  let forgedNatRej := !(checkRawDecls 200 (forgedNat :: List.nil)).isOk
  let ePair : Export.Expr := .const `Pair List.nil
  let ePairMk : Export.Expr := .const `Pair.mk List.nil
  let pairRecTy : Export.Expr :=
    -- (α : Type) → (motive : Pair α → Sort u) →
    --   ((p : Pair α) → (a : α) → motive p → motive (Pair.mk α p a)) → (t : Pair α) → motive t
    .forallE eType
      (.forallE (.forallE (.app ePair (.bvar 0)) (.sort (.param `u)))
        (.forallE
          (.forallE (.app ePair (.bvar 1))
            (.forallE (.bvar 2)
              (.forallE (.app (.bvar 2) (.bvar 1))
                (.app (.bvar 3) (.app (.app (.app ePairMk (.bvar 4)) (.bvar 2)) (.bvar 1))))))
          (.forallE (.app ePair (.bvar 2))
            (.app (.bvar 2) (.bvar 0)))))
  let mkPair (recTy : Export.Expr) : Export.Decl :=
    .inductive
      ({ name := `Pair, levelParams := List.nil, type := .forallE eType eType,
         numParams := 1, numIndices := 0, ctors := `Pair.mk :: List.nil,
         numNested := 0, isUnsafe := false } :: List.nil)
      ({ name := `Pair.mk, levelParams := List.nil,
         type := .forallE eType (.forallE (.app ePair (.bvar 0)) (.forallE (.bvar 1) (.app ePair (.bvar 2)))) } :: List.nil)
      ({ name := `Pair.rec, levelParams := `u :: List.nil, type := recTy } :: List.nil)
  let pairOk := (checkRawDecls 300 (mkPair pairRecTy :: List.nil)).isOk
  let pairBadRec := !(checkRawDecls 300 (mkPair (.forallE eType eType) :: List.nil)).isOk
  forgedNatRej && pairOk && pairBadRec
#guard testRawW4RecursorType

/-- Fable Finding 2 (extra-constructor witness) & fuelled raw WHNF termination witness (`Ω`).
1. For `inductive False : Prop` (`ctors = []`), a bogus `kI` with 1 nullary constructor passes
   `checkDecl` but is rejected by `checkIndShapePost`, while the true 0-constructor `kI` passes.
2. An unchecked self-application `Ω = (fun x => x x) (fun x => x x)` as an inductive former
   type terminates cleanly under fuel and is rejected. -/
def testRawShapePinAndFuel : Bool :=
  let falseTy : Export.InductiveType :=
    { name := `False, levelParams := List.nil, type := eProp, numParams := 0, numIndices := 0,
      ctors := List.nil, numNested := 0, isUnsafe := false }
  let kIFalse : KInductive :=
    { nlevels := 0, params := #[], indices := #[#[]], level := .zero, ctors := #[#[]], auxSorts := #[] }
  let kIFake : KInductive :=
    { nlevels := 0, params := #[], indices := #[#[]], level := .zero,
      ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]], auxSorts := #[] }
  let st0 := RawState.initial 200
  let stMidTrue : RawState :=
    { st0 with kE := st0.kE.push (.inductive kIFalse), table := st0.table.insert `False (.ind 1 0) }
  let stMidFake : RawState :=
    { st0 with kE := st0.kE.push (.inductive kIFake), table := st0.table.insert `False (.ind 1 0) }
  let shapeTrueOk := (checkIndShapePost stMidTrue 1 kIFalse (falseTy :: List.nil) List.nil List.nil).isOk
  let shapeFakeRej := !(checkIndShapePost stMidFake 1 kIFake (falseTy :: List.nil) List.nil List.nil).isOk
  let omega : Export.Expr :=
    let selfApp := Export.Expr.lam eType (.app (.bvar 0) (.bvar 0))
    .app selfApp selfApp
  let omegaDecl : Export.Decl :=
    .inductive
      ({ name := `Omega, levelParams := List.nil, type := omega, numParams := 0, numIndices := 0,
         ctors := List.nil, numNested := 0, isUnsafe := false } :: List.nil)
      List.nil List.nil
  let omegaRej := !(checkRawDecls 20 (omegaDecl :: List.nil)).isOk
  shapeTrueOk && shapeFakeRej && omegaRej
#guard testRawShapePinAndFuel

end Metalean.Checker.Value.Test
