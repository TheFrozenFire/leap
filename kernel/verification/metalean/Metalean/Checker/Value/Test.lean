/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.CheckSound

/-!
# Executable Smoke Tests for the Value-Based Kernel (Stage 2)

Exercises `checkDecl`, `checkDecls`, `checkDeclsSmall`, and `checkNestedConsistency` on:
1. Ordinary inductives (`False`, `True`, `Nat`, `List`, `Vec`, `Eq`), `Quot`, `def`, and `theorem`.
2. Positive nested inductives (`Tree`/`List`, indexed `VT`/`Vec`, `AppBox (fun Y => Y) T`, `Phantom (T → Nat)`).
3. Inconsistent / excluded nested counterexamples (`Neg`, `Cont`, `D`, `Stamp`, `PBox`, `Small`/`Big`, `Bad`, `Evil`),
   verifying that `checkDecl` rejects every one of them.
-/

@[expose] public section

namespace Metalean.Checker.Value.Test

open Metalean.Checker.Fast (FLevel)

abbrev lZero : FLevel := .zero
abbrev lOne : FLevel := .succ .zero
abbrev lTwo : FLevel := .succ (.succ .zero)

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

/-- Base stream of axiom-free ordinary declarations (pos 0..8):
`False`, `True`, `Nat`, `List`, `Vec`, `Eq`, `Quot`, `idNat`, `idNat_zero`. -/
def baseDecls : List KDecl :=
  let natTy := KExpr.ind 2 0 #[] #[] #[]
  let natZero := KExpr.ctor 2 0 0 #[] #[] #[] #[]
  let idNatTy := KExpr.forallE natTy natTy
  let idNatVal := KExpr.lam natTy (.bvar 0)
  let eqZeroTy := KExpr.ind 5 0 #[lOne] #[natTy, .app (.const 7 #[]) natZero] #[natZero]
  let eqZeroVal := KExpr.ctor 5 0 0 #[lOne] #[natTy, natZero] #[] #[]
  KDecl.«inductive» kFalse ::
  KDecl.«inductive» kTrue ::
  KDecl.«inductive» kNat ::
  KDecl.«inductive» kList ::
  KDecl.«inductive» kVec ::
  KDecl.«inductive» kEq ::
  KDecl.quot 5 ::
  KDecl.«def» 0 idNatTy idNatVal ::
  KDecl.«theorem» 0 eqZeroTy eqZeroVal :: []

def baseEnv? : Option KEnv := checkDeclsSmall 200 #[] baseDecls

def testBaseDecls : Bool := baseEnv?.isSome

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

/-- `VT : Nat → Type | fork : (n : Nat) → Vec (VT 0) n → VT n` (pos 9 on `baseEnv`). -/
def kVT : KInductive :=
  let natTy := KExpr.ind 2 0 #[] #[] #[]
  let natZero := KExpr.ctor 2 0 0 #[] #[] #[] #[]
  { nlevels := 0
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
    }] }

def testVT : Bool := (baseEnv?.bind (checkDecl 200 · (.«inductive» kVT))).isSome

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
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kAppBox :: KDecl.«inductive» kTApp :: []))).isSome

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

def kTPhantom : KInductive :=
  let natTy := KExpr.ind 2 0 #[] #[] #[]
  { nlevels := 0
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
    }] }

def testPhantom : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kPhantom :: KDecl.«inductive» kTPhantom :: []))).isSome

/-! ### Rejected inconsistent / excluded counterexamples -/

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

def testNegRejected : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kNeg :: KDecl.«inductive» kBNeg :: []))).isNone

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

def testContRejected : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kCont :: KDecl.«inductive» kCCont :: []))).isNone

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

def testDRejected : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kD :: KDecl.«inductive» kBD :: []))).isNone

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

def testStampRejected : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kStamp :: KDecl.«inductive» kBStamp :: []))).isNone

/-- Counterexample 5: `PBox (A : Type) : Prop | mk : A → PBox A`, then `BPBox : Type | leaf : Nat → BPBox | node : PBox BPBox → BPBox`. -/
def kPBox : KInductive := {
  nlevels := 0, params := #[.sort lOne], indices := #[#[]], level := lZero,
  ctors := #[#[{ ordinary := #[{ type := .bvar 0, level := lOne }], recursive := #[], targetIndices := #[] }]],
  auxSorts := #[]
}

def kBPBox : KInductive := {
  nlevels := 0, params := #[], indices := #[#[]], level := lOne,
  ctors := #[#[
    { ordinary := #[{ type := .ind 2 0 #[] #[] #[], level := lOne }], recursive := #[], targetIndices := #[] },
    { ordinary := #[], recursive := #[{ target := .inr 0, tele := #[], indices := #[] }], targetIndices := #[] }
  ]],
  auxSorts := #[{
    containerPos := 9, sort := 0, nindices := 0, levels := #[], params := #[.ind 10 0 #[] #[] #[]],
    ctors := #[{ ctorNfields := 1, ctorNrecFields := 0, ihFieldPos := #[0], ihTarget := #[.inl 0], ihTele := #[#[]], ihIndices := #[#[]] }]
  }]
}

def testPBoxRejected : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kPBox :: KDecl.«inductive» kBPBox :: []))).isNone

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

def testSmallBigRejected : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kBig :: KDecl.«inductive» kSmall :: []))).isNone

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

def testBadRejected : Bool :=
  (baseEnv?.bind (checkDecl 200 · (.«inductive» kBad))).isNone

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

def testEvilRejected : Bool :=
  (baseEnv?.bind (checkDecls 200 · (KDecl.«inductive» kEvil :: KDecl.«inductive» kTEvil :: []))).isNone

/-- Stage 3 memoisation test: verifies that `convM` populates and hits `equalCache`
(including symmetrically and at opened lambda body roots, removable check #4), and that
`evalM` / `inferM` populate their caches on non-trivial terms. -/
def testMemoCache : Bool :=
  match baseEnv? with
  | none => false
  | some kE =>
    let natTy := KExpr.ind 2 0 #[] #[] #[]
    let natZero := KExpr.ctor 2 0 0 #[] #[] #[] #[]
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

def allSmokeTests : List (String × Bool) :=
  ("baseDecls", testBaseDecls) ::
  ("tree", testTree) ::
  ("vt", testVT) ::
  ("appBox", testAppBox) ::
  ("phantom", testPhantom) ::
  ("neg_rejected", testNegRejected) ::
  ("cont_rejected", testContRejected) ::
  ("d_rejected", testDRejected) ::
  ("stamp_rejected", testStampRejected) ::
  ("pbox_rejected", testPBoxRejected) ::
  ("smallBig_rejected", testSmallBigRejected) ::
  ("bad_rejected", testBadRejected) ::
  ("evil_rejected", testEvilRejected) ::
  ("memo_cache", testMemoCache) :: []

def allSmokeTestsPass : Bool := allSmokeTests.all Prod.snd

end Metalean.Checker.Value.Test
