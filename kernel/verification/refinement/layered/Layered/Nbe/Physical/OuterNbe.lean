import Layered.Nbe.Physical.InitEngine

/-!
# Outer `nbe.rs` Entry Points Above `Proof.Core`

Specifications of the `nbe.rs` functions outside the `Proof.Core` fixed point that `check.rs`
and the worker store lifecycle call:
- `Derives.with_context`: a derivation does not depend on the frame's context number, so an
  independent judgment cached under one local table replays under the empty table.
- `store_clear_inv`, `store_release_values_inv`: `Store::clear` and `Store::release_values`
  re-establish `StoreInv` over the initial ghost, keeping `signatures`, `native` and
  `generation`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
  Leap.Refinement.Levels Leap.Refinement.Terms

namespace Layered.Nbe.Physical

/-! ### 1. Context Irrelevance of `Derives` -/

/-- `Derives` never reads `Δ.context`: every derivation transports to any context number. -/
theorem Derives.with_context {W : World} {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    ∀ c : Nat, Derives W { Δ with context := c } f := by
  induction h with
  | bound h1 h2 => intro c; exact .bound h1 h2
  | free h1 h2 => intro c; exact .free h1 h2
  | sort h1 h2 h3 => intro c; exact .sort h1 h2 h3
  | const h1 h2 h3 h4 => intro c; exact .const h1 h2 h3 h4
  | nat h1 => intro c; exact .nat h1
  | str h1 => intro c; exact .str h1
  | lam h1 h2 h3 => intro c; exact .lam h1 h2 h3
  | pi h1 h2 h3 => intro c; exact .pi h1 h2 h3
  | app h1 _ _ _ ih1 ih2 ih3 => intro c; exact .app h1 (ih1 c) (ih2 c) (ih3 c)
  | letE h1 _ _ ih1 ih2 => intro c; exact .letE h1 (ih1 c) (ih2 c)
  | proj h1 _ _ ih1 ih2 => intro c; exact .proj h1 (ih1 c) (ih2 c)
  | beta _ ih => intro c; exact .beta (ih c)
  | succLit h1 => intro c; exact .succLit h1
  | neutralApp h1 => intro c; exact .neutralApp h1
  | applySpineNil => intro c; exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => intro c; exact .applySpineCons (ih1 c) (ih2 c)
  | ctorProjNever h1 h2 h3 h4 h5 => intro c; exact .ctorProjNever h1 h2 h3 h4 h5
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 => intro c; exact .ctorProjChecked h1 h2 h3 h4 (ih1 c) (ih2 c)
  | neutralProj h1 => intro c; exact .neutralProj h1
  | strProj _ _ _ ih1 ih2 ih3 => intro c; exact .strProj (ih1 c) (ih2 c) (ih3 c)
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    intro c; exact .strNil h1 h2 h3 h4 h5 h6 h7 (ih1 c) (fun hc => ih2 hc c)
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro c; exact .strCons (ih1 c) h2 h3 h4 h5 h6 h7 (ih2 c) (ih3 c) (ih4 c) (ih5 c) (fun hc => ih6 hc c)
  | strCtor h1 _ h3 h4 _ ih1 ih2 => intro c; exact .strCtor h1 (ih1 c) h3 h4 (ih2 c)
  | stringIO h1 h2 => intro c; exact .stringIO h1 h2
  | stringFullSchema h1 h2 h3 => intro c; exact .stringFullSchema h1 h2 h3
  | stringFull h1 h2 h3 h4 h5 h6 _ h8 h9 _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .stringFull h1 h2 h3 h4 h5 h6 (ih1 c) h8 h9 (ih2 c) (ih3 c) (fun hd => ih4 hd c) (fun hd => ih5 hd c)
  | asNatLit _ ih => intro c; exact .asNatLit (ih c)
  | asNatZero _ h2 ih => intro c; exact .asNatZero (ih c) h2
  | asNatSucc _ h2 _ ih1 ih2 => intro c; exact .asNatSucc (ih1 c) h2 (ih2 c)
  | whnfRefl => intro c; exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => intro c; exact .whnfStep (ih1 c) (ih2 c)
  | stepLocal _ _ h3 ih1 ih2 => intro c; exact .stepLocal (ih1 c) (ih2 c) h3
  | stepProj _ _ _ ih1 ih2 ih3 => intro c; exact .stepProj (ih1 c) (ih2 c) (ih3 c)
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 => intro c; exact .stepNative h1 h2 h3 (ih1 c) (ih2 c) h6
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 => intro c; exact .stepDelta h1 h2 h3 h4 h5 (ih1 c) (ih2 c)
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .stepIota h1 h2 h3 h4 (ih1 c) (ih2 c) (ih3 c) (ih4 c) h9 h10 h11 h12 h13 (ih5 c) h15 (ih6 c) (ih7 c)
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro c; exact .stepQuot h1 h2 h3 (ih1 c) (ih2 c) h6 (ih3 c) (ih4 c) h9
  | iotaPlain => intro c; exact .iotaPlain
  | iotaKLike _ ih => intro c; exact .iotaKLike (ih c)
  | etaSame => intro c; exact .etaSame
  | etaExpand h1 _ ih => intro c; exact .etaExpand h1 (ih c)
  | litSame => intro c; exact .litSame
  | litNat h1 => intro c; exact .litNat h1
  | litStr _ _ ih1 ih2 => intro c; exact .litStr (ih1 c) (ih2 c)
  | checkK => intro c; exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .checkPositive (ih1 c) (ih2 c) (ih3 c) h4 h5 h6 h7 (ih4 c) h9 (ih5 c)
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .checkFamily (ih1 c) (ih2 c) (ih3 c) (ih4 c) (ih5 c)
  | quotPositive h1 h2 h3 _ ih => intro c; exact .quotPositive h1 h2 h3 (ih c)
  | quotFamily _ _ _ ih1 ih2 ih3 => intro c; exact .quotFamily (ih1 c) (ih2 c) (ih3 c)
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro c; exact .kCtor (ih1 c) (ih2 c) h3 h4 h5 h6 h7 h8 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c)
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .structEta h1 h2 (ih1 c) (ih2 c) (ih3 c) h6 h7 h8 h9 h10 h11 h12 h13 (ih4 c) (ih5 c)
  | etaNotProp _ ih => intro c; exact .etaNotProp (ih c)
  | etaProofOnly _ _ ih1 ih2 => intro c; exact .etaProofOnly (ih1 c) (ih2 c)
  | etaFieldsDone => intro c; exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => intro c; exact .etaFieldsNext h1 (ih1 c) (ih2 c) (ih3 c)
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 => intro c; exact .proofOnly h1 h2 h3 h4 (ih1 c) (ih2 c) (ih3 c)
  | fieldsEnd _ h2 ih => intro c; exact .fieldsEnd (ih c) h2
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .fieldsStep (ih1 c) h2 (ih2 c) (ih3 c) h5 h6 (ih4 c) (ih5 c)
  | instManyNil => intro c; exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 => intro c; exact .instManyCons (ih1 c) h2 (ih2 c) (ih3 c)
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 => intro c; exact .majorPremise (ih1 c) (ih2 c) (ih3 c) h4 (ih4 c)
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => intro c; exact .sameFamily (ih1 c) (ih2 c) h3 (ih3 c)
  | convArgsNil => intro c; exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro c; exact .convArgsCons (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | convRefl => intro c; exact .convRefl
  | convCong _ ih => intro c; exact .convCong (ih c)
  | convStepL _ _ _ ih1 ih2 ih3 => intro c; exact .convStepL (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convStepR _ _ _ ih1 ih2 ih3 => intro c; exact .convStepR (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convWhnfL _ _ _ ih1 ih2 ih3 => intro c; exact .convWhnfL (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convWhnfR _ _ _ ih1 ih2 ih3 => intro c; exact .convWhnfR (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro c; exact .convLam (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) (ih7 c) (fun hd => ih8 hd c) (fun hd => ih9 hd c)
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .convLamNested (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) h11 h12 (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .bodiesTyped (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c)
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .convPi h1 h2 (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h7 h8 h9 h10
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .convPiUnused h1 h2 h3 h4 (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c)
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | convNeutral h1 _ ih => intro c; exact .convNeutral h1 (ih c)
  | convProj _ _ _ ih1 ih2 ih3 =>
    intro c; exact .convProj (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | convStrEq h1 h2 => intro c; exact .convStrEq h1 h2
  | convNatZero h1 h2 => intro c; exact .convNatZero h1 h2
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    intro c; exact .convNatPred h1 h2 (fun hd => ih1 hd c) (fun hd => ih2 hd c)
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .convProof h1 h2 (ih1 c) (ih2 c) (ih3 c) (fun hd => ih4 hd c) (fun hd => ih5 hd c)
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro c; exact .convEta (ih1 c) (ih2 c) h3 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c)
      h8 h9 h10 h11 h12 (ih7 c) (ih8 c) (ih9 c) (ih10 c)
      (fun hd => ih11 hd c) (fun hd => ih12 hd c) (fun hd => ih13 hd c) (fun hd => ih14 hd c)
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro c; exact .convEtaR (ih1 c) (ih2 c) h3 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c)
      h8 h9 h10 h11 h12 (ih7 c) (ih8 c) (ih9 c) (ih10 c)
      (fun hd => ih11 hd c) (fun hd => ih12 hd c) (fun hd => ih13 hd c) (fun hd => ih14 hd c)
  | convNatL h1 _ ih => intro c; exact .convNatL h1 (ih c)
  | convNatR h1 _ ih => intro c; exact .convNatR h1 (ih c)
  | convStrL _ _ _ ih1 ih2 ih3 => intro c; exact .convStrL (ih1 c) (ih2 c) (ih3 c)
  | convStrR _ _ _ ih1 ih2 ih3 => intro c; exact .convStrR (ih1 c) (ih2 c) (ih3 c)
  | convStructEta _ ih => intro c; exact .convStructEta (ih c)
  | convStructEtaR _ ih => intro c; exact .convStructEtaR (ih c)
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .convUnit h1 h2 (ih1 c) (ih2 c) h5 h6 h7 h8 h9 h10 h11 (ih3 c) (fun hd => ih4 hd c) (fun hd => ih5 hd c)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .etaConv h1 h2 h3 h4 h5 (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) (ih5 c)
  | etaConvFieldsNil => intro c; exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .etaConvFieldsCons (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c) (ih4 c)
  | spinesNil => intro c; exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 => intro c; exact .spinesApp (ih1 c) (fun hd => ih2 hd c) (fun hd => ih3 hd c)
  | spinesProof _ h2 _ ih1 ih2 => intro c; exact .spinesProof (ih1 c) h2 (ih2 c)
  | spinesAbsent _ h2 h3 ih => intro c; exact .spinesAbsent (ih c) h2 h3
  | sigArg h1 _ _ ih1 ih2 => intro c; exact .sigArg h1 (ih1 c) (ih2 c)
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 => intro c; exact .teleHere (ih1 c) h2 (ih2 c) (ih3 c) h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .teleNext h1 (ih1 c) h3 (ih2 c) h5 h6 (ih3 c) (ih4 c)
  | congRefl => intro c; exact .congRefl
  | congClosure h1 => intro c; exact .congClosure h1
  | congConv _ _ ih1 ih2 => intro c; exact .congConv (fun hd => ih1 hd c) (fun hd => ih2 hd c)
  | congOfBody _ ih => intro c; exact .congOfBody (ih c)
  | congNeutral h1 _ ih => intro c; exact .congNeutral h1 (ih c)
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .congPi (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | congArgsNil => intro c; exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => intro c; exact .congArgsCons (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | congBodyRefl => intro c; exact .congBodyRefl
  | congBodyClosure h1 => intro c; exact .congBodyClosure h1
  | congBodyNeutral h1 _ ih => intro c; exact .congBodyNeutral h1 (ih c)
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    intro c; exact .congBodyProj (fun hd => ih1 hd c) (fun hd => ih2 hd c) (ih3 c)
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .congBodyLam (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c) h5 h6 h7 h8
      (ih5 c) (ih6 c) (fun hd => ih7 hd c) (fun hd => ih8 hd c)
  | congBodyPi _ ih => intro c; exact .congBodyPi (ih c)
  | domLam _ ih => intro c; exact .domLam (ih c)
  | domPi _ ih => intro c; exact .domPi (ih c)
  | domLamType => intro c; exact .domLamType
  | constType h1 h2 h3 _ ih => intro c; exact .constType h1 h2 h3 (ih c)
  | headRigid => intro c; exact .headRigid
  | headLoc => intro c; exact .headLoc
  | headConst h1 h2 h3 _ ih => intro c; exact .headConst h1 h2 h3 (ih c)
  | headProj _ _ ih1 ih2 => intro c; exact .headProj (ih1 c) (ih2 c)
  | inferBound h1 h2 _ ih => intro c; exact .inferBound h1 h2 (ih c)
  | inferFree h1 h2 => intro c; exact .inferFree h1 h2
  | inferSort h1 h2 h3 => intro c; exact .inferSort h1 h2 h3
  | inferConst h1 h2 h3 h4 h5 _ ih => intro c; exact .inferConst h1 h2 h3 h4 h5 (ih c)
  | inferNat h1 h2 h3 => intro c; exact .inferNat h1 h2 h3
  | inferStr h1 _ ih => intro c; exact .inferStr h1 (ih c)
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 => intro c; exact .appIOUses h1 (ih1 c) (ih2 c) h4 (ih3 c) (ih4 c)
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 => intro c; exact .appIOAvoids h1 (ih1 c) (ih2 c) h4 h5 (ih3 c)
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .appFullUses h1 (ih1 c) (ih2 c) h4 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) (ih7 c) (ih8 c)
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .appFullAvoids h1 (ih1 c) (ih2 c) h4 (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) h9 (ih7 c)
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .appFullLamClosed h1 h2 (ih1 c) (ih2 c) (ih3 c) h6 h7 (ih4 c) (ih5 c) (fun hd => ih6 hd c) (fun hd => ih7 hd c) h12
  | inferAgree h1 h2 _ ih => intro c; exact .inferAgree h1 h2 (ih c)
  | lamIO h1 _ h3 h4 ih => intro c; exact .lamIO h1 (ih c) h3 h4
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    intro c; exact .lamFull h1 (ih1 c) (ih2 c) (ih3 c) h5 h6 (ih4 c) h8 h9
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .inferPi h1 (ih1 c) (ih2 c) (ih3 c) h5 h6 (ih4 c) (ih5 c)
  | letIO h1 _ _ ih1 ih2 => intro c; exact .letIO h1 (ih1 c) (ih2 c)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .letFull h1 (ih1 c) (ih2 c) (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) (ih7 c) (ih8 c)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => intro c; exact .inferProj h1 (ih1 c) (ih2 c) (ih3 c)
  | ioOfFull _ ih => intro c; exact .ioOfFull (ih c)
  | vSortIO => intro c; exact .vSortIO
  | vSortFull h1 => intro c; exact .vSortFull h1
  | vNat h1 h2 => intro c; exact .vNat h1 h2
  | vStr _ ih => intro c; exact .vStr (ih c)
  | vLamIO _ ih => intro c; exact .vLamIO (ih c)
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 => intro c; exact .vLamFull (ih1 c) (ih2 c) (ih3 c) h4 h5 (ih4 c)
  | vPiIO h1 _ ih => intro c; exact .vPiIO h1 (ih c)
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 => intro c; exact .vPiFull (ih1 c) (ih2 c) (ih3 c) h4 h5 (ih4 c) (ih5 c)
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 => intro c; exact .vLamTypeFull (ih1 c) (ih2 c) h3 h4 (ih3 c) (ih4 c) (ih5 c)
  | vNeutral _ _ ih1 ih2 => intro c; exact .vNeutral (ih1 c) (ih2 c)
  | vtypeVariant h1 _ ih => intro c; exact .vtypeVariant h1 (ih c)
  | vtypeIOOfFull _ ih => intro c; exact .vtypeIOOfFull (ih c)
  | spineNil => intro c; exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 => intro c; exact .spineAppIO (ih1 c) h2 (ih2 c) (ih3 c)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .spineAppFull (ih1 c) h2 (ih2 c) (ih3 c) (fun hd => ih4 hd c) (fun hd => ih5 hd c) (ih6 c) (ih7 c)
  | instPi _ ih => intro c; exact .instPi (ih c)
  | instLamType _ ih => intro c; exact .instLamType (ih c)
  | levelSort _ ih => intro c; exact .levelSort (ih c)
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro c; exact .levelPi (ih1 c) h2 (ih2 c) (ih3 c) h5 h6 (ih4 c) (ih5 c)
  | levelNeutral _ _ _ ih1 ih2 ih3 => intro c; exact .levelNeutral (ih1 c) (ih2 c) (ih3 c)
  | propSort _ ih => intro c; exact .propSort (ih c)
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 => intro c; exact .propPi (ih1 c) h2 (ih2 c) h4 h5 (ih3 c) (ih4 c)
  | propYes _ _ _ h4 ih1 ih2 ih3 => intro c; exact .propYes (ih1 c) (ih2 c) (ih3 c) h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => intro c; exact .propNo (ih1 c) (ih2 c) (ih3 c) h4
  | propGuardSkip => intro c; exact .propGuardSkip
  | propGuardCheck _ ih => intro c; exact .propGuardCheck (ih c)
  | projPropIO => intro c; exact .projPropIO
  | projPropDeclared h1 => intro c; exact .projPropDeclared h1
  | projPropCheck h1 _ ih => intro c; exact .projPropCheck h1 (ih c)
  | projType _ h2 h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro c; exact .projType (ih1 c) h2 h3 h4 h5 (ih2 c) (ih3 c) (ih4 c) (ih5 c) (ih6 c) h11 (ih7 c) (ih8 c)
  | projFieldsDone => intro c; exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro c; exact .projFieldsUses h1 (ih1 c) h3 (fun hp => ih2 hp c) (fun hp => ih3 hp c) (ih4 c) (ih5 c) (ih6 c)
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 => intro c; exact .projFieldsAvoids h1 (ih1 c) h3 h4 (ih2 c) (ih3 c)
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro c; exact .checkValueBase (ih1 c) (ih2 c) (fun hd => ih3 hd c) (fun hd => ih4 hd c)
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 => intro c; exact .checkValueLamSame h1 h2 (ih1 c) h4 h5 (ih2 c)
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro c; exact .checkValueLamDiff h1 h2 h3 (ih1 c) (ih2 c) (ih3 c) (ih4 c) (fun hd => ih5 hd c) (fun hd => ih6 hd c) h10 h11 (ih7 c)

/-- An independent judgment cached under a local table that is empty at some context replays
under the empty local table. -/
theorem Evidence.independent_reset {W : World} {T : LocalTable} {f : Form} {c0 : Nat}
    (hT : ∀ i, T c0 i = none) (h : Evidence W T .independent f) :
    Evidence W (fun _ _ => none) .independent f := by
  intro Δ hcur _
  have h0 := h { Δ with context := c0 } (fun i => (hcur i).trans (hT i).symm) trivial
  exact Derives.with_context h0 Δ.context

/-! ### 2. Store Lifecycle: `Store::clear` and `Store::release_values` -/

private theorem store_clear_levels {s s' : nbe.Store} (h : nbe.Store.clear s = ok s') :
    LevelArenaWF s'.u.levels := by
  unfold nbe.Store.clear at h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  iterate 58 obtain ⟨_, _, h⟩ := bind_eq_ok h
  rcases s.last_scope with ⟨_, _, _, _⟩
  dsimp only at h
  unfold nbe.Store.init at h
  simp only [nbe.Slot.new, lift, bind_ok] at h
  iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact universes_default_wf hu

private theorem signaturesOK_reset {W : World} {G : Ghost} {s : nbe.Store} {env : env.Environment}
    {s' : nbe.Store} (hinv : StoreInv W G s env) (hsig : s'.signatures = s.signatures) :
    SignaturesOK W Ghost.init ⟨s', env⟩ := by
  intro n sig hm
  change (n, sig) ∈ s'.signatures.contents.entries at hm
  rw [hsig] at hm
  obtain ⟨hp, ha⟩ := hinv.signatures n sig hm
  exact ⟨fun i hi hb => Evidence.independent_reset
    (fun j => hinv.localsContextBound (s.context.val + 1) j (Nat.lt_succ_self _)) (hp i hi hb), ha⟩

private theorem nativeOK_transfer {W : World} {G : Ghost} {s : nbe.Store} {env : env.Environment}
    {s' : nbe.Store} (hinv : StoreInv W G s env) (hnat : s'.native = s.native) :
    NativeOK W ⟨s', env⟩ := by
  intro n yes hm
  change (n, yes) ∈ s'.native.contents.entries at hm
  rw [hnat] at hm
  exact hinv.native n yes hm

/-- `Store::clear` (`nbe.rs:516-634`) re-establishes `StoreInv` over the initial ghost at context
`0`, keeping `signatures`, `native` and `generation`. -/
theorem store_clear_inv {W : World} {G : Ghost} {s s' : nbe.Store} {env : env.Environment}
    (hinv : StoreInv W G s env) (h : nbe.Store.clear s = ok s') :
    StoreInv W Ghost.init s' env ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  obtain ⟨hpost, hsig, hnat, hgen⟩ := store_clear_spec hinv.clearable h
  exact ⟨storeInv_of_post_init hpost (store_clear_levels h) (nativeOK_transfer hinv hnat)
    (signaturesOK_reset hinv hsig), hpost.empty.context, hsig, hnat, hgen⟩

/-- `Store::release_values` (`nbe.rs:639-646`) replaces the store by a default one carrying over
`signatures`, `native` and `generation`, and re-establishes `StoreInv` over the initial ghost. -/
theorem store_release_values_inv {W : World} {G : Ghost} {s s' : nbe.Store}
    {env : env.Environment}
    (hinv : StoreInv W G s env) (h : nbe.Store.release_values s = ok s') :
    StoreInv W Ghost.init s' env ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  unfold nbe.Store.release_values core.mem.take at h
  obtain ⟨⟨hm, _⟩, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  obtain ⟨⟨hm1, _⟩, hhm1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, hhm1⟩ := bind_eq_ok hhm1
  cases Result.ok_injective hhm1
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hpost, _, _, _⟩ := store_default_spec hs1
  have hpost' :
      StorePostInit { s1 with native := s.native, signatures := s.signatures, generation := s.generation } := by
    cases hpost with
    | mk hcl hemp hvals hspines hsa henvs hfv hlists hnats hsubsts hlocals hlids =>
      exact ⟨by cases hcl; constructor <;> assumption,
        by cases hemp; constructor <;> assumption,
        hvals, hspines, hsa, henvs, hfv, hlists, hnats, hsubsts, hlocals, hlids⟩
  have hlv : LevelArenaWF s1.u.levels := store_default_levels hs1
  exact ⟨storeInv_of_post_init hpost' hlv (nativeOK_transfer hinv rfl)
    (signaturesOK_reset hinv rfl), hpost.empty.context, rfl, rfl, rfl⟩

#print axioms Derives.with_context
#print axioms store_clear_inv
#print axioms store_release_values_inv

end Layered.Nbe.Physical
