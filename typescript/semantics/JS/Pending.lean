import JS.Number
import JS.String

-- Local stand-ins for the interfaces of the Number and String modules under construction.
namespace JS.Number
opaque nan : Number
opaque posInf : Number
opaque negInf : Number
opaque posZero : Number
opaque negZero : Number
opaque isNaN : Number → Bool
opaque isFinite : Number → Bool
opaque isZero : Number → Bool
opaque isNegative : Number → Bool
opaque toRat? : Number → Option Rat
opaque ofRat : Rat → Number
opaque ofNat : Nat → Number
opaque ofInt : Int → Number
opaque neg : Number → Number
opaque add : Number → Number → Number
opaque sub : Number → Number → Number
opaque mul : Number → Number → Number
opaque div : Number → Number → Number
opaque rem : Number → Number → Number
opaque exponentiate : Number → Number → Option Number
opaque lessThan : Number → Number → Option Bool
opaque equal : Number → Number → Bool
opaque sameValue : Number → Number → Bool
opaque sameValueZero : Number → Number → Bool
opaque toInt32 : Number → Number
opaque toUint32 : Number → Number
opaque toUint32Nat : Number → Nat
opaque bitwiseAND : Number → Number → Number
opaque bitwiseOR : Number → Number → Number
opaque bitwiseXOR : Number → Number → Number
opaque bitwiseNOT : Number → Number
opaque leftShift : Number → Number → Number
opaque signedRightShift : Number → Number → Number
opaque unsignedRightShift : Number → Number → Number
opaque trunc : Number → Number
opaque floor : Number → Number
opaque toJSString : Number → JSString
opaque stringToNumber : JSString → Number
end JS.Number

namespace JS.JSString
opaque ofString : String → JSString
opaque toString : JSString → String
opaque length : JSString → Nat
opaque append : JSString → JSString → JSString
instance : Append JSString := ⟨append⟩
opaque codeUnitAt? : JSString → Nat → Option UInt16
opaque substring : JSString → Nat → Nat → JSString
opaque lessThan : JSString → JSString → Bool
opaque isArrayIndex? : JSString → Option Nat
opaque ofNat : Nat → JSString
end JS.JSString
