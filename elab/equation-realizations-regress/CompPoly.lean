module
public import CompPoly.Data.Option.Lemmas
@[expose] public section
namespace EquationContextFixture
def ignoreSync (n : Nat) (h : 0 < n) : ignoreProof n h = n + 1 := ignoreProof.eq_1 n h
def readSync (a : List Nat) (i : USize) (h : i.toNat < a.length) : readIndex a i h = a.getD i.toNat 0 := readIndex.eq_1 a i h
def chooseNone : choose none = 0 := choose.eq_1
def chooseSome (n : Nat) : choose (some n) = n + 1 := choose.eq_2 n
end EquationContextFixture
