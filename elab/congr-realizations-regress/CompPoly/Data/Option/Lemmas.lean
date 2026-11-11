module
public import Mathlib.Data.Nat.Basic
namespace CongrContextFixture
@[expose] public def exposed (n : Nat) (_h : 0 < n) : Nat := n
public def exposed_sync (n : Nat) (h : 0 < n) : exposed (0 + n) (by simpa only [Nat.zero_add] using h) = exposed n h := by
  simp only [Nat.zero_add]
@[expose] public def asyncParent (n : Nat) (_h : 0 < n) : Nat := n
public theorem exposed_async (n : Nat) (h : 0 < n) : asyncParent (0 + n) (by simpa only [Nat.zero_add] using h) = asyncParent n h := by
  simp only [Nat.zero_add]
private def hidden (n : Nat) (_h : 0 < n) : Nat := n
private theorem hidden_async (n : Nat) (h : 0 < n) : hidden (0 + n) (by simpa only [Nat.zero_add] using h) = hidden n h := by
  simp only [Nat.zero_add]
public def axiomParent (n : Nat) (_h : 0 < n) : Nat := n
public theorem axiom_async (n : Nat) (h : 0 < n) : axiomParent (0 + n) (by simpa only [Nat.zero_add] using h) = axiomParent n h := by
  simp only [Nat.zero_add]
private structure Packet (n : Nat) where
  val : Nat
  bounded : val < n
private theorem packet_async (n x : Nat) (h : x < n) :
    @Packet.mk n (0 + x) (by simpa only [Nat.zero_add] using h) = @Packet.mk n x h := by
  simp only [Nat.zero_add]
end CongrContextFixture
