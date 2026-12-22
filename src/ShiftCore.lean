import ShiftRaw
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
set_option maxHeartbeats 100000000
def Hit (k j : Nat) := ∃ v, good k j (5*k) v = true
def Span (k a b : Nat) := ∀ j, a ≤ j → j ≤ b → Hit k j
theorem solo {k j : Nat} (a : Hit k j) : Span k j j := by
  intro i u v
  rwa [Nat.le_antisymm v u]
theorem join {k l m h : Nat} (a : Span k l m) (b : Span k (m+1) h) : Span k l h := by
  intro i u v
  by_cases e : i ≤ m
  · exact a i u e
  exact b i (by omega) v
end SharpT.Frontier.Nine.Ordering.Support.Shift
