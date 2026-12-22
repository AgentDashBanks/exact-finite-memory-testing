import ShiftFinish
import ShiftFour
import ShiftDiscount
import ShiftCap
import RelaxSmalls
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}

def LocalTest (x : ℝ) (k : ℕ) : Prop :=
  ∃ d, Four x k d ∧
    ((11 ≤ k ∧ Order x k) ∨
      ∃ h, Conditions x k d h ∧ PositiveOn 0 1 (marginPoly x k (scaled k x h)))

theorem local_pass (hk : 4 ≤ k) (kh : k ≤ 59) (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (test : LocalTest x k) : FiniteTests x k := by
  obtain ⟨m,c,w⟩ := test
  have co := four_costs hk l c
  rcases w with ⟨a,r⟩ | ⟨h,e,f⟩
  · exact fixed_weights hk kh l u ⟨⟨m,co⟩,Or.inl ⟨a,spectrum a l u r⟩⟩
  exact variable_test (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) l) (by omega) e co f

theorem global_pass
    (pairs : ∀ n : ℕ, 1280 ≤ n → n ≤ 1920 → Relax.Pair.Solved n)
    (triples : ∀ n : ℕ, 2592 ≤ n → n ≤ 3456 → Relax.Triple.Solved n)
    (tests : ∀ k : ℕ, 4 ≤ k → k ≤ 59 → ∀ x : ℝ, k < x → x < (k:ℝ)+1 → LocalTest x k)
    {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  obtain ⟨_,a⟩ := Relax.assemble2 pairs
  obtain ⟨_,b⟩ := Relax.assemble3 triples
  apply Middle.complete_of_graphs (SecondPath.checked a Relax.Pair.bends)
    (Route.checked b Relax.Triple.bends) _ hp hp1
  intro k l u x lo hi
  exact local_pass l (by omega) lo.le hi.le (tests k l (by omega) x lo hi)

#print axioms local_pass
#print axioms global_pass
#check global_pass
end SharpT.Frontier.Nine.Ordering.Support.Shift
