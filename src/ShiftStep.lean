import ShiftRaw
import SupportRows
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
def est (k j v b i : ℕ) : ℝ :=
  (plus k j v b i : ℝ) - subtr k v (b+i)
def inc (v b : ℕ) : ℝ := (S v (b+1) : ℝ) - S v b

lemma head {k j b v : ℕ} (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (p : 0 < x) (e : test k j v b = true) : inc v b ≤ est k j v b 0 / x := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at e
  have a : (subtr k v b:ℝ)+k*(S v (b+1):ℝ) ≤ plus k j v b 0 + (k:ℝ)*S v b :=
    by exact_mod_cast e.1
  have z : (subtr k v b:ℝ)+((k:ℝ)+1)*S v (b+1) ≤ plus k j v b 0 + ((k:ℝ)+1)*S v b :=
    by exact_mod_cast e.2
  rw [le_div_iff₀ p]
  have left : inc v b*(k:ℝ) ≤ est k j v b 0 := by
    unfold inc est;simp only [Nat.add_zero]; linarith only [a]
  have right : inc v b*((k:ℝ)+1) ≤ est k j v b 0 := by
    unfold inc est;simp only [Nat.add_zero]; linarith only [z]
  rcases le_total 0 (inc v b) with hp|hn
  · exact (mul_le_mul_of_nonneg_left u hp).trans right
  exact (mul_le_mul_of_nonpos_left l hn).trans left

lemma next (i : ℕ) : est k j v (b+1) i = est k j v b (i+1) + inc v b := by
  have e : b+1+i = b+(i+1) := by omega
  simp only [est,plus,inc,e,Nat.cast_add]
  ring

lemma last (hj : j ≤ k) : est k j v (b+1) k ≤ min 0 (inc v b) := by
  have h : ¬ b+1+k ≤ k := by omega
  have n : b+1+k ≠ j := by omega
  simp only [est,plus,subtr,inc,if_neg n,if_neg h,Nat.add_zero,
    show b+1+k-(k+1)=b by omega,show b+1+k-k=b+1 by omega,Nat.cast_max]
  apply le_min
  · linarith only [le_max_right (S v b : ℝ) (S v (b+1) : ℝ)]
  linarith only [le_max_left (S v b : ℝ) (S v (b+1) : ℝ)]

def Encloses (k j v b : ℕ) (r : ℕ → ℝ) : Prop :=
  (∀ i, i ≤ k → est k j v b i ≤ (Q k:ℝ)*r i) ∧ 0 ≤ r (k+1)

lemma propagate {r : ℕ → ℝ} (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (p : 0 < x) (hj : j ≤ k) (e : test k j v b = true) (s : Encloses k j v b r) :
    Encloses k j v (b+1) (advance x k r) := by
  have w := (head l u p e).trans (div_le_div_of_nonneg_right (s.1 0 (by omega)) p.le)
  rw [mul_div_assoc] at w
  refine ⟨?_,by simp [advance]⟩
  intro i hi
  rw [advance,if_pos (show i < k+1 by omega),mul_add]
  by_cases a : i < k
  · rw [if_pos a,next]
    exact add_le_add (s.1 (i+1) a) w
  have ie : i = k := by omega
  subst i
  rw [if_neg (lt_irrefl k)]
  have m := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Q k)) s.2
  apply (last hj).trans
  apply le_add_of_nonneg_of_le m
  rcases min_choice 0 (r 0 / x) with h|h
  · rw [h,mul_zero]
    exact min_le_left _ _
  rw [h]
  exact (min_le_right _ _).trans w

end SharpT.Frontier.Nine.Ordering.Support.Shift
