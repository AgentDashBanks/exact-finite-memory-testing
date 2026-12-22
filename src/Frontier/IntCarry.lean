import Frontier.IntAge
import Frontier.IntJensen
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {loss : ℕ → ℝ} {w : Word}
def carry (m : ℕ) (P B : ℝ) (loss : ℕ → ℝ) (w : Word) (n : ℕ) :=
  ∑ r ∈ range n, age m P B loss (w (r+1)) (n-1-r)
def rate (m : ℕ) (P B : ℝ) (loss : ℕ → ℝ) (s : ℕ) :=
  if s=m then -B/2 else if m+1<s then P else -loss s
def fine (m t : ℕ) (B : ℝ) := if t<m then B else 0

lemma carry_past (j n : ℕ) (m : ℕ) (P B : ℝ) (loss : ℕ → ℝ) (w : Word) :
    carry m P B loss w (n-j) = ∑ r ∈ range n,
      if j<n-r then age m P B loss (w (r+1)) (n-r-1-j) else 0 := by
  unfold carry
  rw [←sum_subset (s₁:=range (n-j)) (range_mono (Nat.sub_le n j)) (by
    intro i _ h;rw [if_neg (by simp at h;omega : ¬j<n-i)])]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [if_pos (by omega : j<n-i),show n-j-1-i=n-i-1-j by omega]

lemma carry_step (hm : 4≤m) (th : t≤m+2) (bp : 0≤B) (pp : 0≤P)
    (ln : ∀ s, 0≤loss s) (w : Word) (n : ℕ) :
    t * (carry m P B loss w (n+1) - age m P B loss (w (n+1)) 0 - fine m t B) ≤
      ∑ j ∈ range t, carry m P B loss w (n-j) := by
  simp_rw [carry_past _ n m P B loss w]
  rw [sum_comm]
  have a := sum_le_sum (s:=range n) (fun i hi => age_step hm
    (show 0<n-i by have := mem_range.mp hi;omega) th bp pp ln (w (i+1)))
  rw [sum_sub_distrib,←mul_sum,←mul_sum] at a
  apply le_trans _ a
  have c : (∑ i ∈ range n,cut m t (n-i)) ≤ if t<m then (t:ℝ) else 0 := by
    have e (i : ℕ) (hi : i ∈ range n) : cut m t (n-i) = cut m t (n-1-i+1) := by
      have := mem_range.mp hi
      rw [show n-1-i+1=n-i by omega]
    rw [sum_congr rfl e,sum_range_reflect (fun i => cut m t (i+1)) n]
    by_cases h : t<m
    · rw [if_pos h]
      apply le_trans (b:=∑ i ∈ range (max n t), cut m t (i+1))
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) (fun i _ _ => by unfold cut;split <;> norm_num)
      rw [←sum_subset (s₁:=range t) (range_mono (le_max_right _ _)) (by
        intro i _ l; simp at l;unfold cut;rw [if_neg (by omega : ¬(t<m ∧ i+1≤t))])]
      simpa using (sum_le_sum (s:=range t) (f:=fun i => cut m t (i+1)) (g:=fun i => (1:ℝ))
        (fun i _ => by dsimp only;unfold cut;split <;> norm_num))
    simp [cut,h]
  unfold carry
  rw [sum_range_succ, Nat.add_sub_cancel,tsub_self,add_sub_cancel_right]
  have v := mul_le_mul_of_nonneg_left c bp
  unfold fine; split_ifs at v ⊢ <;> linarith only [v]

end SharpT.Frontier.Integers
