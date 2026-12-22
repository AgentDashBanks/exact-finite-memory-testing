import SupportFast
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 3000000

def adjLag (θ : ℝ) (k i : ℕ) := residual θ (k+1) (↑(i+1:ℕ)) / ((k:ℝ)+1)^2
lemma reflected_loss (θ : ℝ) (n : ℕ) :
    trigLoss (2*π-θ) n = trigLoss θ n := by
  unfold trigLoss
  rw [show (n:ℝ)*(2*π-θ) = -((n:ℝ)*θ)+n*(2*π) by ring,cos_add_nat_mul_two_pi,cos_neg]

lemma reflected_total (θ : ℝ) (m : ℕ) : totalLag m (2*π-θ) = totalLag m θ :=
  sum_congr rfl fun i _ => reflected_loss θ (i+1)

lemma reflected_pre (θ : ℝ) (k m : ℕ) : pre (2*π-θ) (k+1) m = pre θ (k+1) m := by
  rw [pre_eq,pre_eq,reflected_total,←Nat.cast_succ,reflected_loss]

variable {θ : ℝ} {k : ℕ}
lemma all_prefix (hk : 11 ≤ k) (tp : 0 < θ) (hi : θ < 2*π) :
    (∀ m, m ≤ k → 0 ≤ pre θ (k+1) m) ∧
      ((k:ℝ)+1)^2 * (totalLag k θ)^2 ≤ pre θ (k+1) k * k * 1000 := by
  have half : ∀ t : ℝ, 0 < t → t ≤ π →
      (∀ m, m ≤ k → 0 ≤ pre t (k+1) m) ∧
      ((k:ℝ)+1)^2 * (totalLag k t)^2 ≤ pre t (k+1) k * k * 1000 := by
    intro t p u
    rcases le_total (((k:ℝ)+1)*t) (2*π) with l|l
    · exact ⟨fun _ => slow_prefix p l,slow_whole hk p l⟩
    exact ⟨fun _ => fast_prefix hk p u l,fast_whole hk p u l⟩
  rcases le_total θ π with b|b
  · exact half θ tp b
  simpa only [reflected_pre,reflected_total] using half (2*π-θ) (by linarith) (by linarith)

theorem uniform_margin (hk : 11 ≤ k) (tp : 0 < θ) (hi : θ < 2*π) (r : ℕ → ℝ)
    (dec : ∀ i, i < k → r (i+1) ≤ r i)
    (tail : 1/(20*(k:ℝ)) ≤ r k) :
    (totalLag k θ / (k:ℝ))^2/20000 ≤ ∑ i ∈ range k, r i*adjLag θ k i := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨ini,tot⟩ := all_prefix hk tp hi
  refine weighted_margin _ _ _ _ _ kp dec ?_ tail ?_
  · intro m hm
    unfold adjLag
    rw [←sum_div]
    exact div_nonneg (ini m hm) (sq_nonneg _)
  · unfold adjLag
    rw [←sum_div]
    change _ ≤ pre θ (k+1) k / ((k:ℝ)+1)^2
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left tot kp.le]
end SharpT.Frontier.Nine.Ordering.Support
