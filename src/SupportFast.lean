import SupportPrefix
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 3000000

variable {θ : ℝ} {k m : ℕ}
lemma fast_lag (tp : 0 < θ) (hi : θ ≤ π) {a : ℝ}
    (ha : π ≤ a*θ) (m : ℕ) :
    (m:ℝ)+1/2 - a/2 ≤ totalLag m θ := by
  have sp := sin_pos_of_pos_of_lt_pi (half_pos tp) (show θ/2 < π by linarith)
  have ap := pos_of_mul_pos_left (lt_of_lt_of_le pi_pos ha) tp.le
  have c : 1 ≤ a*sin (θ/2) := by
    apply le_of_mul_le_mul_left _ pi_pos
    linarith only [ha,mul_le_mul_of_nonneg_left (sin_line (half_pos tp).le
      (show θ/2 ≤ π/2 by linarith)) ap.le]
  apply le_of_mul_le_mul_left _ sp
  linarith only [lag_telescoping θ m,c,sin_le_one (((m:ℝ)+1/2)*θ)]

lemma fast_long (tp : 0 < θ) (hi : θ ≤ π) (high : 2*π ≤ ((k:ℝ)+1)*θ)
    (mk : m ≤ k) :
    ((k:ℝ)+1)^2 * (((m:ℝ)+1/2)/3 - ((k:ℝ)+1)/4) ≤ pre θ (k+1) m := by
  let L := (k:ℝ)+1
  have lp : 0 < L := by unfold L;positivity
  have h := fast_lag tp hi (show π ≤ L/2*θ by unfold L;linarith) m
  have ml : (m:ℝ)+1 ≤ L := by unfold L;exact_mod_cast Nat.succ_le_succ mk
  have cor : (m:ℝ)*(m+1)*trigLoss θ L ≤ L^2*2 := by
    have t : trigLoss θ L ≤ 2 := by unfold trigLoss;linarith [neg_one_le_cos (L*θ)]
    apply (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (m:ℝ)*(m+1))).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ml (by positivity) lp.le)
      (by norm_num)
  rw [pre_eq]
  change L^2 * (((m:ℝ)+1/2)/3-L/4) ≤ L^2 * totalLag m θ - _ * trigLoss θ L
  have fac : 0 ≤ 2*(m:ℝ)+1 := by positivity
  linear_combination L^2*h + ((2*(m:ℝ)+1)/6)*cor

lemma fast_prefix (hk : 11 ≤ k) (tp : 0 < θ) (hi : θ ≤ π)
    (high : 2*π ≤ ((k:ℝ)+1)*θ) (mk : m ≤ k) :
    0 ≤ pre θ (k+1) m := by
  let L := (k:ℝ)+1
  have lp : 12 ≤ L := by unfold L; exact_mod_cast (show 12 ≤ k+1 by omega)
  have one : (0:ℝ) ≤ 1 := by norm_num
  have l0 : 0 ≤ L := by linarith
  rcases le_total π (((m:ℝ)+1/2)*θ) with u|u
  · rcases le_total (4*L) (5*(m:ℝ)) with bound|bound
    · exact le_trans (mul_nonneg (sq_nonneg L) (show 0 ≤ ((m:ℝ)+1/2)/3-L/4 by
        linear_combination (1/15)*bound + (1/60)*l0 + (1/6)*one)) (fast_long tp hi high mk)
    have h := fast_lag tp hi u m
    have cor : (m:ℝ)*(m+1)*trigLoss θ L ≤ L^2*(3/2) := by
      have t : trigLoss θ L ≤ 2 := by unfold trigLoss;linarith [neg_one_le_cos (L*θ)]
      apply (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (m:ℝ)*(m+1))).trans
      have b := mul_le_mul (show (m:ℝ) ≤ 4*L/5 by linear_combination (1/5)*bound)
        (show (m:ℝ)+1 ≤ 9*L/10 by linear_combination (1/5)*bound + (1/10)*lp + (1/5)*one) (by positivity) (by positivity)
      linear_combination 2*b + (3/50)*sq_nonneg L
    rw [pre_eq]
    change 0 ≤ L^2 * totalLag m θ - _ * trigLoss θ L
    have fac : 0 ≤ 2*(m:ℝ)+1 := by positivity
    linear_combination L^2*h + ((2*(m:ℝ)+1)/6)*cor
  · refine sum_nonneg fun i h => residual_fast_small tp (by positivity) l0 ?_ high
    have a : (↑(i+1:ℕ):ℝ) ≤ m := by exact_mod_cast mem_range.mp h
    linarith only [mul_le_mul_of_nonneg_right a tp.le,u,tp]

lemma fast_whole (hk : 11 ≤ k) (tp : 0 < θ) (hi : θ ≤ π)
    (high : 2*π ≤ ((k:ℝ)+1)*θ) :
    ((k:ℝ)+1)^2 * (totalLag k θ)^2 ≤ pre θ (k+1) k * k * 1000 := by
  have lb : (11:ℝ) ≤ k := by exact_mod_cast hk
  have h := fast_long tp hi high (le_refl k)
  have l : ((k:ℝ)+1)^2 * (4*k/1000) ≤ pre θ (k+1) k := by
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) h
  obtain ⟨z,b⟩ := total_basic θ k
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z b 2) (sq_nonneg ((k:ℝ)+1)),
    mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) k)]
end SharpT.Frontier.Nine.Ordering.Support
