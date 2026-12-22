import SupportLoss
import Frontier.IntDrop
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 1800000

/-- An overshoot contributes the same additive term to both endpoints.
    The coefficient of the exact landing is normalized to one. -/
theorem short_exchange {X Y x B : ℝ} (xp : 0 < x) (yp : 0 < Y)
    (le : Y ≤ X) (bp : 0 ≤ B) :
    -log (X/Y) ≤ log ((Y/x+B)/(X/x+B)) := by
  have hp := yp.trans_le le
  rw [←log_inv,inv_div]
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ hp (by positivity)]
  have h := mul_le_mul_of_nonneg_right le bp
  field_simp
  apply div_le_div_of_nonneg_right _ xp.le
  linarith only [mul_le_mul_of_nonneg_right h xp.le]

theorem long_exchange {X Y x B : ℝ} (xp : 0 < x) (hp : 0 < X)
    (yp : 0 ≤ Y) (bp : 0 ≤ B) (cap : B ≤ X) :
    log (1+(1/(1+x))*Y/X) ≤ log (((X+Y)/x+B)/(X/x+B)) := by
  apply log_le_log (by positivity)
  rw [le_div_iff₀ (by positivity)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) xp]
  linarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ x^2*Y by positivity)]

/-- The long-letter test used by the interval verifier. -/
theorem long_ratio {V q T : ℝ} (qp : 0 < q) (vp : 1.03*q < V)
    (bound : 1.03/(V-1.03*q) ≤ T) :
    1.03*q ≤ V*log (1+q*T) := by
  have tp := lt_of_lt_of_le (div_pos (by norm_num : (0:ℝ)<1.03) (sub_pos.mpr vp)) bound
  have v : 0 < V := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+q*T by positivity))
  rw [log_inv] at h
  have l : q*T/(1+q*T) ≤ log (1+q*T) := by
    have id : q*T/(1+q*T)=1-(1+q*T)⁻¹ := by field_simp
    rw [id]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left l v.le)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr vp)).mp bound) qp.le]

theorem short_ratio {h T : ℝ} (tp : 0 < T)
    (bound : T ≤ 1+h+h^2/2+h^3/6) : log T ≤ h := by
  have e := exp_remainder (-h)
  rw [neg_neg] at e
  exact (log_le_iff_le_exp tp).mpr (by linarith)

/-- Bound the total signed discrepancy of the two log losses.
    At a short letter c is the local charge. At a long one z is a*q.
    Neutral positions can propagate only a bounded part of the past. -/
theorem deficit_total (n L : ℕ) (e c z : ℕ → ℝ) (a : ℝ)
    (ap : 0 ≤ a) (sm : a*(L:ℝ) ≤ 0.008) (init : e 0 = 0)
    (zp : ∀ i, 0 ≤ z i)
    (step : ∀ i, i < n →
       (c i = 0 ∧ e (i+1) ≤ 1.01*z i + 2*a*Integers.past (fun j => max (e j) 0) L (i+1)) ∨
       (0 ≤ c i ∧ e (i+1) ≤ -c i)) :
    (∑ i ∈ range n, e (i+1)) ≤ ∑ i ∈ range n, (1.03*z i - c i) := by
  let P (i : ℕ) := max (e i) 0
  let R (i : ℕ) := 1.01*z i + 2*a*Integers.past P L (i+1)
  have pos (i : ℕ) : 0 ≤ P i := le_max_right _ _
  have nn (i : ℕ) : 0 ≤ R i := by
    have p : 0 ≤ Integers.past P L (i+1) := by
      unfold Integers.past
      apply sum_nonneg
      intro j _
      split
      · exact pos _
      · exact le_rfl
    unfold R
    have := zp i
    positivity
  have pair (i : ℕ) (hi : i ∈ range n) : P (i+1) ≤ R i ∧ e (i+1) ≤ R i-c i := by
    rcases step i (mem_range.mp hi) with ⟨h,b⟩|⟨h,b⟩
    · exact ⟨max_le b (nn i),by rw [h,sub_zero];exact b⟩
    · have := nn i
      exact ⟨max_le (by linarith) this,by linarith⟩
  have aux := Integers.past_sum P pos L n
  rw [sum_range_succ',show P 0 = 0 by simp [P,init],add_zero] at aux
  have pt := sum_le_sum (s:=range n) fun i hi => (pair i hi).1
  have pp := sum_nonneg (s:=range n) fun i _ => pos (i+1)
  have zs := sum_nonneg (s:=range n) fun i _ => zp i
  have sumR : (∑ i ∈ range n, R i) = 1.01*(∑ i ∈ range n, z i) +
      2*a*∑ i ∈ range n, Integers.past P L (i+1) := by
    unfold R
    rw [sum_add_distrib,←mul_sum,←mul_sum]
  have b : (∑ i ∈ range n, R i) ≤ 1.03*∑ i ∈ range n, z i := by
    linarith only [mul_le_mul_of_nonneg_right sm pp,mul_le_mul_of_nonneg_left aux ap,pt,zs,sumR]
  apply le_trans (sum_le_sum (s:=range n) fun i hi => (pair i hi).2)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum]
  exact sub_le_sub b le_rfl
end SharpT.Frontier.Nine.Ordering.Support
