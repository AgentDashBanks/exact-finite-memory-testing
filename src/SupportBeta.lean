import SupportSensitivity
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma beta_bounds {t B C : ℝ} (kp : 0 < k) (b : |beta k t| ≤ B)
    (c : C ≤ riseG k t) (p : 0 < C) :
    |betaD k t| ≤ (1+B)/C ∧
    |betaDD k t| ≤ ((k:ℝ)^2/4+B*((k:ℝ)^2/4)+2*((1+B)/C))/C := by
  obtain ⟨a1,a2⟩ := rise_bounds kp t
  obtain ⟨d1,d2⟩ := rise_bounds kp (-t)
  have bp := (abs_nonneg _).trans b
  have gp := p.trans_le c
  have u : |betaD k t| ≤ (1+B)/C := by
    rw [betaD,abs_div,abs_of_pos gp]
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1+B) p c)
    apply div_le_div_of_nonneg_right _ gp.le
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul]
    exact add_le_add d1 ((mul_le_of_le_one_right (abs_nonneg _) a1).trans b)
  refine ⟨u,?_⟩
  rw [betaDD,abs_div,abs_of_pos gp]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) p c)
  apply div_le_div_of_nonneg_right _ gp.le
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add d2 (mul_le_mul b a2 (abs_nonneg _) bp)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_right (by positivity) a1).trans (by gcongr)

theorem beta_limits2 {t : ℝ} (l : 2 ≤ exp t) :
    |beta 2 t| ≤ 0.317 ∧ |betaD 2 t| ≤ 7 ∧ |betaDD 2 t| ≤ 77 := by
  obtain ⟨a,b⟩ := slope2 l
  have c : |beta 2 t| ≤ 0.317 := by
    have y : 0 < beta 2 t := div_pos (rise_pos (by decide) _) (rise_pos (by decide) _)
    rw [abs_of_pos y,beta_eq];exact b
  have d : 0.2099 ≤ riseG 2 t := a
  obtain ⟨p,q⟩ := beta_bounds (by decide) c d (by norm_num)
  exact ⟨c,p.trans (by norm_num),q.trans (by norm_num)⟩

theorem beta_limits3 {t : ℝ} (l : 3 ≤ exp t) :
    |beta 3 t| ≤ 0.08 ∧ |betaD 3 t| ≤ 10 ∧ |betaDD 3 t| ≤ 205 := by
  obtain ⟨a,b⟩ := slope3 l
  have c : |beta 3 t| ≤ 0.08 := by
    have y : 0 < beta 3 t := div_pos (rise_pos (by decide) _) (rise_pos (by decide) _)
    rw [abs_of_pos y,beta_eq];exact b
  have d : 0.1185 ≤ riseG 3 t := a
  obtain ⟨p,q⟩ := beta_bounds (by decide) c d (by norm_num)
  exact ⟨c,p.trans (by norm_num),q.trans (by norm_num)⟩
end SharpT.Frontier.Nine.Ordering.Support.Middle
