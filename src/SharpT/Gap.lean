import SharpT.Roots
/-! Explicit weak-signal bounds using quadratic identities and log tangents.
    No Taylor expansion or assumption about existence of a cubic coefficient. -/
noncomputable section
namespace SharpT.Grade
open Real

lemma phi_quad : φ^2 = φ + 1 := by rw [φ_eq]; linarith [r_sq]
lemma twice : 2 * φ - 1 = √5 := by unfold φ; ring

lemma rho_gap {x : ℝ} (hx : 1 < x) (hi : x ≤ 3/2) :
    x - 1 ≤ log x + 2*(log x)^2 ∧ 1 - x⁻¹ ≤ log x := by
  have h : 0 < x := by linarith
  have h0 := log_pos hx
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at a
  have b : x - 1 ≤ x*log x := by
    have b := mul_le_mul_of_nonneg_left a h.le
    rw [mul_sub, mul_inv_cancel₀ h.ne'] at b
    linarith
  have k : x-1 ≤ 2*log x := by nlinarith
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right k h0.le],by linarith⟩

lemma root_gap {x : ℝ} (hx : 1 < x) (hi : x ≤ 3/2) :
    √5*φ*(log (R x)-log (R x⁻¹)) ≤ 2*log x + 8*(log x)^2 := by
  have h : 0 < x := by linarith
  have z := inv_pos.mpr h
  have z1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have a := R_gt h
  have b := R_gt z
  have h0 := log_pos hx
  have h1 : log x ≤ 1 := by linarith [Real.log_le_sub_one_of_pos h]
  have s := Real.sqrt_nonneg (5:ℝ)
  have gap := rho_gap hx hi
  have yp : 0 ≤ φ - R x⁻¹ := by
    by_contra! ee
    have k : 0 < R x⁻¹ - φ := by linarith
    linarith only [mul_pos k (show 0 < R x⁻¹ + φ - 1 by linarith [φ_gt]),
      R_eq z, phi_quad,z1]
  have yb : φ - R x⁻¹ ≤ log x := by
    linarith only [mul_nonneg yp (show 0 ≤ R x⁻¹ + φ - 2 by linarith [φ_gt]),
      R_eq z, phi_quad,gap.2]
  have y2 := pow_le_pow_left₀ yp yb 2
  have g : √5 * (R x - R x⁻¹) ≤ 2*log x + 3*(log x)^2 := by
    rw [← twice]
    linarith only [sq_nonneg (R x-φ),y2, R_eq h, R_eq z, gap.1, gap.2]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (R_pos h) (R_pos z))
  rw [Real.log_div (R_pos h).ne' (R_pos z).ne'] at hlog
  have l := mul_le_mul_of_nonneg_right hlog (R_pos z).le
  rw [sub_mul (R x / R x⁻¹), div_mul_cancel₀ _ (R_pos z).ne'] at l
  have t : √5 * (log (R x) - log (R x⁻¹)) * R x⁻¹ ≤ 2*log x + 3*(log x)^2 := by
    linarith only [g,mul_le_mul_of_nonneg_left l s]
  have u : φ ≤ (1+log x)*R x⁻¹ := by nlinarith
  have j : log (R x⁻¹) ≤ log (R x) := by
    apply log_le_log (R_pos z)
    by_contra! e
    linarith only [mul_pos (sub_pos.mpr e) (show 0 < R x⁻¹ + R x - 1 by linarith),
      R_eq h,R_eq z,z1,hx]
  have k := mul_le_mul_of_nonneg_left u (mul_nonneg s (sub_nonneg.mpr j))
  linarith only [k,mul_le_mul_of_nonneg_left t (show 0 ≤ 1+log x by linarith),
    mul_nonneg (sq_nonneg (log x)) (sub_nonneg.mpr h1)]

lemma rate_lower {x : ℝ} (hx : 1 < x) (hi : x ≤ 3/2) :
    log x - (log x)^2 / C - (4/C)*(log x)^3 ≤ rate x := by
  have h : 0 < x := by linarith
  have b := R_gt h
  have h0 := log_pos hx
  have hR := log_pos b
  have hf : φ ≤ R x := by
    by_contra! e
    linarith only [mul_pos (sub_pos.mpr e) (show 0 < R x + φ - 1 by linarith [φ_gt]),
      R_eq h,phi_quad,hx]
  have t := log_le_log (show 0 < φ by linarith [φ_gt]) hf
  have g : C * (log (R x)-log (R x⁻¹)) ≤ (2*log x+8*(log x)^2)*log (R x) := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_right (root_gap hx hi) logpos.le,
      mul_le_mul_of_nonneg_left t (show 0 ≤ 2*log x+8*(log x)^2 by positivity)]
  have c := Cpos
  unfold rate
  field_simp
  rw [one_div,div_le_div_iff₀ c (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left g h0.le]

lemma upper_gap {d : ℝ} (hd : 0 ≤ d) :
    d - d^2 / (C+2*d) ≤ d - d^2 / C + (2/C^2)*d^3 := by
  have c := Cpos
  have t : 0 < C+2*d := by linarith
  field_simp
  rw [div_le_div_iff₀ t (by positivity)]
  linarith only [show 0 ≤ C*d^4 by positivity]

end SharpT.Grade
