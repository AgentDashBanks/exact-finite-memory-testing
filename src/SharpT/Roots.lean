import SharpT.Profiles
namespace SharpT.Grade
noncomputable section
open Real
def R (x : ℝ) := (1 + √(1+4*x))/2
def rate (x : ℝ) := log x / 2 * (1 + log (R x⁻¹) / log (R x))

lemma R_gt {x : ℝ} (hx : 0 < x) : 1 < R x := by
  have sq := Real.sq_sqrt (show 0 ≤ 1+4*x by linarith)
  unfold R
  nlinarith [Real.sqrt_nonneg (1+4*x)]
lemma R_pos {x : ℝ} (hx : 0 < x) : 0 < R x := lt_trans zero_lt_one (R_gt hx)
lemma R_eq {x : ℝ} (hx : 0 < x) : (R x)^2 = R x + x := by
  unfold R
  linarith [Real.sq_sqrt (show 0 ≤ 1+4*x by linarith)]

lemma R_ge {x : ℝ} (h : 1 < x) (h' : x ≤ 2) : x ≤ R x := by
  have hx : 0 < x := by linarith
  by_contra! e
  nlinarith [R_eq hx, R_gt hx, mul_pos (sub_pos.mpr e) (show 0 < x + R x - 1 by linarith [R_gt hx])]

lemma root_id {x p q : ℝ} (hx : 0 < x) (he : q*x = p) :
    q * (x * R x⁻¹)^2 = p*(x * R x⁻¹ + 1) := by
  rw [mul_pow, R_eq (inv_pos.mpr hx), ← he]
  field_simp
  ring

lemma wave_log {z a : ℝ} (hz : 0 < z) (ha : 0 < a) {m L : ℕ} (h : m ≤ L) :
    log (wave m z (z * a) L) = L*log z + m*log a := by
  unfold wave
  rw [min_eq_right h, log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_mul hz.ne' ha.ne', Nat.cast_sub h]
  ring

lemma cutoff {x : ℝ} (hx : 1 < x) (h2 : x ≤ 2) (L : ℕ) :
    ∃ m : ℕ, m ≤ L ∧ (m:ℝ) * log (R x) ≤ L * log x ∧
      2 * L * rate x - log (R x⁻¹) ≤ L * log x + m * log (R x⁻¹) := by
  have h0 : 0 < x := by linarith
  have f := log_pos (R_gt h0)
  have g := log_pos (R_gt (inv_pos.mpr h0))
  have d := log_pos hx
  have df := log_le_log h0 (R_ge hx h2)
  let t := (L:ℝ)*log x/log (R x)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) d.le) f.le
  let m := ⌊t⌋₊
  have lo : (m:ℝ) ≤ t := Nat.floor_le ht
  have hi : t < (m:ℝ)+1 := Nat.lt_floor_add_one t
  have b := (le_div_iff₀ f).mp lo
  refine ⟨m,?_,b,?_⟩
  · have w : (m:ℝ) ≤ L := le_of_mul_le_mul_right
      (b.trans (mul_le_mul_of_nonneg_left df (Nat.cast_nonneg _))) f
    exact_mod_cast w
  · have e : 2*L*rate x = L*log x + t*log (R x⁻¹) := by unfold rate t; ring
    rw [e]
    linarith [mul_lt_mul_of_pos_right hi g]

end
end SharpT.Grade
