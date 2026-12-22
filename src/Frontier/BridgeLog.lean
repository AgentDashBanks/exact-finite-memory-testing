import Frontier.BridgeVector
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

lemma reduce_pow {a b : ℝ} {y : ℕ} (hb : 0 ≤ b)
    (h : (scale:ℝ)^64*a ≤ (cube y:ℝ)^64*b) :
    a ≤ exp (unbias y)*b := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (exponential y) hb)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos scale_pos _),mul_comm a]
  exact h

variable {l h : Box} {s : Side} {n m j y base : ℕ}
lemma small_le (e : Inside l h s) (hj : j < 4) (q : V)
    (test : small l h n m j y base = true) :
    P s j (move s j (applyWord s n m q)) ≤ exp (unbias y)*(val base*P s (m%4) (applyWord s n m q)) := by
  have t := row_le test q
  push_cast at t
  have sc := scale_pos
  have z := (mul_le_mul_of_nonneg_left (next_forms e n m j q hj).2 (pow_nonneg scale_pos.le 64)).trans
    (t.trans (mul_le_mul_of_nonneg_left (forms e n m (m%4) q).1 (mul_nonneg (pow_nonneg (Nat.cast_nonneg (cube y)) 64) (Nat.cast_nonneg base))))
  have v : 0 ≤ P s (m%4) (applyWord s n m q) := (ann _).trans (pa _ _ _)
  have dn := dp
  apply le_of_mul_le_mul_left _ (pow_pos dp (n+2))
  have a := reduce_pow (y:=y) (a:=(D:ℝ)^(n+2)*P s j (move s j (applyWord s n m q)))
    (b:=(base:ℝ)*((D:ℝ)^(n+1)*P s (m%4) (applyWord s n m q))) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg dp.le _) v))
    (by rw [← mul_assoc ((cube y:ℝ)^64)]; exact z)
  apply a.trans
  unfold val
  apply le_of_eq
  have w := dp.ne'
  rw [show n+2=n+1+1 by omega,pow_succ (D:ℝ) (n+1)]
  field_simp
  <;> ring

lemma large_le (e : Inside l h s) (hj : j < 4) (q : V)
    (test : large l h n m j y base = true) :
    val base*P s (m%4) (applyWord s n m q) ≤ exp (unbias y)*P s j (move s j (applyWord s n m q)) := by
  have t := row_le test q
  push_cast at t
  have dn := dp
  have z := (mul_le_mul_of_nonneg_left (forms e n m (m%4) q).2
    (mul_nonneg (pow_nonneg scale_pos.le 64) (Nat.cast_nonneg base))).trans
    (t.trans (mul_le_mul_of_nonneg_left (next_forms e n m j q hj).1 (pow_nonneg (Nat.cast_nonneg (cube y)) 64)))
  have v : 0 ≤ P s j (move s j (applyWord s n m q)) := (ann _).trans (pa _ _ _)
  rw [mul_assoc ((scale:ℝ)^64)] at z
  have a := reduce_pow (y:=y) (mul_nonneg (pow_nonneg dp.le _) v) z
  apply le_of_mul_le_mul_left _ (pow_pos dp (n+2))
  calc
    _ = (base:ℝ)*((D:ℝ)^(n+1)*P s (m%4) (applyWord s n m q)) := by
      unfold val
      have w := dp.ne'
      rw [show n+2=n+1+1 by omega,pow_succ (D:ℝ) (n+1)]
      field_simp <;> ring
    _ ≤ _ := a.trans (le_of_eq (by ring))

lemma logs {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ≤ exp t*(c*b)) : log a - log b - log c ≤ t := by
  have v := log_le_log ha h
  rw [log_mul (exp_pos _).ne' (mul_pos hc hb).ne', log_exp,log_mul hc.ne' hb.ne'] at v
  linarith
lemma invlogs {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c*b ≤ exp t*a) : -(log a - log b - log c) ≤ t := by
  have v := log_le_log (mul_pos hc hb) h
  rw [log_mul (exp_pos _).ne' ha.ne', log_exp,log_mul hc.ne' hb.ne'] at v
  linarith

end SharpT.Frontier.Nine.Bridge
