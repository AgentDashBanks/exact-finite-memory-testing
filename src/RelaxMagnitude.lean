import RelaxKernel

noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
lemma log_ratio {a y z r M R C h : ℝ} (ap : 0 < a)
    (yl : a ≤ y) (yu : y ≤ M*a) (zl : a ≤ z) (zu : z ≤ C*a)
    (rl : 1 ≤ r) (ru : r ≤ R) (cm : C*R ≤ M) (mh : M ≤ exp h) :
    |log y - log z - log r| ≤ h := by
  have yp := ap.trans_le yl
  have zp := ap.trans_le zl
  have rp := zero_lt_one.trans_le rl
  have w : z*r ≤ exp h*y := calc
    _ ≤ C*a*R := mul_le_mul zu ru rp.le (zp.le.trans zu)
    _ = C*R*a := by ring
    _ ≤ _ := mul_le_mul (cm.trans mh) yl ap.le (exp_pos _).le
  have v : y ≤ exp h*(z*r) := by
    have f : a ≤ z*r := zl.trans (le_mul_of_one_le_right zp.le rl)
    exact yu.trans (mul_le_mul mh f ap.le (exp_pos _).le)
  have d := log_le_log (mul_pos zp rp) w
  have e := log_le_log yp v
  rw [log_mul zp.ne' rp.ne',log_mul (exp_pos _).ne' yp.ne',log_exp] at d
  rw [log_mul (exp_pos _).ne' (mul_pos zp rp).ne',log_mul zp.ne' rp.ne',log_exp] at e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma power_lb (n : ℕ) : (2.7:ℝ)^n ≤ exp (n:ℝ) := by
  have g : (2.7:ℝ) ≤ exp 1 := by
    have a := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at a
    linarith
  simpa only [←exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) g n

lemma clipped {x y z : ℝ} (p : Prop) [Decidable p] (xp : 0 ≤ x) (xu : x ≤ u)
    (yp : 0 ≤ y) (yu : y ≤ z) : (if p then x else 0)*y ≤ u*z := by
  exact mul_le_mul (by split <;> linarith) yu yp (xp.trans xu)

lemma upperL {x : ℝ} {k : ℕ} (xp : 0 < x) (kp : 0 < k) (h : x ≤ L x k) :
    L x k ≤ (k:ℝ) := by
  have e := dec xp xp h k
  rw [(specL xp kp).2] at e
  simpa [AnyWindow.total,div_self xp.ne'] using e

end SharpT.Frontier.Nine.Ordering.Support.Relax
