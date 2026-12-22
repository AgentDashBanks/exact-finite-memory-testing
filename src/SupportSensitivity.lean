import SupportVariance
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def riseG (k : ℕ) (t : ℝ) := curve (k+1) t-curve k t
def riseD (k : ℕ) (t : ℝ) := speed (k+1) t-speed k t
def riseDD (k : ℕ) (t : ℝ) := accel (k+1) t-accel k t
def beta (k : ℕ) (t : ℝ) := riseG k (-t)/riseG k t
def betaD (k : ℕ) (t : ℝ) := (-riseD k (-t)-beta k t*riseD k t)/riseG k t
def betaDD (k : ℕ) (t : ℝ) :=
  (riseDD k (-t) - beta k t*riseDD k t - 2*betaD k t*riseD k t)/riseG k t

lemma rise_pos (kp : 0 < k) (t : ℝ) : 0 < riseG k t :=
  sub_pos.mpr (log_lt_log (lp (exp_pos t) kp) (grow (exp_pos t) kp))

lemma rise_d (l : 2 ≤ k) (h : k ≤ 3) (t : ℝ) :
    HasDerivAt (riseG k) (riseD k t) t :=
  (curve_deriv (by omega : 2 ≤ k+1) (by omega) t).sub (curve_deriv l (by omega) t)

lemma rise_dd (l : 2 ≤ k) (h : k ≤ 3) (t : ℝ) :
    HasDerivAt (riseD k) (riseDD k t) t :=
  (speed_deriv (by omega : 2 ≤ k+1) (by omega) t).sub (speed_deriv l (by omega) t)

lemma beta_eq (k : ℕ) (t : ℝ) : beta k t = slope (exp t) k := by
  simp only [beta,riseG,curve,slope,exp_neg]

lemma beta_d (l : 2 ≤ k) (h : k ≤ 3) (t : ℝ) : HasDerivAt (beta k) (betaD k t) t := by
  have g := (rise_pos (show 0 < k by omega) t).ne'
  have a : HasDerivAt (fun v => riseG k (-v)) (-riseD k (-t)) t := by
    simpa [Function.comp_def] using (rise_d l h (-t)).comp t (hasDerivAt_id' t).neg
  convert a.div (rise_d l h t) g using 1
  unfold betaD beta
  field_simp
  ring_nf
  simp

lemma beta_dd (l : 2 ≤ k) (h : k ≤ 3) (t : ℝ) : HasDerivAt (betaD k) (betaDD k t) t := by
  have g := (rise_pos (show 0 < k by omega) t).ne'
  have a : HasDerivAt (fun v => -riseD k (-v)) (riseDD k (-t)) t := by
    simpa [Function.comp_def] using ((rise_dd l h (-t)).comp t (hasDerivAt_id' t).neg).neg
  convert (a.sub ((beta_d l h t).mul (rise_dd l h t))).div (rise_d l h t) g using 1
  unfold betaDD betaD
  field_simp
  <;> ring

theorem rise_bounds (kp : 0 < k) (t : ℝ) :
    |riseD k t| ≤ 1 ∧ |riseDD k t| ≤ (k:ℝ)^2/4 := by
  have a := speed_limits kp t
  have b := speed_limits (Nat.succ_pos k) t
  have c := accel_limits kp t
  have d := accel_limits (Nat.succ_pos k) t
  have g : (1:ℝ) ≤ k := by exact_mod_cast kp
  rw [Nat.cast_succ,add_sub_cancel_right] at d
  unfold riseD riseDD
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith
end SharpT.Frontier.Nine.Ordering.Support.Middle
