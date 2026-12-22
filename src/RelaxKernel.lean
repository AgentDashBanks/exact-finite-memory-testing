import RelaxFactor
import SupportCheckpoint
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
open Middle
lemma rootJet {k : ℕ} (l : 2 ≤ k) (h : k ≤ 4) :
    Jet t (curve k) (speed k t) (accel k t) :=
  jet_of (Eventually.of_forall (curve_deriv l h)) (speed_deriv l h t)

def ker (k i : ℕ) (x : ℝ) := exp x ^ i / L (exp x) k ^ (i+1)
lemma ker_band (k i : ℕ) (kl : 2 ≤ k) (ku : k ≤ 4) (ih : (i:ℝ) ≤ u)
    (ch : ((i:ℝ)+1)*(((k:ℝ)-1)^2/4) ≤ c) :
    Band t (ker k i) (-1) u c := by
  have kp : 0 < k := by omega
  obtain ⟨sl,su⟩ := speed_limits kp t
  obtain ⟨al,au⟩ := accel_limits kp t
  have ip : 0 ≤ (i:ℝ)+1 := by positivity
  have j := ((jet_const (t:=t) (i:ℝ)).mul jet_id).sub
    ((jet_const ((i:ℝ)+1)).mul (rootJet kl ku))
  simp only [zero_mul,zero_add,mul_one,mul_zero,add_zero,sub_zero] at j
  refine (of_exp j (by linarith [mul_le_mul_of_nonneg_left su ip] : (-1:ℝ) ≤ _)
    (by linarith [mul_nonneg ip sl] : _ ≤ u)
    (by linarith [mul_le_mul_of_nonneg_left au ip] : -c ≤ _)
    (by linarith [mul_nonneg ip al, mul_le_mul_of_nonneg_left au ip] : _ ≤ c)).congr ?_
  exact Eventually.of_forall fun x => by
    simp only [ker,curve,exp_sub,exp_nat_mul,←Nat.cast_succ,exp_log (lp (exp_pos x) kp)]

lemma id2 (x : ℝ) : L (exp x) 2 - 1 = exp x * (ker 2 0 x) := by
  have e := (specL (exp_pos x) (by decide : 0 < 2)).2
  norm_num [AnyWindow.total,Finset.sum_range_succ,div_pow] at e
  simp only [ker]
  linear_combination -e

lemma id3 (x : ℝ) : L (exp x) 3 - 1 = exp x * (ker 3 0 x + ker 3 1 x) := by
  have e := (specL (exp_pos x) (by decide : 0 < 3)).2
  norm_num [AnyWindow.total,Finset.sum_range_succ,div_pow] at e
  simp only [ker]
  linear_combination -e

lemma id4 (x : ℝ) : L (exp x) 4 - 1 = exp x * (ker 4 0 x + ker 4 1 x + ker 4 2 x) := by
  have e := (specL (exp_pos x) (by decide : 0 < 4)).2
  norm_num [AnyWindow.total,Finset.sum_range_succ,div_pow] at e
  simp only [ker]
  linear_combination -e

end SharpT.Frontier.Nine.Ordering.Support.Relax
