import Frontier.BridgeExp
import ShiftSound
import SupportMidWeight
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
def discount (k : ℕ) := if k=11 then (5.4:ℝ)/11 else 4.2/(k:ℝ)+2/(k:ℝ)

lemma discount_pos (hk : 4 ≤ k) : 0 < 1 - discount k/3 := by
  have lb : (4:ℝ) ≤ k := by exact_mod_cast hk
  unfold discount
  split
  · norm_num
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<3),←add_div,div_lt_iff₀ (by linarith : (0:ℝ)<k)]
  linarith

lemma log11 : log (factor 11) ≤ 3.56/11 := by
  apply (log_le_iff_le_exp (by norm_num [factor])).mpr
  rw [show (3.56:ℝ)/11 = 3.56/22+3.56/22 by norm_num,exp_add,←sq]
  have y := Bridge.taylor (3.56/22)
  exact le_trans (by norm_num [factor]) (pow_le_pow_left₀ (by norm_num) y 2)

def safeWeight (k : ℕ) (x : ℝ) (j : Fin (k+1)) : ℝ :=
  if j.val < k then (1-(discount k/3))*coeff k x (k+1) j else 0

lemma safe_local (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) (hj : j.val < k) (m : ℕ) (hm : m=k ∨ m=k+1) :
    safeWeight k x j ≤ coeff k x m j*
      (1-(log (factor k)+len j*(log x-g x m))/3) := by
  have lb : (4:ℝ) ≤ k := by exact_mod_cast hk
  have kr : (0:ℝ) < k := by linarith
  have kp : 0 < k := by omega
  have xp : 0 < x := by linarith
  have sl : coeff k x (k+1) j ≤ coeff k x m j := by
    rcases hm with rfl|rfl
    · apply le_trans (div_le_div_of_nonneg_right (raw_short xp kp j hj)
        (moment_pos xp (Nat.succ_pos m) m).le)
      exact div_le_div_of_nonneg_left (raw_pos xp kp _) (moment_pos xp kp m) (moment_mono xp kp)
    exact le_rfl
  have l : log (factor k) ≤ 4.2/(k:ℝ) := by
    unfold factor
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 1+4.2/k by positivity)
    linarith only [h]
  have d : log x-g x m ≤ dg x k := by
    have g1 : log x ≤ g x (k+1) := log_le_log xp (bracketL xp kp lo hi).2
    have g2 : g x k ≤ g x m := by
      rcases hm with rfl|rfl
      · exact le_rfl
      exact log_le_log (lp xp kp) (grow xp kp).le
    unfold dg
    linarith only [g1,g2]
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have u : len j*(log x-g x m) ≤ 2/(k:ℝ) := by
    apply (mul_le_mul_of_nonneg_left d (by unfold len;positivity : 0 ≤ len j)).trans
    apply (mul_le_mul_of_nonneg_right (show len j ≤ k by unfold len;exact_mod_cast hj) dp.le).trans
    rw [le_div_iff₀ kr]
    linarith only [(root_gap kp lo hi).2,mul_pos dp kr]
  have sign : 0 ≤ 1-(discount k/3) := by
    exact (discount_pos hk).le
  rw [safeWeight,if_pos hj,mul_comm]
  refine mul_le_mul sl ?_ sign
    (div_nonneg (raw_pos xp (by omega) _) (moment_pos xp (by omega) k).le)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases z : k = 11
  · rw [discount,if_pos z]
    have c := (root_gap kp lo hi).2
    have e := mul_le_mul_of_nonneg_left d (by unfold len; positivity : 0 ≤ len j)
    have e' := mul_le_mul_of_nonneg_right (show len j ≤ k by unfold len;exact_mod_cast hj) dp.le
    subst k
    norm_num at c e' ⊢
    linarith only [e,e',c,log11]
  rw [discount,if_neg z]
  exact add_le_add l u

lemma signs (hk : 4 ≤ k) (xp : 0 < x) :
    (∀ j, 0 ≤ safeWeight k x j) ∧ 0 < safeWeight k x 0 := by
  have lb : (4:ℝ) ≤ k := by exact_mod_cast hk
  have kr : (0:ℝ) < k := by linarith
  have a : 0 < 1-(discount k/3) := by
    exact discount_pos hk
  have b := moment_pos xp (Nat.succ_pos k) k
  refine ⟨fun j => ?_,?_⟩
  · unfold safeWeight
    split
    · exact mul_nonneg a.le (div_nonneg (raw_pos xp (by omega) _) b.le)
    exact le_rfl
  rw [safeWeight,if_pos (by simp;omega)]
  exact mul_pos a (div_pos (by simp [raw]) b)

end SharpT.Frontier.Nine.Ordering.Support.Shift
