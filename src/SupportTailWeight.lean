import SupportSlope
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma raw_short (xp : 0 < x) (kp : 0 < k) (j : Fin (k+1)) (h : j.val < k) :
    raw k x (k+1) j ≤ raw k x k j := by
  unfold raw
  rw [if_pos j.isLt,if_pos h]
  exact pow_le_pow_left₀ (div_pos xp (lp xp (Nat.succ_pos _))).le
    (div_le_div_of_nonneg_left xp.le (lp xp kp) (grow xp kp).le) _

lemma moment_mono (xp : 0 < x) (kp : 0 < k) :
    moment k x k ≤ moment k x (k+1) := by
  have e : (∑ j, raw k x (k+1) j*(((k:ℝ)+1)-len j)) ≤
      ∑ j, raw k x k j*(((k:ℝ)+1)-len j) := by
    apply sum_le_sum
    intro j _
    by_cases h : j.val < k
    · exact mul_le_mul_of_nonneg_right (raw_short xp kp j h)
        (sub_nonneg.mpr (by unfold len;exact_mod_cast Nat.succ_le_succ h.le))
    simp [len,show j.val=k by omega]
  simp only [mul_sub,sum_sub_distrib,←sum_mul,raw_total xp kp (show k ≤ k+1 by omega),
    raw_total xp (Nat.succ_pos k) (le_refl (k+1))] at e
  unfold moment
  linarith only [e,mul_le_mul_of_nonneg_right (grow xp kp).le
    (show 0 ≤ (k:ℝ)+1 by positivity)]

def tailW (k : ℕ) (x : ℝ) (j : Fin (k+1)) : ℝ :=
  if j.val < k then (1-6/(k:ℝ))*coeff k x (k+1) j else 0

lemma weight_sign (hk : 200 ≤ k) (xp : 0 < x) :
    (∀ j, 0 ≤ tailW k x j) ∧ 0 < tailW k x 0 ∧ tailW k x (Fin.last k) = 0 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have a : 0 < 1-6/(k:ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < k)).mpr (by linarith))
  have b := moment_pos xp (Nat.succ_pos k) k
  refine ⟨fun j => ?_,?_,by simp [tailW]⟩
  · unfold tailW
    split
    · exact mul_nonneg a.le (div_nonneg (raw_pos xp (by omega) _) b.le)
    exact le_rfl
  rw [tailW,if_pos (by simp;omega)]
  exact mul_pos a (div_pos (by simp [raw]) b)

lemma weight_local (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (rat : CloseRatio k (1+16/(k:ℝ)) y) (p : ∀ i, 0 < y i)
    (j : Fin (k+1)) (hj : j.val < k) (m : ℕ) (hm : m=k ∨ m=k+1) :
    tailW k x j ≤ coeff k x m j*
      (1-(log (y 0/y (j.val+1))+len j*(log x-g x m))/3) := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have kr : (0:ℝ) < k := by linarith
  have kp : 0 < k := by omega
  have xp : 0 < x := by linarith
  have sl : coeff k x (k+1) j ≤ coeff k x m j := by
    rcases hm with rfl|rfl
    · apply le_trans (div_le_div_of_nonneg_right (raw_short xp kp j hj)
        (moment_pos xp (Nat.succ_pos m) m).le)
      exact div_le_div_of_nonneg_left (raw_pos xp kp _) (moment_pos xp kp m) (moment_mono xp kp)
    exact le_rfl
  have l : log (y 0/y (j.val+1)) ≤ 16/(k:ℝ) := by
    have e := (div_le_iff₀ (p (j.val+1))).mpr (rat 0 (j.val+1) (by omega) (by omega))
    linarith only [e,log_le_sub_one_of_pos (div_pos (p 0) (p (j.val+1)))]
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
    linarith only [(gap_scale hk lo hi).2]
  rw [tailW,if_pos hj,mul_comm]
  refine mul_le_mul sl ?_ (sub_nonneg.mpr ((div_le_one kr).mpr (by linarith)))
    (div_nonneg (raw_pos xp (by omega) _) (moment_pos xp (by omega) k).le)
  rw [show 6/(k:ℝ) = (16/(k:ℝ)+2/(k:ℝ))/3 by ring]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add l u) (by norm_num)) _


lemma raw_long_bounds (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) : 0.99 ≤ raw k x (k+1) j ∧ raw k x (k+1) j ≤ 1 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have lp1 := lp xp (Nat.succ_pos k)
  obtain ⟨a,b⟩ := bracketL xp kp lo hi
  have u : x/L x (k+1) ≤ 1 := (div_le_one lp1).mpr b
  have p := div_pos xp lp1
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  rw [raw,if_pos j.isLt]
  refine ⟨?_,pow_le_one₀ p.le u⟩
  have v := log_le_sub_one_of_pos (pow_pos p j.val)
  rw [log_pow,log_div xp.ne' lp1.ne'] at v
  have h : -dg x k ≤ log x-log (L x (k+1)) := by
    unfold dg g
    linarith only [log_le_log (lp xp kp) a]
  have d : k*dg x k ≤ 0.01 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by linarith)
    linarith only [(gap_scale hk lo hi).2,lb]
  have jk : (j.val:ℝ) ≤ k := by exact_mod_cast (show j.val ≤ k by omega)
  linarith only [v,d,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j.val),
    mul_le_mul_of_nonneg_right jk dp.le]

lemma tail_cap (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) : tailW k x j*(k:ℝ)^2 ≤ 3 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have p := moment_pos xp (Nat.succ_pos k) k
  have m : 0.99 * (((k:ℝ)+1)*(k+2)/2) ≤ moment k x (k+1) := by
    have eq : ∑ i : Fin (k+1), len i = ((k:ℝ)+1)*(k+2)/2 := by
      have u := sum_first (k+1)
      rw [←Fin.sum_univ_eq_sum_range] at u
      simp only [Nat.cast_succ] at u
      unfold len
      rw [u]
      ring
    rw [←eq,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (raw_long_bounds hk lo hi i).1
      (by unfold len;positivity)
  unfold tailW
  split
  · have a : 1-6/(k:ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have b : 0 ≤ coeff k x (k+1) j := div_nonneg (raw_pos xp (by omega) j) p.le
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left b a) (sq_nonneg _)).trans
    unfold coeff
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    nlinarith [mul_le_mul_of_nonneg_right (raw_long_bounds hk lo hi j).2 (sq_nonneg (k:ℝ))]
  simp

end SharpT.Frontier.Nine.Ordering.Support
