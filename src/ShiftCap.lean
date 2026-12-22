import ShiftResult
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
open Finset
lemma raw_long_bounds (hk : 11 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) : 0.8 ≤ raw k x (k+1) j ∧ raw k x (k+1) j ≤ 1 := by
  have lb : (11:ℝ) ≤ k := by exact_mod_cast hk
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
  have d : k*dg x k ≤ 0.2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by linarith)
    linarith only [(root_gap kp lo hi).2,lb,mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) k)]
  have jk : (j.val:ℝ) ≤ k := by exact_mod_cast (show j.val ≤ k by omega)
  linarith only [v,d,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j.val),
    mul_le_mul_of_nonneg_right jk dp.le]

lemma tail_cap (hk : 11 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) : safeWeight k x j*(k:ℝ)^2 ≤ 3 := by
  have lb : (11:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have p := moment_pos xp (Nat.succ_pos k) k
  have m : 0.8 * (((k:ℝ)+1)*(k+2)/2) ≤ moment k x (k+1) := by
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
  unfold safeWeight
  split
  · have a : 1-discount k/3 ≤ 1 := sub_le_self _ (by unfold discount;split <;> positivity)
    have b : 0 ≤ coeff k x (k+1) j := div_nonneg (raw_pos xp (by omega) j) p.le
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left b a) (sq_nonneg _)).trans
    unfold coeff
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    nlinarith [mul_le_mul_of_nonneg_right (raw_long_bounds hk lo hi j).2 (sq_nonneg (k:ℝ))]
  simp


def Order (x : ℝ) (k : ℕ) : Prop :=
  let w := safeWeight k x
  let r := rho w (mixed w (tiltE k x) len)
  (∀ i, i+1 < k → r (i+1) ≤ r i) ∧ 1/(20*(k:ℝ)) ≤ r (k-1)

theorem spectrum (hk : 11 ≤ k) (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (e : Order x k) : coeffTest x k (safeWeight k x) := by
  have lb : (11:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have a : ((k:ℝ)+1)*(k+2) ≤ 2*(k:ℝ)^2 := by nlinarith
  refine ⟨?_,by simp [safeWeight],tail_cap hk l u,e⟩
  linarith only [(root_gap kp l u).1, mul_le_mul_of_nonneg_left a dp.le]

end SharpT.Frontier.Nine.Ordering.Support.Shift
