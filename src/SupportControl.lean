import SupportDrive
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma negC_extremes (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    (∃ i < k, 0.56 ≤ (k:ℝ)*negC k x i) ∧ (∃ i < k, (k:ℝ)*negC k x i < 0.87) := by
  obtain ⟨a,b⟩ := negC_mean hk lo hi
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  constructor
  · by_contra! bad
    have m := sum_lt_sum_of_nonempty (show (range k).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
      (fun i h => mul_lt_mul_of_pos_right (bad i (mem_range.mp h))
        (show (0:ℝ) < (↑(i+1:ℕ):ℝ) by positivity))
    simp only [mul_assoc,←mul_sum,sum_first] at m
    linarith only [m,mul_le_mul_of_nonneg_left a p.le]
  by_contra! bad
  have m := sum_le_sum (s:=range k) fun i h => mul_le_mul_of_nonneg_right (bad i (mem_range.mp h))
      (Nat.cast_nonneg (α:=ℝ) (i+1))
  simp only [mul_assoc,←mul_sum,sum_first] at m
  linarith only [m,mul_lt_mul_of_pos_left b p]

lemma negC_control (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    (∀ i, i < k → 0.45 ≤ (k:ℝ)*negC k x i ∧ (k:ℝ)*negC k x i ≤ 0.97) ∧
    0.56 ≤ (k:ℝ)*negC k x (k-1) ∧
    (∀ i, i+1 < k → (k:ℝ)^2*(negC k x (i+1)-negC k x i) ≤ 0.1) := by
  let P := negC k x
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨⟨a,ak,al⟩,⟨b,bk,bu⟩⟩ := negC_extremes hk lo hi
  change 0.56 ≤ (k:ℝ)*P a at al
  change (k:ℝ)*P b < 0.87 at bu
  have up (A : ℝ) (ah : A ≤ 0.87) (v : (k:ℝ)*P 0 ≤ A) (i : ℕ) (h : i < k) :
      (k:ℝ)*P i ≤ A+0.1 := by
    have aux (j : ℕ) (hj : j < k) : (k:ℝ)^2*P j ≤ k*A+0.1*j := by
      induction j with
      | zero => rw [Nat.cast_zero,mul_zero,add_zero,sq,mul_assoc];exact mul_le_mul_of_nonneg_left v kp.le
      | succ j ih =>
        have e := ih (by omega)
        have jk : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
        have ub : (k:ℝ)*P j ≤ 1 := by
          apply le_of_mul_le_mul_left _ kp
          linarith only [e,mul_le_mul_of_nonneg_left ah kp.le,jk,kp]
        have d : (k:ℝ)^2*(P (j+1)-P j) ≤ 0.1 := (step_bound hk lo hi hj).2 ub
        rw [Nat.cast_succ]
        linarith only [e,d]
    apply le_of_mul_le_mul_left _ kp
    linarith only [aux i h, show (i:ℝ) ≤ k by exact_mod_cast h.le]
  have dn (A : ℝ) (ap : 0 ≤ A) (j : ℕ) (v : A ≤ (k:ℝ)*P j) (i : ℕ)
      (ji : j ≤ i) (h : i < k) : A ≤ (k:ℝ)*P i := by
    induction i, ji using Nat.le_induction with
    | base => exact v
    | succ i _ ih =>
      have e := ih (by omega)
      have p := nonneg_of_mul_nonneg_right (ap.trans e) kp
      exact e.trans (mul_le_mul_of_nonneg_left ((step_bound hk lo hi h).1 p) kp.le)
  have t : (k:ℝ)*P 0 ≤ 0.87 := le_of_not_gt fun u =>
    (not_lt_of_ge (dn 0.87 (by norm_num) 0 u.le b (by omega) bk)) bu
  have s : 0.45 ≤ (k:ℝ)*P 0 := by
    by_contra! bad
    linarith only [al,up 0.45 (by norm_num) bad.le a ak]
  have B (i : ℕ) (h : i < k) : (k:ℝ)*P i ≤ 0.97 := by
    linarith only [up 0.87 le_rfl t i h]
  exact ⟨fun i h => ⟨dn 0.45 (by norm_num) 0 s i (by omega) h,B i h⟩,
    dn 0.56 (by norm_num) a al (k-1) (by omega) (by omega),
    fun i h => (step_bound hk lo hi h).2 ((B i (by omega)).trans (by norm_num))⟩

end SharpT.Frontier.Nine.Ordering.Support
