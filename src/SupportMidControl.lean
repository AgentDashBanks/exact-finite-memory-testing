import SupportMidDrive
import SupportMidScale
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma negC_extremes (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    (∃ i < k, 0.6225 ≤ (k:ℝ)*negC k x i) ∧ (∃ i < k, (k:ℝ)*negC k x i < 0.86) := by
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

lemma negC_control (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    (∀ i, i < k → 0.498 ≤ (k:ℝ)*negC k x i ∧ (k:ℝ)*negC k x i ≤ 1.046) ∧
    0.6225 ≤ (k:ℝ)*negC k x (k-1) ∧
    (∀ i, i+1 < k → (k:ℝ)^2*(negC k x (i+1)-negC k x i) ≤ 0.186) ∧
    (k:ℝ)*negC k x 0 ≤ 0.86 ∧ (∑ i ∈ range k, negC k x i) ≤ endC k x := by
  let P := negC k x
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨⟨a,ak,al⟩,⟨b,bk,bu⟩⟩ := negC_extremes hk lo hi
  change 0.6225 ≤ (k:ℝ)*P a at al
  change (k:ℝ)*P b < 0.86 at bu
  have up (A : ℝ) (ah : A ≤ 0.86) (v : (k:ℝ)*P 0 ≤ A) (j : ℕ) (hj : j < k) : (k:ℝ)^2*P j ≤ k*A+0.186*j := by
    induction j with
    | zero => rw [Nat.cast_zero,mul_zero,add_zero,sq,mul_assoc];exact mul_le_mul_of_nonneg_left v kp.le
    | succ j ih =>
      have e := ih (by omega)
      have jk : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
      have ub : (k:ℝ)*P j ≤ 1.05 := by
        apply le_of_mul_le_mul_left _ kp
        linarith only [e,mul_le_mul_of_nonneg_left ah kp.le,jk,kp]
      have d : (k:ℝ)^2*(P (j+1)-P j) ≤ 0.186 := (step_bound hk lo hi hj).2 ub
      rw [Nat.cast_succ]
      linarith only [e,d]
  have dn (A : ℝ) (ap : 0 ≤ A) (j : ℕ) (v : A ≤ (k:ℝ)*P j) (i : ℕ)
      (ji : j ≤ i) (h : i < k) : A ≤ (k:ℝ)*P i := by
    induction i, ji using Nat.le_induction with
    | base => exact v
    | succ i _ ih =>
      have e := ih (by omega)
      have p := nonneg_of_mul_nonneg_right (ap.trans e) kp
      exact e.trans (mul_le_mul_of_nonneg_left ((step_bound hk lo hi h).1 p) kp.le)
  have t : (k:ℝ)*P 0 ≤ 0.86 := le_of_not_gt fun u =>
    (not_lt_of_ge (dn 0.86 (by norm_num) 0 u.le b (by omega) bk)) bu
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have s : 0.498 ≤ (k:ℝ)*P 0 := by
    by_contra! bad
    have u := sum_le_sum (s:=range k) fun i h =>
      mul_le_mul_of_nonneg_right (up 0.498 (by norm_num) bad.le i (mem_range.mp h))
        (Nat.cast_nonneg (α:=ℝ) (i+1))
    have id (i : ℕ) : ((k:ℝ)*0.498+0.186*i)*(↑(i+1:ℕ):ℝ) =
        ((k:ℝ)*0.498-0.186)*(↑(i+1:ℕ):ℝ)+0.186*(↑(i+1:ℕ):ℝ)^2 := by rw [Nat.cast_succ];ring
    simp_rw [id] at u
    simp only [mul_assoc,sum_add_distrib,←mul_sum,sum_first,squares] at u
    have g : 0.31125*((k:ℝ)+1) ≤ ∑ i ∈ range k, P i*(↑(i+1:ℕ):ℝ) :=
      (negC_mean hk lo hi).1
    linarith only [u,mul_le_mul_of_nonneg_left g (sq_nonneg (k:ℝ)),kp,sq_nonneg (k:ℝ),
      show 0 ≤ (k:ℝ)^3 by positivity]
  have B (i : ℕ) (h : i < k) : (k:ℝ)*P i ≤ 1.046 := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [up 0.86 le_rfl t i h, show (i:ℝ) ≤ k by exact_mod_cast h.le]
  have tot : ∑ i ∈ range k, P i ≤ endC k x := by
    let l := endC k x
    have a1 : 0.934 ≤ l := (endpoint_size hk lo hi).1
    have a2 : l ≤ 1 := (endpoint_size hk lo hi).2
    have j : dot (tailC k x) len = second (tailW k x) len := by
      unfold dot tailC mixed second
      simp_rw [add_mul,mul_assoc,←sq,sum_add_distrib,tilt_first (show 0 < x by linarith)
        (show 0 < k by omega),add_zero]
    have e := entry_sum (tailC k x) (fun i v => v*(↑(i+1:ℕ):ℝ))
    have id : second (tailW k x) len = -(∑ i ∈ range k, P i*(↑(i+1:ℕ):ℝ)) + l*((k:ℝ)+1) := by
      rw [←j]
      simpa only [P,l,negC,endC,neg_mul,sum_neg_distrib,neg_neg,Nat.cast_succ,dot,len] using e
    have lt : (k:ℝ)*P 0 ≤ l-0.14 := by
      by_contra! bad
      have m := sum_le_sum (s:=range k) fun i h =>
        mul_le_mul_of_nonneg_right (dn (l-0.14) (by linarith) 0 bad.le i (by omega) (mem_range.mp h))
          (Nat.cast_nonneg (α:=ℝ) (i+1))
      simp only [mul_assoc,←mul_sum,sum_first] at m
      have g : (∑ i ∈ range k, P i*(↑(i+1:ℕ):ℝ)) < (l-0.14)*((k:ℝ)+1)/2 := by
        linarith only [id,(second_size hk lo hi).1,lb,
          mul_le_mul_of_nonneg_right a2 (show 0 ≤ (k:ℝ)+1 by positivity)]
      linarith only [m,mul_lt_mul_of_pos_left g kp]
    have u := sum_le_sum (s:=range k) fun i h => (up (l-0.14) (by linarith) lt i (mem_range.mp h)).trans
      (show (k:ℝ)*(l-0.14)+0.186*i ≤ k*(l-0.14)+0.186*(↑(i+1:ℕ):ℝ) by rw [Nat.cast_succ];linarith)
    rw [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_first] at u
    change _ ≤ l
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos kp)
    linarith only [u,mul_le_mul_of_nonneg_right lb kp.le,kp]
  exact ⟨fun i h => ⟨dn 0.498 (by norm_num) 0 s i (by omega) h,B i h⟩,
    dn 0.6225 (by norm_num) a al (k-1) (by omega) (by omega),
    fun i h => (step_bound hk lo hi h).2 ((B i (by omega)).trans (by norm_num)),t,tot⟩

end SharpT.Frontier.Nine.Ordering.Support.Middle
