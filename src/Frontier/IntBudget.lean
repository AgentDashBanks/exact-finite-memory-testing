import Frontier.IntBig
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {a p q coef : ℝ}
def slope (m : ℕ) (a coef : ℝ) := coef*a*((m:ℝ)+2)^2
def fee (m : ℕ) := 1/(m:ℝ)
def prize (m : ℕ) := 1/((m:ℝ)+2)^2

lemma terms (hm : 4≤m) :
    -row (m+1) (m+1:ℝ) m < fee m ∧
    ((m:ℝ)+2)*prize m < row (m+1) (m+1:ℝ) (m+2) := by
  have g : (4:ℝ)≤m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := by linarith
  have z : shift (m+1) (m+1:ℝ)=0 := by simp [shift]
  have l := Real.log_lt_sub_one_of_pos (show 0<((m:ℝ)+1)/m by positivity)
    (by rw [ne_eq,div_eq_iff mp.ne'];linarith)
  have u := Real.log_lt_sub_one_of_pos (show 0<((m:ℝ)+1)/(m+2) by positivity)
    (by rw [ne_eq,div_eq_iff (by positivity : (m:ℝ)+2≠0)];linarith)
  rw [log_div (by positivity) mp.ne'] at l
  rw [log_div (by positivity) (by positivity)] at u
  unfold row fee prize
  rw [z];push_cast
  constructor
  · field_simp at l ⊢
    linarith
  · have ep : (0:ℝ)<m+2 := by positivity
    have eu := (lt_div_iff₀ ep).mp (show log (m+1:ℝ)-log (m+2:ℝ)+1 < (m+1:ℝ)/(m+2) by linarith)
    rw [mul_zero,add_zero,←mul_div_assoc, mul_one,div_lt_iff₀ (pow_pos ep 2)]
    nlinarith only [mul_lt_mul_of_pos_right eu ep]

lemma pows (hq : 0<q) (qp : q≤1) (hp : 0<p)
    (e : ((m:ℝ)+2)*q=1) (eq : a=p*q^(m+1)) (h : i+n≤m+1) :
    a*((m:ℝ)+2)^n ≤ p*q^i := by
  rw [eq]
  have l := pow_le_pow_of_le_one hq.le qp h
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l hp.le)
    (by positivity : 0≤((m:ℝ)+2)^n))
  rw [pow_add,←mul_assoc, mul_assoc,←mul_pow,mul_comm q,e,one_pow,mul_one]

lemma algebra {y : ℝ} (hy : 4≤y) (hl : coef≤1.04) :
    1.02+coef*(y+2)^2*(1/y)/2 < y+2 ∧
    1.02+coef*(y+2)^2*(11/12) < (y+2)^2 ∧
    1.02+coef*(y+2)^2*((y+1)/2+1/4) < (y+2)^3 := by
  have yp : 0<y := by linarith
  have u := mul_le_mul_of_nonneg_right hl (sq_nonneg (y+2))
  refine ⟨?_,?_,?_⟩
  · field_simp
    rw [div_lt_iff₀ (by positivity : 0<y*2)]
    nlinarith [sq_nonneg (y-4)]
  · nlinarith [sq_nonneg (y-4)]
  · have z : 36 ≤ (y+2)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right u (by linarith : 0≤(y+1)/2+1/4),
      mul_le_mul_of_nonneg_right hy (sq_nonneg (y+2)),z]

lemma charge_short (hm : 4≤m) (hi : 0 < i) (il : i<m) :
    (i+1=m → fees m (m+1:ℝ) (fee m) i ≤ 11/12) ∧
    fees m (m+1:ℝ) (fee m) i ≤ (m+1:ℝ)/2+1/4 := by
  have g : (4:ℝ)≤m := by exact_mod_cast hm
  have a : (1:ℝ) ≤ i := by exact_mod_cast hi
  have l : 1/(m:ℝ)≤1/4 := one_div_le_one_div_of_le (by norm_num) g
  have ip : (0:ℝ) < i := by linarith
  have z : shift (m+1) (m+1:ℝ)=0 := by simp [shift]
  unfold fees row fine fee
  rw [z,if_pos il]
  constructor
  · intro h
    have b : (i:ℝ)+1=m := by exact_mod_cast h
    have c := log_le_sub_one_of_pos (show 0<((m:ℝ)+1)/i by positivity)
    rw [log_div (by positivity) ip.ne'] at c
    have d : ((m:ℝ)+1)/i ≤ 5/3 := by rw [div_le_iff₀ ip];linarith
    apply max_le <;> linarith
  have c := log_le_sub_one_of_pos (show 0<((m:ℝ)+1)/2 by positivity)
  rw [log_div (by positivity) (by norm_num)] at c
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  apply max_le <;> linarith [log_nonneg a]

end SharpT.Frontier.Integers
