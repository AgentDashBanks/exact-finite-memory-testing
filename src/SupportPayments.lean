import SupportSlope
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma tail_ratio (hk : 200 ≤ k) (rat : CloseRatio k (1+16/(k:ℝ)) y)
    (p : ∀ i, 0 < y i) (i j : ℕ) (a : i ≤ j+k+1) (b : j ≤ i+k+1) :
    y i ≤ 1.1*y j := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have u : 16/(k:ℝ) ≤ 0.1 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
  exact (rat i j a b).trans (mul_le_mul_of_nonneg_right (by linarith) (p j).le)

lemma short_log (hk : 200 ≤ k) (rat : CloseRatio k (1+16/(k:ℝ)) y)
    (p : ∀ i, 0 < y i) {m : ℕ} (mp : 0 < m) (mk : m < k) :
    log (older y 0 k / older y 0 m) ≤ 1.1*(↑(k-m:ℕ):ℝ)/m := by
  have v := older_pos p mp
  have a : (m:ℝ) * (older y 0 k - older y 0 m) ≤ 1.1*(↑(k-m:ℕ):ℝ)*older y 0 m := by
    have h : older y 0 k - older y 0 m = ∑ j ∈ Ico m k, y (j+1) := by
      simp only [older,zero_add,sum_Ico_eq_sub _ mk.le]
    rw [h,mul_sum]
    apply le_trans (b:=∑ _j ∈ Ico m k, 1.1*older y 0 m)
    · refine sum_le_sum fun j hj => ?_
      have := mem_Ico.mp hj
      rw [show (m:ℝ)*y (j+1) = ∑ _i ∈ range m, y (j+1) by simp,older,mul_sum]
      exact sum_le_sum fun i hi => tail_ratio hk rat p _ _ (by omega)
        (by have := mem_range.mp hi;omega)
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul];ring_nf;exact le_rfl
  apply (log_le_sub_one_of_pos (div_pos (older_pos p (show 0 < k by omega)) v)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ v,add_mul,div_mul_eq_mul_div,←sub_le_iff_le_add,
    le_div_iff₀ (by positivity : (0:ℝ)<m)]
  linarith only [a]

lemma short_payment (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (rat : CloseRatio k (1+16/(k:ℝ)) y) (p : ∀ i, 0 < y i) {m : ℕ}
    (mp : 0 < m) (mk : m < k) :
    let q := 1/(1+x)
    slope x k*log (older y 0 k/older y 0 m) ≤ (1-q)*q^m-1.01*((1-q)*q^k) := by
  let q := 1/(1+x)
  let a := (1-q)*q^k
  let j := k-m
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have qp : 0 < q := by unfold q;positivity
  have qq : q < 1 := (div_lt_one (by linarith : 0 < 1+x)).mpr (by linarith)
  have ap : 0 < a := mul_pos (sub_pos.mpr qq) (pow_pos qp k)
  have jp : 0 < j := by unfold j;omega
  have u := short_power hk lo j jp (by unfold j;omega)
  have sub : (k:ℝ)-j = m := by unfold j;rw [Nat.cast_sub mk.le];ring
  rw [sub] at u
  have e : (1-q)*q^m = a*(1+x)^j := by
    unfold a
    rw [show k=m+j by unfold j;omega,pow_add,mul_assoc, mul_assoc,←mul_pow]
    have w : q*(1+x) = 1 := one_div_mul_cancel (by positivity)
    rw [w,one_pow,mul_one]
  have big : 200 ≤ (1+x)^j := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) jp)
    rw [pow_one];linarith
  have s : 0.4*(k:ℝ)^2*a ≤ slope x k ∧ slope x k ≤ 0.6*(k:ℝ)^2*a := tail_slope hk lo hi
  change _ ≤ (1-q)*q^m-1.01*a
  rw [e]
  apply (mul_le_mul_of_nonneg_left (short_log hk rat p mp mk)
    ((by positivity : 0 ≤ 0.4*(k:ℝ)^2*a).trans s.1)).trans
  change slope x k*(1.1*(j:ℝ)/m) ≤ _
  apply (mul_le_mul_of_nonneg_right s.2 (by positivity : 0 ≤ 1.1*(j:ℝ)/m)).trans
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<m)]
  linarith only [mul_le_mul_of_nonneg_left u ap.le,
    mul_le_mul_of_nonneg_right big (show 0 ≤ a*m by positivity),
    show 0 ≤ a*m by positivity]

lemma long_payment (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (rat : CloseRatio k (1+16/(k:ℝ)) y) (p : ∀ i, 0 < y i) :
    let q := 1/(1+x)
    1.03*((1-q)*q^k*q) ≤ slope x k*log (1+q*y (k+2)/older y 0 (k+1)) := by
  let q := 1/(1+x)
  let a := (1-q)*q^k
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have qp : 0 < q := by unfold q;positivity
  have qq : q < 1 := (div_lt_one (by linarith : 0 < 1+x)).mpr (by linarith)
  have ap : 0 < a := mul_pos (sub_pos.mpr qq) (pow_pos qp k)
  have h : older y 0 (k+1) ≤ ((k:ℝ)+1)*(1.1*y (k+2)) := by
    rw [←Nat.cast_succ,show (↑(k+1:ℕ):ℝ)*(1.1*y (k+2)) =
      ∑ _i ∈ range (k+1), 1.1*y (k+2) by rw [sum_const,card_range,nsmul_eq_mul]]
    exact sum_le_sum fun i u => tail_ratio hk rat p _ _ (by have := mem_range.mp u;omega) (by omega)
  have hp := older_pos p (Nat.succ_pos k)
  have vp : 1.03*q < 0.4*(k:ℝ)^2 := by nlinarith
  have ratio : 1.03/(0.4*(k:ℝ)^2-1.03*q) ≤ y (k+2)/older y 0 (k+1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr vp) hp]
    have b : 1.03*((k:ℝ)+1)*1.1 ≤ 0.4*(k:ℝ)^2-1.03*q := by nlinarith
    linarith only [h,mul_le_mul_of_nonneg_left b (p (k+2)).le]
  have c := long_ratio qp vp ratio
  have s : 0.4*(k:ℝ)^2*a ≤ slope x k := (tail_slope hk lo hi).1
  have l : 0 ≤ log (1+q*(y (k+2)/older y 0 (k+1))) := log_nonneg
    (le_add_of_nonneg_right (mul_nonneg qp.le (div_nonneg (p _).le hp.le)))
  change 1.03*(a*q) ≤ slope x k*log (1+q*y (k+2)/older y 0 (k+1))
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right s l)
  linarith only [mul_le_mul_of_nonneg_left c ap.le]

end SharpT.Frontier.Nine.Ordering.Support
