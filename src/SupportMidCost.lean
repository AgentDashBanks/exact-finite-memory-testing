import SupportSpread
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma gap_scale (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    1.9 ≤ dg x k*(k:ℝ)^2 ∧ dg x k*(k:ℝ)^2 ≤ 2 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  obtain ⟨a,b⟩ := root_gap kp lo hi
  have c : 1.9*((k:ℝ)+1)*(k+2) ≤ 2*(k:ℝ)^2 := by nlinarith
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_left c dp.le]
  linarith only [b,mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma tail_slope (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    let q := 1/(1+x)
    let a := (1-q)*q^k
    0.4*(k:ℝ)^2*a ≤ slope x k ∧ slope x k ≤ 0.6*(k:ℝ)^2*a := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xl := lo
  have h4 : 4 ≤ k := by omega
  let q := 1/(1+x)
  let p := 1-q
  let a := p*q^k
  let r := -log p-f x k
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast h4
  have xp : 0 < x := by linarith
  have qp : 0 < q := by unfold q; positivity
  have qh : q ≤ 1/5 := (div_le_div_iff₀ (by positivity : 0 < 1+x) (by norm_num : (0:ℝ)<5)).mpr
    (by linarith)
  have hp : 0 < p := by unfold p; linarith
  have ap : 0 ≤ a := by unfold a; positivity
  have ab : p+q=1 := by unfold p;ring
  have hz : p*x⁻¹=q := by unfold p q;field_simp;ring
  have sm : ((k:ℝ)+2)*a ≤ 0.008 := uniform_small k q h4 qp.le qh
  have tiny : a ≤ 1/500 := by linarith only [sm,mul_le_mul_of_nonneg_right k4 ap]
  have p0 := pure_loss k p q x⁻¹ (by omega) hp qp ab hz qh (by
    change ((k:ℝ)+1)*a ≤ 0.008;linarith)
  have qa : a*q ≤ a := mul_le_of_le_one_right ap (by linarith)
  have p1 := pure_loss (k+1) p q x⁻¹ (by omega) hp qp ab hz qh (by
    rw [Nat.cast_succ,pow_succ,←mul_assoc p]
    change ((k:ℝ)+1+1)*(a*q) ≤ 0.008
    linarith only [sm,mul_le_mul_of_nonneg_left qa (show 0 ≤ (k:ℝ)+2 by positivity)])
  dsimp only at p0 p1
  rw [show -log p-log (L x⁻¹ (k+1)) = r-df x k by unfold r df f;ring,
    pow_succ,←mul_assoc p,Nat.cast_succ] at p1
  have aq : a*q ≤ 0.02*a := by
    have b : q ≤ 0.02 := (div_le_iff₀ (by linarith : 0 < 1+x)).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_left b ap]
  change a ≤ r ∧ r ≤ 1.01*a ∧ _ at p0
  change a*q ≤ r-df x k ∧ r-df x k ≤ 1.01*(a*q) ∧ _ at p1
  obtain ⟨ll,uu⟩ := gap_scale hk lo hi
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  change 0.4*(k:ℝ)^2*a ≤ df x k / dg x k ∧ df x k / dg x k ≤ 0.6*(k:ℝ)^2*a
  rw [le_div_iff₀ dp,div_le_iff₀ dp]
  constructor
  · linear_combination p0.1 + p1.2.1 + 1.01*aq + 0.4*a*uu + 0.1798*ap
  have sign := mul_nonneg ap qp.le
  linear_combination p0.2.1 + p1.1 + sign + 0.6*a*ll + 0.13*ap

lemma short_power (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x)
    (j : ℕ) (jp : 0 < j) (jk : j < k) :
    (k:ℝ)^2 * j ≤ 1.1 * (1+x)^j * ((k:ℝ)-j) := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  induction j, jp using Nat.le_induction with
  | base =>
    rw [pow_one,Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right lo (show 0 ≤ (k:ℝ)-1 by linarith)]
  | succ j jp ih =>
    have a := ih (by omega)
    have jl : (1:ℝ) ≤ j := by exact_mod_cast jp
    have u : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
    rw [pow_succ (1+x) j,Nat.cast_succ]
    have t : 2*((k:ℝ)-j) ≤ (1+x)*(k-(j+1)) := by
      nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ 1+x by linarith)
        (show 0 ≤ (k:ℝ)-(j+1) by linarith)]
    linarith only [a,mul_le_mul_of_nonneg_left jl (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left t (show 0 ≤ (1+x)^j by positivity)]

lemma tail_ratio (hk : 60 ≤ k) (rat : CloseRatio k (1+8.5/(k:ℝ)) y)
    (p : ∀ i, 0 < y i) (i j : ℕ) (a : i ≤ j+k+1) (b : j ≤ i+k+1) :
    y i ≤ 1.15*y j := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have u : 8.5/(k:ℝ) ≤ 0.15 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
  exact (rat i j a b).trans (mul_le_mul_of_nonneg_right (by linarith) (p j).le)

lemma short_log (hk : 60 ≤ k) (rat : CloseRatio k (1+8.5/(k:ℝ)) y)
    (p : ∀ i, 0 < y i) {m : ℕ} (mp : 0 < m) (mk : m < k) :
    log (older y 0 k / older y 0 m) ≤ 1.15*(↑(k-m:ℕ):ℝ)/m := by
  have v := older_pos p mp
  have a : (m:ℝ) * (older y 0 k - older y 0 m) ≤ 1.15*(↑(k-m:ℕ):ℝ)*older y 0 m := by
    have h : older y 0 k - older y 0 m = ∑ j ∈ Ico m k, y (j+1) := by
      simp only [older,zero_add,sum_Ico_eq_sub _ mk.le]
    rw [h,mul_sum]
    apply le_trans (b:=∑ _j ∈ Ico m k, 1.15*older y 0 m)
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

lemma short_payment (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (rat : CloseRatio k (1+8.5/(k:ℝ)) y) (p : ∀ i, 0 < y i) {m : ℕ}
    (mp : 0 < m) (mk : m < k) :
    let q := 1/(1+x)
    slope x k*log (older y 0 k/older y 0 m) ≤ (1-q)*q^m-1.01*((1-q)*q^k) := by
  let q := 1/(1+x)
  let a := (1-q)*q^k
  let j := k-m
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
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
  have big : 60 ≤ (1+x)^j := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) jp)
    rw [pow_one];linarith
  have s : 0.4*(k:ℝ)^2*a ≤ slope x k ∧ slope x k ≤ 0.6*(k:ℝ)^2*a := tail_slope hk lo hi
  change _ ≤ (1-q)*q^m-1.01*a
  rw [e]
  apply (mul_le_mul_of_nonneg_left (short_log hk rat p mp mk)
    ((by positivity : 0 ≤ 0.4*(k:ℝ)^2*a).trans s.1)).trans
  change slope x k*(1.15*(j:ℝ)/m) ≤ _
  apply (mul_le_mul_of_nonneg_right s.2 (by positivity : 0 ≤ 1.15*(j:ℝ)/m)).trans
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<m)]
  linarith only [mul_le_mul_of_nonneg_left u ap.le,
    mul_le_mul_of_nonneg_right big (show 0 ≤ a*m by positivity),
    show 0 ≤ a*m by positivity]

lemma long_payment (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (rat : CloseRatio k (1+8.5/(k:ℝ)) y) (p : ∀ i, 0 < y i) :
    let q := 1/(1+x)
    1.03*((1-q)*q^k*q) ≤ slope x k*log (1+q*y (k+2)/older y 0 (k+1)) := by
  let q := 1/(1+x)
  let a := (1-q)*q^k
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have qp : 0 < q := by unfold q;positivity
  have qq : q < 1 := (div_lt_one (by linarith : 0 < 1+x)).mpr (by linarith)
  have ap : 0 < a := mul_pos (sub_pos.mpr qq) (pow_pos qp k)
  have h : older y 0 (k+1) ≤ ((k:ℝ)+1)*(1.15*y (k+2)) := by
    rw [←Nat.cast_succ,show (↑(k+1:ℕ):ℝ)*(1.15*y (k+2)) =
      ∑ _i ∈ range (k+1), 1.15*y (k+2) by rw [sum_const,card_range,nsmul_eq_mul]]
    exact sum_le_sum fun i u => tail_ratio hk rat p _ _ (by have := mem_range.mp u;omega) (by omega)
  have hp := older_pos p (Nat.succ_pos k)
  have vp : 1.03*q < 0.4*(k:ℝ)^2 := by nlinarith
  have ratio : 1.03/(0.4*(k:ℝ)^2-1.03*q) ≤ y (k+2)/older y 0 (k+1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr vp) hp]
    have b : 1.03*((k:ℝ)+1)*1.15 ≤ 0.4*(k:ℝ)^2-1.03*q := by nlinarith
    linarith only [h,mul_le_mul_of_nonneg_left b (p (k+2)).le]
  have c := long_ratio qp vp ratio
  have s : 0.4*(k:ℝ)^2*a ≤ slope x k := (tail_slope hk lo hi).1
  have l : 0 ≤ log (1+q*(y (k+2)/older y 0 (k+1))) := log_nonneg
    (le_add_of_nonneg_right (mul_nonneg qp.le (div_nonneg (p _).le hp.le)))
  change 1.03*(a*q) ≤ slope x k*log (1+q*y (k+2)/older y 0 (k+1))
  rw [mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right s l)
  linarith only [mul_le_mul_of_nonneg_left c ap.le]


end SharpT.Frontier.Nine.Ordering.Support.Middle
