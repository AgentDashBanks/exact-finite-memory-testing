import SupportRootGap
import SupportVariation
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma tail_slope (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    let q := 1/(1+x)
    let a := (1-q)*q^k
    0.4*(k:ℝ)^2*a ≤ slope x k ∧ slope x k ≤ 0.6*(k:ℝ)^2*a := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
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
  have aq : a*q ≤ 0.01*a := by
    have b : q ≤ 0.01 := (div_le_iff₀ (by linarith : 0 < 1+x)).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_left b ap]
  change a ≤ r ∧ r ≤ 1.01*a ∧ _ at p0
  change a*q ≤ r-df x k ∧ r-df x k ≤ 1.01*(a*q) ∧ _ at p1
  obtain ⟨ll,uu⟩ := gap_scale hk lo hi
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  change 0.4*(k:ℝ)^2*a ≤ df x k / dg x k ∧ df x k / dg x k ≤ 0.6*(k:ℝ)^2*a
  rw [le_div_iff₀ dp,div_le_iff₀ dp]
  constructor
  · linear_combination p0.1 + p1.2.1 + 1.01*aq + 0.4*a*uu + 0.1899*ap
  have sign := mul_nonneg ap qp.le
  linear_combination p0.2.1 + p1.1 + sign + 0.6*a*ll + 0.154*ap

lemma short_power (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x)
    (j : ℕ) (jp : 0 < j) (jk : j < k) :
    (k:ℝ)^2 * j ≤ 1.1 * (1+x)^j * ((k:ℝ)-j) := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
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

end SharpT.Frontier.Nine.Ordering.Support
