import ShiftResult
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
def chargeLo (k : ℕ) (x : ℝ) := (1 - 1.01*(1/(1+x)))/dg x k
def chargeHi (k : ℕ) (x : ℝ) := (1.01 - 1/(1+x))/dg x k

lemma prices (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) :
    let q := 1/(1+x)
    let a := (1-q)*q^k
    chargeLo k x*a ≤ slope x k ∧ slope x k ≤ chargeHi k x*a := by
  have h4 := hk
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
  change a ≤ r ∧ r ≤ 1.01*a ∧ _ at p0
  change a*q ≤ r-df x k ∧ r-df x k ≤ 1.01*(a*q) ∧ _ at p1
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  change (1-1.01*q)/dg x k*a ≤ df x k/dg x k ∧ df x k/dg x k ≤ (1.01-q)/dg x k*a
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right dp,
    div_le_div_iff_of_pos_right dp]
  constructor
  · rw [sub_mul,one_mul,mul_assoc,mul_comm q]
    exact sub_le_iff_le_add.mpr (p0.1.trans (sub_le_iff_le_add'.mp p1.2.1))
  · rw [sub_mul,mul_comm q]
    exact le_sub_iff_add_le.mpr ((le_sub_iff_add_le'.mp p1.1).trans p0.2.1)

def RowCosts (x : ℝ) (k d : ℕ) : Prop :=
  let q := 1/(1+x)
  (∀ m, 0 < m → m < k → ∃ R h : ℝ, 0 < R ∧ 0 ≤ h ∧
    R ≤ 1+h+h^2/2+h^3/6 ∧ chargeHi k x*h ≤ (1+x)^(k-m)-1.01 ∧
    RowPass x k d (compareRow R (headRow m) 1 (headRow k))) ∧
  ∃ T : ℝ, 0 ≤ T ∧ 1.03*(1+q*T) ≤ chargeLo k x*T ∧
    RowPass x k d (compareRow 1 (pinRow (k+1)) T (headRow (k+1)))

lemma fees (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (test : RowCosts x k d) : CostRows x k d := by
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  let q := 1/(1+x)
  let a := (1-q)*q^k
  have qp : 0 < q := by unfold q; positivity
  have qh : q ≤ 1/5 := (div_le_div_iff₀ (by positivity : 0 < 1+x) (by norm_num : (0:ℝ)<5)).mpr
    (by linarith)
  have ap : 0 ≤ a := mul_nonneg (by linarith) (by positivity)
  have sp : 0 ≤ slope x k := div_nonneg
    (sub_nonneg.mpr (log_le_log (lp (inv_pos.mpr xp) kp) (grow (inv_pos.mpr xp) kp).le))
    (sub_nonneg.mpr (log_le_log (lp xp kp) (grow xp kp).le))
  obtain ⟨low,high⟩ := prices hk lo
  obtain ⟨r,T,tn,b,t⟩ := test
  refine ⟨sp,?_,T,tn,t,?_⟩
  · intro m mp mk
    obtain ⟨R,h,rp,hn,z,u,w⟩ := r m mp mk
    refine ⟨R,w,?_⟩
    have e : log R ≤ h := (log_le_iff_le_exp rp).mpr (z.trans (Bridge.taylor h))
    have id : a*(1+x)^(k-m) = (1-q)*q^m := by
      unfold a
      rw [←Nat.sub_add_cancel mk.le,pow_add, Nat.add_sub_cancel,show q^(k-m)*q^m=q^m*q^(k-m) by ring]
      have p : q*(1+x)=1 := one_div_mul_cancel (by positivity)
      rw [mul_assoc, mul_assoc,←mul_pow,p,one_pow,mul_one]
    change slope x k*log R ≤ (1-q)*q^m-1.01*a
    apply (mul_le_mul_of_nonneg_left e sp).trans
    apply (mul_le_mul_of_nonneg_right high hn).trans
    change chargeHi k x*a*h ≤ _
    linarith only [id,mul_le_mul_of_nonneg_left u ap]
  have w : 0 < 1+q*T := by positivity
  have v := log_le_sub_one_of_pos (inv_pos.mpr w)
  rw [log_inv] at v
  have lb : q*T/(1+q*T) ≤ log (1+q*T) := by
    rw [show q*T/(1+q*T) = 1-(1+q*T)⁻¹ by field_simp]
    linarith only [v]
  change 1.03*(a*q) ≤ slope x k*log (1+q*T)
  apply le_trans _ (mul_le_mul_of_nonneg_left lb sp)
  apply le_trans _ (mul_le_mul_of_nonneg_right low (div_nonneg (mul_nonneg qp.le tn) w.le))
  change 1.03*(a*q) ≤ chargeLo k x*a*(q*T/(1+q*T))
  rw [←mul_div_assoc (chargeLo k x*a) (q*T),le_div_iff₀ w]
  change 1.03*(1+q*T) ≤ chargeLo k x*T at b
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg ap qp.le)]

end SharpT.Frontier.Nine.Ordering.Support.Shift


