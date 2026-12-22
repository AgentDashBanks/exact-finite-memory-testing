import Frontier.IntHeight
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {a p q r : ℝ}
lemma root_fit (hk : 0<k) (hp : 0<p) (hq : 0<q) (ab : p+q=1)
    (hx : p*x=q) (hr : q<r) (e : (1-r)*r^k=p*q^k) : p*L x k=r := by
  have xp : 0<x := pos_of_mul_pos_right (by rwa [hx]) hp.le
  have rp := hq.trans hr
  have z : q/r < 1 := (div_lt_one rp).mpr hr
  have t : AnyWindow.total x (r/p) k=r/p := by
    unfold AnyWindow.total
    rw [show x/(r/p)=q/r by rw [←hx];field_simp;ring]
    apply mul_right_cancel₀ (sub_ne_zero.mpr z.ne)
    rw [geom_sum_mul,div_pow]
    field_simp
    linear_combination -r*e - r*r^k*ab
  have y := (specL xp hk).2
  rcases lt_trichotomy (L x k) (r/p) with l|l|l
  · linarith only [dec xp (lp xp hk) l.le k,t,y,l]
  · rw [l,mul_div_cancel₀ _ hp.ne']
  · linarith only [dec xp (div_pos rp hp) l.le k,t,y,l]

lemma tiny (hk : 5≤k) (e : ((k:ℝ)+1)*q=1) (hq : 0<q) (hp : 0<p) (ph : p≤1) :
    ((k:ℝ)+1)*(p*q^k) ≤ 0.008 := by
  have l : (5:ℝ)≤k := by exact_mod_cast hk
  have u : q ≤ 1/6 := by nlinarith
  have b := pow_le_pow_of_le_one hq.le (show q≤1 by linarith) hk
  have d := pow_le_pow_left₀ hq.le u 4
  have a : p*q^k ≤ q*(1/6)^4 := by
    apply le_trans (mul_le_of_le_one_left (by positivity : 0≤q^k) ph)
    apply b.trans
    rw [show q^5=q*q^4 by ring]
    exact mul_le_mul_of_nonneg_left d hq.le
  apply le_trans (mul_le_mul_of_nonneg_left a (by positivity : 0≤(k:ℝ)+1))
  rw [←mul_assoc,e]
  norm_num

lemma root_near (hk : 5≤k) (ha : 0<a) (tiny : ((k:ℝ)+1)*a ≤ 0.008) :
    ∃ r : ℝ, 1-1.01*a ≤ r ∧ r<1 ∧ (1-r)*r^k=a := by
  have v : a ≤ 0.008 := by nlinarith [show (0:ℝ)≤k by positivity]
  let u := 1-1.01*a
  have lo : (1-u)*u^k ≥ a := by
    have h := one_add_mul_le_pow (show -2≤ -(1.01*a) by linarith) k
    rw [←sub_eq_add_neg] at h
    change _ ≤ (1-(1-1.01*a))*(1-1.01*a)^k
    have b : 0.991 ≤ (1-1.01*a)^k := by linarith only [h,tiny,ha]
    nlinarith
  have t : u ≤ 1 := by unfold u;linarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' t
    (show ContinuousOn (fun w : ℝ => (1-w)*w^k) (Set.Icc u 1) by fun_prop)
    (show a ∈ Set.Icc _ _ from ⟨by simp;exact ha.le,lo⟩)
  exact ⟨r,hr.1,lt_of_le_of_ne hr.2 (by intro hh;subst r;simp at he;linarith),he⟩

lemma root_control (ha : 0<a) (tiny : ((k:ℝ)+1)*a ≤ 0.008)
    (l : 1-1.01*a ≤ r) (h : r<1) :
    0<r ∧ (k:ℝ)*((1-r)/r)<1 ∧ -log r / (1-k*((1-r)/r)) < 1.03*a ∧
    -log r < 1.02*a := by
  have m := show (0:ℝ)≤k by positivity
  have v : a ≤ 0.008 := by nlinarith
  have rp : 0<r := by linarith
  have g : 0.991 ≤ r-k*(1-r) := by nlinarith
  have u : (k:ℝ)*((1-r)/r)<1 := by rw [←mul_div_assoc,div_lt_iff₀ rp];linarith
  have b := log_le_sub_one_of_pos (inv_pos.mpr rp)
  rw [log_inv,←one_div] at b
  have d := (le_div_iff₀ rp).mp (show -log r+1 ≤ 1/r by linarith)
  refine ⟨rp,u,?_,?_⟩
  · rw [div_lt_iff₀ (sub_pos.mpr u)]
    apply lt_of_mul_lt_mul_right _ rp.le
    rw [mul_assoc (1.03*a),sub_mul,mul_assoc (k:ℝ),div_mul_cancel₀ _ rp.ne',one_mul]
    nlinarith only [d,l,ha,mul_le_mul_of_nonneg_left g ha.le]
  · apply lt_of_mul_lt_mul_right _ rp.le
    nlinarith only [d,l,ha,mul_le_mul_of_nonneg_left l ha.le,mul_le_mul_of_nonneg_left v ha.le]

end SharpT.Frontier.Integers
