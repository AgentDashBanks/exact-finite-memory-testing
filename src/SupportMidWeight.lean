import SupportMidCost
import SupportAverage
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def tailW (k : ℕ) (x : ℝ) (j : Fin (k+1)) : ℝ :=
  if j.val < k then (1-2.35/(k:ℝ))*coeff k x (k+1) j else 0

lemma weight_sign (hk : 60 ≤ k) (xp : 0 < x) :
    (∀ j, 0 ≤ tailW k x j) ∧ 0 < tailW k x 0 ∧ tailW k x (Fin.last k) = 0 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have a : 0 < 1-2.35/(k:ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < k)).mpr (by linarith))
  have b := moment_pos xp (Nat.succ_pos k) k
  refine ⟨fun j => ?_,?_,by simp [tailW]⟩
  · unfold tailW
    split
    · exact mul_nonneg a.le (div_nonneg (raw_pos xp (by omega) _) b.le)
    exact le_rfl
  rw [tailW,if_pos (by simp;omega)]
  exact mul_pos a (div_pos (by simp [raw]) b)

lemma weight_local (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (rat : CloseRatio k (1+5.05/(k:ℝ)) y) (p : ∀ i, 0 < y i)
    (j : Fin (k+1)) (hj : j.val < k) (m : ℕ) (hm : m=k ∨ m=k+1) :
    tailW k x j ≤ coeff k x m j*
      (1-(log (y 0/y (j.val+1))+len j*(log x-g x m))/3) := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have kr : (0:ℝ) < k := by linarith
  have kp : 0 < k := by omega
  have xp : 0 < x := by linarith
  have sl : coeff k x (k+1) j ≤ coeff k x m j := by
    rcases hm with rfl|rfl
    · apply le_trans (div_le_div_of_nonneg_right (raw_short xp kp j hj)
        (moment_pos xp (Nat.succ_pos m) m).le)
      exact div_le_div_of_nonneg_left (raw_pos xp kp _) (moment_pos xp kp m) (moment_mono xp kp)
    exact le_rfl
  have l : log (y 0/y (j.val+1)) ≤ 5.05/(k:ℝ) := by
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
    linarith only [(gap_scale (by omega : 60 ≤ k) lo hi).2]
  rw [tailW,if_pos hj,mul_comm]
  refine mul_le_mul sl ?_ (sub_nonneg.mpr ((div_le_one kr).mpr (by linarith)))
    (div_nonneg (raw_pos xp (by omega) _) (moment_pos xp (by omega) k).le)
  rw [show 2.35/(k:ℝ) = (5.05/(k:ℝ)+2/(k:ℝ))/3 by ring]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add l u) (by norm_num)) _


lemma raw_long_bounds (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) : 0.966 ≤ raw k x (k+1) j ∧ raw k x (k+1) j ≤ 1 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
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
  have d : k*dg x k ≤ 0.034 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by linarith)
    linarith only [(gap_scale (by omega : 60 ≤ k) lo hi).2,lb]
  have jk : (j.val:ℝ) ≤ k := by exact_mod_cast (show j.val ≤ k by omega)
  linarith only [v,d,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j.val),
    mul_le_mul_of_nonneg_right jk dp.le]

lemma tail_cap (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) : tailW k x j*(k:ℝ)^2 ≤ 3 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have p := moment_pos xp (Nat.succ_pos k) k
  have m : 0.966 * (((k:ℝ)+1)*(k+2)/2) ≤ moment k x (k+1) := by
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
  · have a : 1-2.35/(k:ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have b : 0 ≤ coeff k x (k+1) j := div_nonneg (raw_pos xp (by omega) j) p.le
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left b a) (sq_nonneg _)).trans
    unfold coeff
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    nlinarith [mul_le_mul_of_nonneg_right (raw_long_bounds hk lo hi j).2 (sq_nonneg (k:ℝ))]
  simp

def TailOrder (x : ℝ) (k : ℕ) : Prop :=
  let w := tailW k x
  let r := rho w (mixed w (tiltE k x) len)
  (∀ i, i+1 < k → r (i+1) ≤ r i) ∧ 1/(20*(k:ℝ)) ≤ r (k-1)

lemma tail_remaining (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (test : TailOrder x k) : Remaining x k := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  obtain ⟨wp,w0,wz⟩ := weight_sign hk xp
  have band := band_of_coefficients (by omega : 11 ≤ k) lo (tailW k x) wp
    ⟨by linarith only [(gap_scale (by omega : 60 ≤ k) lo hi).1],wz,tail_cap hk lo hi,test⟩
  intro n inst u bit t tp v vp law
  have r := periodic_variation (by omega : 60 ≤ k) lo hi tp v vp u law
  have p (i : Fin n) := (reverse_strip tp v vp u law 0 i).1
  refine ⟨?_,?_,band_spectrum xp kp t v u bit _ wp w0 band ?_⟩
  · intro i _ m mp mk
    have pos := factorY_pos (k+2) tp v vp i
    dsimp only
    rw [history_window _ tp v i k (by omega),history_window _ tp v i m (by omega),
      mul_div_mul_left _ _ pos.ne']
    exact short_payment (by omega : 60 ≤ k) lo hi (r i) (p i) mp mk
  · intro i _
    have pos := factorY_pos (k+2) tp v vp i
    dsimp only
    rw [history_window _ tp v i (k+1) (by omega),history_entry _ tp v i (k+2) le_rfl,
      mul_left_comm (1/(1+x)),mul_div_mul_left _ _ pos.ne']
    exact long_payment (by omega : 60 ≤ k) lo hi (r i) (p i)
  intro i j
  rw [history_log tp dp v vp u bit]
  by_cases h : j.val < k
  · exact Or.inr (weight_local hk lo hi (average_variation hk lo hi tp v vp u law i) (p i) j h _ (by unfold sizes;split <;> simp))
  exact Or.inl (by simp [tailW,h])

theorem from_tail_order {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (test : TailOrder x k) : exponent p = prediction x k :=
  from_spectrum hp hp1 odds (by omega) lo hi (tail_remaining hk lo hi test)

lemma long_coeff (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) :
    1.83 ≤ (k:ℝ)^2*coeff k x (k+1) j ∧ (k:ℝ)^2*coeff k x (k+1) j ≤ 2.071 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have eq : ∑ i : Fin (k+1), len i = ((k:ℝ)+1)*(k+2)/2 := by
    have u := sum_first (k+1)
    rw [←Fin.sum_univ_eq_sum_range] at u
    simp only [Nat.cast_succ] at u
    unfold len
    rw [u];ring
  have a : 0.966 * (((k:ℝ)+1)*(k+2)/2) ≤ moment k x (k+1) := by
    rw [←eq,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (raw_long_bounds hk lo hi i).1
      (by unfold len;positivity)
  have b : moment k x (k+1) ≤ ((k:ℝ)+1)*(k+2)/2 := by
    rw [←eq]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (by unfold len;positivity)
      (raw_long_bounds hk lo hi i).2
  have p := moment_pos xp (Nat.succ_pos k) k
  obtain ⟨g,h⟩ := raw_long_bounds hk lo hi j
  unfold coeff
  rw [←mul_div_assoc,le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg (k:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))]

def tailC (k : ℕ) (x : ℝ) := mixed (tailW k x) (tiltE k x) len
def endC (k : ℕ) (x : ℝ) := tailC k x (Fin.last k)
def negC (k : ℕ) (x : ℝ) (i : ℕ) := -entry (tailC k x) i


end SharpT.Frontier.Nine.Ordering.Support.Middle
