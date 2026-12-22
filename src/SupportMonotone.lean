import SupportMesh
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def mass (k : ℕ) (z : ℝ) := ∑ i ∈ range k, z^(i+1)

lemma compare_mass {a b : ℝ} (kp : 0 < k) (_ap : 0 ≤ a) (bp : 0 ≤ b)
    (h : mass k a ≤ mass k b) : a ≤ b := by
  by_contra! t
  have m := sum_lt_sum_of_nonempty (show (range k).Nonempty from ⟨0,mem_range.mpr kp⟩)
    (fun i _ => pow_lt_pow_left₀ t bp (Nat.succ_ne_zero i))
  exact (not_lt_of_ge h) m

lemma root_mono {z : ℝ} (kp : 0 < k) (xp : 0 < x) (h : x ≤ z) :
    x/L x k ≤ z/L z k := by
  have zp := xp.trans_le h
  exact compare_mass kp (div_pos xp (lp xp kp)).le (div_pos zp (lp zp kp)).le
    (by unfold mass;rw [power_total xp kp,power_total zp kp];exact h)

lemma log_ratio (kp : 0 < k) (xp : 0 < x) :
    dg x k = log ((x/L x k)/(x/L x (k+1))) := by
  rw [log_div (div_pos xp (lp xp kp)).ne' (div_pos xp (lp xp (Nat.succ_pos k))).ne',
    log_div xp.ne' (lp xp kp).ne',log_div xp.ne' (lp xp (Nat.succ_pos k)).ne']
  unfold dg g;ring

theorem gap_mono {z : ℝ} (kp : 0 < k) (xp : 0 < x) (u : x ≤ z) :
    dg x k ≤ dg z k := by
  have zp := xp.trans_le u
  let a := x/L x k
  let b := x/L x (k+1)
  let c := z/L z k
  let d := z/L z (k+1)
  have ap : 0 < a := div_pos xp (lp xp kp)
  have bp : 0 < b := div_pos xp (lp xp (Nat.succ_pos k))
  have cp : 0 < c := div_pos zp (lp zp kp)
  have dp : 0 < d := div_pos zp (lp zp (Nat.succ_pos k))
  have ba : b ≤ a := div_le_div_of_nonneg_left xp.le (lp xp kp) (grow xp kp).le
  have bd : b ≤ d := root_mono (Nat.succ_pos k) xp u
  let r := d/b
  have rp : 1 ≤ r := (one_le_div bp).mpr bd
  have e : b*r=d := mul_div_cancel₀ _ bp.ne'
  have j : mass k a - mass k b = b^(k+1) := by
    have w : mass (k+1) b = x := power_total xp (Nat.succ_pos k)
    rw [mass,sum_range_succ] at w
    have h : mass k a = x := power_total xp kp
    unfold mass at h ⊢
    linarith only [w,h]
  have v : mass k (a*r) - mass k (b*r) ≤ (mass k a - mass k b)*r^(k+1) := by
    unfold mass
    rw [←sum_sub_distrib,←sum_sub_distrib,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_pow,mul_pow,←sub_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rp (by have := mem_range.mp hi;omega))
      (sub_nonneg.mpr (pow_le_pow_left₀ bp.le ba _))
  have w : mass k d + d^(k+1) = z := by
    rw [mass,←sum_range_succ]
    exact power_total zp (Nat.succ_pos k)
  rw [e,j,←mul_pow,e] at v
  have y : a*r ≤ c := compare_mass kp (mul_nonneg ap.le (zero_le_one.trans rp)) cp.le
    (by have m : mass k c=z := power_total zp kp;linarith only [m,v,w])
  rw [log_ratio kp xp,log_ratio kp zp]
  apply log_le_log (div_pos ap bp)
  change a/b ≤ c/d
  rw [le_div_iff₀ dp,div_mul_eq_mul_div, mul_div_assoc]
  exact y

end SharpT.Frontier.Nine.Ordering.Support.Middle
