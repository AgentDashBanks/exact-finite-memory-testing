import SupportBrackets
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def cubic (t : ℝ) := t-t^2/2+t^3/3

lemma pos_of_deriv {F D : ℝ → ℝ} (h : ∀ t, 0 ≤ t → HasDerivAt F (D t) t)
    (p : ∀ t, 0 ≤ t → 0 ≤ D t) (z : F 0 = 0) {t : ℝ} (tp : 0 ≤ t) : 0 ≤ F t := by
  rw [←z]
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (fun y m => (h y m).continuousAt.continuousWithinAt)
    (fun y m => (h y (interior_subset m)).differentiableAt.differentiableWithinAt) _ Set.left_mem_Ici tp tp
  intro y m
  have yp : 0 ≤ y := interior_subset m
  rw [(h y yp).deriv]
  exact p y yp

theorem log_bracket {t : ℝ} (tp : 0 ≤ t) :
    cubic t-t^4/4 ≤ log (1+t) ∧ log (1+t) ≤ cubic t := by
  have dc (y : ℝ) : HasDerivAt cubic (1-y+y^2) y := by
    convert ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 2).div_const 2)).add
      (((hasDerivAt_id' y).pow 3).div_const 3) using 1
    norm_num
  have dl (y : ℝ) (p : 0 ≤ y) :
      HasDerivAt (fun u => log (1+u)) (1/(1+y)) y :=
    ((hasDerivAt_id' y).const_add 1).log (by linarith)
  constructor
  · apply sub_nonneg.mp
    refine pos_of_deriv (F:=fun y => log (1+y)-(cubic y-y^4/4))
      (D:=fun y => y^4/(1+y)) ?_ (fun y p => by positivity) (by norm_num [cubic]) tp
    intro y p
    convert (dl y p).sub ((dc y).sub (((hasDerivAt_id' y).pow 4).div_const 4)) using 1
    norm_num
    field_simp
    ring
  apply sub_nonneg.mp
  refine pos_of_deriv (F:=fun y => cubic y-log (1+y))
    (D:=fun y => y^3/(1+y)) ?_ (fun y p => by positivity) (by norm_num [cubic]) tp
  intro y p
  convert (dc y).sub (dl y p) using 1
  field_simp
  ring

lemma log_gap_bounds {z T S : ℝ} (kp : 0 < k) (zp : 0 < z)
    (tl : T ≤ z/L z k) (sh : z/L z (k+1) ≤ S)
    (sp : 0 < S) (t : S ≤ T) :
    cubic (T/S-1)-(T/S-1)^4/4 ≤ dg z k := by
  have r := log_bracket (sub_nonneg.mpr ((one_le_div sp).mpr t))
  rw [show 1+(T/S-1) = T/S by ring] at r
  rw [log_ratio kp zp]
  exact r.1.trans (log_le_log (div_pos (sp.trans_le t) sp)
    ((div_le_div_of_nonneg_right tl sp.le).trans (div_le_div_of_nonneg_left
      (div_pos zp (lp zp kp)).le (div_pos zp (lp zp (Nat.succ_pos k))) sh)))

lemma log_gap_top {z T S : ℝ} (kp : 0 < k) (zp : 0 < z)
    (th : z/L z k ≤ T) (sl : S ≤ z/L z (k+1)) (sp : 0 < S) :
    dg z k ≤ cubic (T/S-1) := by
  have t : S ≤ T := sl.trans ((div_le_div_of_nonneg_left zp.le (lp zp kp) (grow zp kp).le).trans th)
  have r := log_bracket (sub_nonneg.mpr ((one_le_div sp).mpr t))
  rw [show 1+(T/S-1) = T/S by ring] at r
  rw [log_ratio kp zp]
  exact (log_le_log (div_pos (div_pos zp (lp zp kp)) (div_pos zp (lp zp (Nat.succ_pos k))))
    ((div_le_div_of_nonneg_left (div_pos zp (lp zp kp)).le sp sl).trans (div_le_div_of_nonneg_right th sp.le))).trans r.2

end SharpT.Frontier.Nine.Ordering.Support.Middle
