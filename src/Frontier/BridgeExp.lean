import Frontier.Mesh
import Frontier.BridgeRaw
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

lemma taylor (t : ℝ) : 1+t+t^2/2+t^3/6 ≤ exp t := by
  let J := fun y : ℝ => exp y - (1+y+y^2/2+y^3/6)
  let K := fun y : ℝ => exp y - (1+y+y^2/2)
  have j (y : ℝ) : HasDerivAt J (K y) y := by
    have i := hasDerivAt_id' y
    convert (hasDerivAt_exp y).sub (((i.const_add 1).add ((i.pow 2).div_const 2)).add
      ((i.pow 3).div_const 6)) using 1
    unfold K; norm_num; ring
  have k (y : ℝ) : HasDerivAt K (exp y-(1+y)) y := by
    have i := hasDerivAt_id' y
    convert (hasDerivAt_exp y).sub ((i.const_add 1).add ((i.pow 2).div_const 2)) using 1
    norm_num
  have c : ConvexOn ℝ Set.univ J := by
    apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (f':=K) (f'':=fun y => exp y-(1+y))
    · exact fun y _ => (j y).continuousAt.continuousWithinAt
    · exact fun y _ => (j y).hasDerivWithinAt
    · exact fun y _ => (k y).hasDerivWithinAt
    · intro y _; linarith [add_one_le_exp y]
  have q : HasDerivAt J 0 0 := by simpa [K] using j 0
  have h : 0 ≤ J t := by
    rcases lt_trichotomy t 0 with a|a|a
    · have u := c.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ 0) a q
      rw [slope_def_field,div_le_iff₀ (by linarith)] at u
      linarith [show J 0=0 by simp [J]]
    · simp [a,J]
    have u := c.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ t) a q
    rw [slope_def_field,le_div_iff₀ (by linarith)] at u
    linarith [show J 0=0 by simp [J]]
  exact sub_nonneg.mp h

def val (n : ℕ) := (n:ℝ)/D
def unbias (n : ℕ) := val n - 4
lemma dp : (0:ℝ)<D := by norm_num [D]
lemma valpos (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg n) dp.le
lemma scale_pos : (0:ℝ)<scale := by unfold scale; push_cast; have := dp; positivity
theorem exponential (y : ℕ) :
    ((cube y:ℝ)/scale)^64 ≤ exp (unbias y) := by
  let s := unbias y / 64
  have a : (cube y:ℝ)/scale = 1+s+s^2/2+s^3/6 := by
    unfold s unbias val cube scale D
    push_cast
    ring
  have b : exp (unbias y) = exp s ^ 64 := by
    rw [← exp_nat_mul]; unfold s; push_cast; ring_nf
  rw [b]
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) scale_pos.le)
    (a.le.trans (taylor s)) 64

end SharpT.Frontier.Nine.Bridge
