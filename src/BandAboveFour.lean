import BandRegion
import BandJoin
import BandSmall4
import BandSmall5
import BandSmall6
import BandSmall7
import BandSmall8
import BandSmall9
import BandSmall10
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck.Small
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

open Filter Topology Middle

theorem all_small (hk : 4 ≤ k) (kh : k ≤ 10) : Cover k (8192*k) (8192*(k+1)) := by
  interval_cases k
  · exact cover4
  · exact cover5
  · exact cover6
  · exact cover7
  · exact cover8
  · exact cover9
  · exact cover10

theorem above_four {p : ℝ} (l : 4/5 ≤ p) (u : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  by_cases b : 11/12 ≤ p
  · exact high b u
  have den : 0 < 1-p := by linarith
  let x := p/(1-p)
  let k := ⌊x⌋₊
  have a : 4 ≤ x := (le_div_iff₀ den).mpr (by linarith)
  have kp : 4 ≤ k := Nat.le_floor (by norm_num;exact a)
  have lo : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hi : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have xp : x < 11 := (div_lt_iff₀ den).mpr (by linarith)
  have kh : k ≤ 10 := Nat.le_of_lt_succ ((Nat.floor_lt (by linarith : 0 ≤ x)).mpr (by norm_num;exact xp))
  have odds : x*(1-p) = p := div_mul_cancel₀ p den.ne'
  change exponent p = prediction x k
  exact from_certificate (by linarith) u odds kp lo hi.le
    (of_cover kp kh lo hi (all_small kp kh))

theorem above_four_limit {p : ℝ} (l : 4/5 ≤ p) (u : p < 1) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop
      (𝓝 (prediction (p/(1-p)) ⌊p/(1-p)⌋₊)) := by
  rw [←above_four l u]
  have den : 0 < 1-p := by linarith
  exact machine_limit (by linarith) u (div_mul_cancel₀ p den.ne')
    ((le_div_iff₀ den).mpr (by linarith))

#print axioms all_small
#print axioms above_four
#print axioms above_four_limit
#check above_four
end SharpT.Frontier.Nine.Ordering.Support.BandCheck.Small
