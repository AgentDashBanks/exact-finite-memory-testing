import StridePath
import BandLow
import BandAboveFour
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
open Real Finset Grade AnyWindow Middle
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
variable {k i : ℕ} {a b l u t x : ℝ}

open Filter Topology

theorem complete (span : Range 2981 3456) {p : ℝ} (hp : 1/2 < p) (hu : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  by_cases L : p ≤ 2981/3845
  · exact Midday.from_half hp L
  by_cases U : 4/5 ≤ p
  · exact BandCheck.Small.above_four U hu
  have den : 0 < 1-p := by linarith
  have e : ⌊p/(1-p)⌋₊ = 3 := by
    apply (Nat.floor_eq_iff (div_nonneg (by linarith) den.le : 0 ≤ p/(1-p))).mpr
    norm_num
    exact ⟨(le_div_iff₀ den).mpr (by linarith),(div_lt_iff₀ den).mpr (by linarith)⟩
  rw [e]
  apply span hp hu (div_mul_cancel₀ p den.ne')
  · rw [le_div_iff₀ den]
    norm_num
    linarith
  rw [div_le_iff₀ den]
  norm_num
  linarith

theorem limit (span : Range 2981 3456) {p : ℝ} (lo : 2/3 ≤ p) (hi : p < 1) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop
      (𝓝 (prediction (p/(1-p)) ⌊p/(1-p)⌋₊)) := by
  rw [←complete span (by linarith) hi]
  have den : 0 < 1-p := by linarith
  exact machine_limit (by linarith) hi (div_mul_cancel₀ p den.ne')
    ((le_div_iff₀ den).mpr (by linarith))

#print axioms complete
#print axioms limit
#check complete
end SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
