import RelaxRange2x1920
import RelaxRange3x2947
import RelaxProve3x2948
import RelaxProve3x2949
import RelaxProve3x2950
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Grade AnyWindow Real Middle Filter Topology
set_option maxHeartbeats 7000000
theorem nodes3through2950 (n : ℕ) (l : 2592 ≤ n) (u : n ≤ 2950) : Triple.Solved n := by
  by_cases a : n ≤ 2947
  · exact nodes3through2947 n l a
  interval_cases n
  · exact Node3x2948.solved
  · exact Node3x2949.solved
  exact Node3x2950.solved

theorem through3x2950 {p : ℝ} (lo : (3:ℝ)/4 ≤ p) (hi : p ≤ (2950:ℝ)/3814) :
    exponent p = prediction (p/(1-p)) 3 := by
  let x := p/(1-p)
  have hp : 1/2 < p := by linarith
  have hp1 : p < 1 := by linarith
  have den : 0 < 1-p := by linarith
  have a : 2592 ≤ 864*x := by
    unfold x
    rw [← mul_div_assoc,le_div_iff₀ den]
    linarith
  have b : 864*x ≤ 2950 := by
    unfold x
    rw [← mul_div_assoc,div_le_iff₀ den]
    linarith
  let n := min ⌊864*x⌋₊ 2949
  have l : 2592 ≤ n := le_min (Nat.le_floor (by push_cast; exact a)) (by decide)
  have h : n ≤ 2949 := min_le_right _ _
  have c : (n:ℝ) ≤ ⌊864*x⌋₊ := by exact_mod_cast (min_le_left ⌊864*x⌋₊ 2949)
  apply Triple.segment l (by omega) (nodes3through2950 n l (by omega))
    (nodes3through2950 (n+1) (by omega) (by omega)) hp hp1 (div_mul_cancel₀ p den.ne')
  · change (n:ℝ)/864 ≤ x
    linarith [Nat.floor_le (show 0 ≤ 864*x by linarith)]
  change x ≤ ((n:ℝ)+1)/864
  rcases min_choice ⌊864*x⌋₊ 2949 with e|e
  · unfold n
    rw [e]
    linarith [Nat.lt_floor_add_one (864*x)]
  unfold n
  rw [e]
  norm_num
  linarith

theorem continuous_range {p : ℝ} (lo : 2/3 ≤ p) (hi : p ≤ 2950/3814) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  have a : 0 < 1-p := by linarith
  by_cases h : p < 3/4
  · have e : ⌊p/(1-p)⌋₊ = 2 := by
      apply (Nat.floor_eq_iff (div_nonneg (by linarith) a.le : 0 ≤ p/(1-p))).mpr
      norm_num
      exact ⟨(le_div_iff₀ a).mpr (by linarith),(div_lt_iff₀ a).mpr (by linarith)⟩
    rw [e]
    exact Relax.through2x1920 lo (by linarith)
  have e : ⌊p/(1-p)⌋₊ = 3 := by
    apply (Nat.floor_eq_iff (div_nonneg (by linarith) a.le : 0 ≤ p/(1-p))).mpr
    norm_num
    exact ⟨(le_div_iff₀ a).mpr (by linarith),(div_lt_iff₀ a).mpr (by linarith)⟩
  rw [e]
  exact through3x2950 (by linarith) hi

theorem from_half {p : ℝ} (hp : 1/2 < p) (hi : p ≤ 2950/3814) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  by_cases h : 2/3 ≤ p
  · exact continuous_range h hi
  have a : 0 < 1-p := by linarith
  have xp : 1 < p/(1-p) := (one_lt_div a).mpr (by linarith)
  have f : ⌊p/(1-p)⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (div_nonneg (by linarith) a.le : 0 ≤ p/(1-p))).mpr
    norm_num
    exact ⟨xp.le,(div_lt_iff₀ a).mpr (by linarith)⟩
  rw [f,first_prediction (by linarith)]
  exact rate_exact hp (by linarith)

theorem interval_limit {p : ℝ} (lo : 2/3 ≤ p) (hi : p ≤ 2950/3814) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop
       (𝓝 (prediction (p/(1-p)) ⌊p/(1-p)⌋₊)) := by
  rw [←continuous_range lo hi]
  have a : 0 < 1-p := by linarith
  exact machine_limit (by linarith) (by linarith) (div_mul_cancel₀ p a.ne')
    ((le_div_iff₀ a).mpr (by linarith))

#print axioms through3x2950
#print axioms continuous_range
#print axioms from_half
#print axioms interval_limit
#check from_half
#check interval_limit
end SharpT.Frontier.Nine.Ordering.Support.Relax
