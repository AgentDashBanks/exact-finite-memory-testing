import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The local entropy estimates in the uniform path argument. All logs are natural.
    In particular zero-mass components are allowed. -/
noncomputable section
namespace SharpT
open Real

def r : ℝ := (√5 - 1) / 2
def φ : ℝ := (1 + √5) / 2
def u : ℝ := 1 - r
def C : ℝ := √5 * φ * log φ
def ent (x : ℝ) : ℝ := -x * log x

lemma sqrt_sq : (√(5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma r_sq : r ^ 2 = 1 - r := by
  unfold r
  linarith [sqrt_sq]
lemma r_bounds : 1/2 < r ∧ r < 2/3 := by
  unfold r
  constructor <;> nlinarith [sqrt_sq, Real.sqrt_nonneg (5 : ℝ)]
lemma rpos : 0 < r := by linarith [r_bounds.1]
lemma upos : 0 < u := by unfold u; linarith [r_bounds.2]
lemma φ_eq : φ = 1 + r := by unfold φ r; ring
lemma φ_gt : 1 < φ := by rw [φ_eq]; linarith [rpos]
lemma logpos : 0 < log φ := Real.log_pos φ_gt
lemma C_eq : C = (3+r) * log φ := by
  unfold C
  congr 1
  unfold φ r
  nlinarith [sqrt_sq]
lemma Cpos : 0 < C := by rw [C_eq]; exact mul_pos (by linarith [rpos]) logpos
lemma log_r : log r = -log φ := by
  have h : r * φ = 1 := by rw [φ_eq]; nlinarith [r_sq]
  have e := Real.log_mul rpos.ne' (show φ ≠ 0 by linarith [φ_gt])
  rw [h, Real.log_one] at e
  linarith

/-- Supporting line for entropy at any positive reference mass. -/
theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ent x ≤ -x * log y + y - x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; unfold ent; linarith
  have a := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at a
  have b := mul_le_mul_of_nonneg_right a h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at b
  unfold ent
  linarith

/-- A balanced site pays for its binary entropy with either choice of B. -/
theorem binary {x : ℝ} (lo : u ≤ x) (hi : x ≤ r) :
    ent x + ent (1-x) ≤ C * x := by
  have a := tangent (upos.le.trans lo) (pow_pos rpos 2)
  have b := tangent (show 0 ≤ 1-x by linarith [r_bounds.2]) rpos
  rw [Real.log_pow, log_r] at a
  rw [log_r] at b
  norm_num at a
  have k : 1 + x ≤ (3+r)*x := by
    unfold u at lo
    nlinarith [r_sq, mul_nonneg rpos.le (sub_nonneg.mpr lo)]
  rw [C_eq]
  linarith [mul_le_mul_of_nonneg_right k logpos.le, r_sq]

theorem binary_min {x : ℝ} (lo : u ≤ x) (hi : x ≤ r) :
    ent x + ent (1-x) ≤ C * min x (1-x) := by
  rw [mul_min_of_nonneg _ _ Cpos.le]
  refine le_min (binary lo hi) ?_
  unfold u at lo
  have b := binary (x := 1-x) (by unfold u; linarith) (by linarith)
  rw [sub_sub_cancel, add_comm] at b
  exact b

/-- Two disjoint events. The three reference masses are r², r³, r². -/
theorem ternary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1)
    (ha' : a ≤ u) (hb' : 1-2*a ≤ b) :
    ent a + ent b + ent (1-a-b) ≤ C * (a+b) := by
  have x := tangent ha (pow_pos rpos 2)
  have y := tangent hb (pow_pos rpos 3)
  have z := tangent (show 0 ≤ 1-a-b by linarith) (pow_pos rpos 2)
  rw [Real.log_pow, log_r] at x y z
  norm_num at x y z
  have sum : 2*r^2 + r^3 = 1 := by nlinarith [r_sq, congrArg (r * ·) r_sq]
  have k : 2+b ≤ (3+r)*(a+b) := by
    unfold u at ha'
    nlinarith [r_sq, mul_nonneg rpos.le (sub_nonneg.mpr hb'),
      mul_nonneg rpos.le (sub_nonneg.mpr ha')]
  rw [C_eq]
  linarith [mul_le_mul_of_nonneg_right k logpos.le]

end SharpT
