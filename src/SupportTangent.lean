import OrderingThree

noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 1800000

/-- Global cubic lower bound, including negative arguments. -/
theorem exp_remainder (t : ℝ) :
    (1-t/3)*t^2/2 ≤ exp (-t)-1+t := by
  let F : ℝ → ℝ := fun x => exp x - 1 - x - x^2/2
  have dF (x : ℝ) : HasDerivAt F (exp x - 1 - x) x := by
    convert (((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)).sub
      (((hasDerivAt_id' x).pow 2).div_const 2) using 1
    norm_num
  have mono : Monotone F := monotone_of_hasDerivAt_nonneg dF
    (fun x => by change 0 ≤ exp x - 1 - x; linarith [add_one_le_exp x])
  have z : F 0 = 0 := by simp [F]
  let G : ℝ → ℝ := fun x => F x - x^3/6
  have dG (x : ℝ) : HasDerivAt G (F x) x := by
    convert (dF x).sub (((hasDerivAt_id' x).pow 3).div_const 6) using 1
    simp [F]
    ring
  have nonneg (x : ℝ) : 0 ≤ G x := by
    have gz : G 0 = 0 := by simp [G,z]
    rw [←gz]
    rcases le_total 0 x with h|h
    · apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
        (fun y _ => (dG y).continuousAt.continuousWithinAt)
        (fun y _ => (dG y).differentiableAt.differentiableWithinAt) _ (Set.left_mem_Ici) h h
      intro y hy
      rw [(dG y).deriv,←z]
      exact mono (interior_subset hy)
    · apply antitoneOn_of_deriv_nonpos (convex_Iic (0:ℝ))
        (fun y _ => (dG y).continuousAt.continuousWithinAt)
        (fun y _ => (dG y).differentiableAt.differentiableWithinAt) _ h (Set.right_mem_Iic) h
      intro y hy
      rw [(dG y).deriv,←z]
      exact mono (show y ∈ Set.Iic (0:ℝ) from interior_subset hy)
  have e := nonneg (-t)
  dsimp [G,F] at e
  linarith only [e]

variable {ι J : Type} [Fintype ι] [Fintype J]

/-- K denotes the pure probabilities divided by their mean length.
    The two equal sums express the exact normalized recurrence. -/
theorem local_tangent (K w h len : J → ℝ) (u d : ℝ)
    (dp : 0 < d) (kp : ∀ j, 0 ≤ K j)
    (moment : ∑ j, K j * len j = 1)
    (law : ∑ j, K j * exp (-(d*(h j-len j*u))) = ∑ j, K j)
    (budget : ∀ j, w j = 0 ∨ w j ≤ K j * (1-d*(h j-len j*u)/3)) :
    d/2 * ∑ j, w j*(h j-len j*u)^2 ≤ (∑ j, K j*h j) - u := by
  let v (j : J) := h j - len j*u
  have pt (j : J) : d*(d/2*(w j * v j^2)) ≤
      K j*exp (-(d*v j)) - K j + d*(K j*h j - K j*len j*u) := by
    have eq : d*(K j*h j-K j*len j*u) = K j*(d*v j) := by unfold v; ring
    rw [eq]
    rcases budget j with e|e
    · rw [e]
      have hz := mul_le_mul_of_nonneg_left (add_one_le_exp (-(d*v j))) (kp j)
      rw [mul_add, mul_neg, mul_one] at hz
      simp only [zero_mul, mul_zero]
      linarith only [hz]
    · have l : w j ≤ K j * (1-d*v j/3) := e
      have a := mul_le_mul_of_nonneg_right l (sq_nonneg (d*v j))
      have b := mul_le_mul_of_nonneg_left (exp_remainder (d*v j)) (kp j)
      linarith only [a,b]
  apply le_of_mul_le_mul_left _ dp
  have z := sum_le_sum (s := univ) fun j _ => pt j
  change ∑ j, K j * exp (-(d*v j)) = ∑ j, K j at law
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,law,moment] at z
  change d * (d/2 * ∑ j, w j*v j^2) ≤ _
  linarith only [z]

def energy (w E len : J → ℝ) (u : ι → ℝ) (H : ι → J → ℝ) : ℝ :=
  ∑ i, ((∑ j, w j*(H i j-len j*u i)^2) - 2*u i*∑ j, E j*H i j)

/-- Equation (11), without dividing the sums by the period. -/
theorem tangent (a E w len : J → ℝ) (u h : ι → ℝ) (H : ι → J → ℝ) (d : ℝ)
    (dp : 0 < d) (ha : ∑ j, a j*len j = 1)
    (shift : ∀ j, ∑ i, H i j = len j * ∑ i, h i)
    (kp : ∀ i j, 0 ≤ a j + d*u i*E j)
    (moment : ∀ i, ∑ j, (a j+d*u i*E j)*len j = 1)
    (law : ∀ i, ∑ j, (a j+d*u i*E j)*exp (-(d*(H i j-len j*u i))) =
      ∑ j, (a j+d*u i*E j))
    (budget : ∀ i j, w j = 0 ∨
      w j ≤ (a j+d*u i*E j)*(1-d*(H i j-len j*u i)/3)) :
    d/2 * energy w E len u H ≤ (∑ i, h i) - ∑ i, u i := by
  have aux (i : ι) :
      d/2 * ((∑ j, w j*(H i j-len j*u i)^2) - 2*u i*∑ j, E j*H i j)
      ≤ (∑ j, a j * H i j) - u i := by
    have r := local_tangent (fun j => a j+d*u i*E j) w (H i) len (u i) d dp
      (kp i) (moment i) (law i) (budget i)
    simp only [add_mul,sum_add_distrib, mul_assoc d, mul_assoc (u i), ←mul_sum] at r
    linarith only [r]
  have agg : (∑ i, ∑ j, a j * H i j) = ∑ i, h i := by
    rw [sum_comm]
    simp_rw [←mul_sum,shift,←mul_assoc]
    rw [←sum_mul,ha,one_mul]
  unfold energy
  rw [mul_sum,←agg,←sum_sub_distrib]
  exact sum_le_sum fun i _ => aux i

theorem lag_sum (σ : ℕ → Equiv.Perm ι) (h : ι → ℝ) (j : ℕ) :
    (∑ i, ∑ t ∈ range j, h (σ t i)) = (j:ℝ)*∑ i, h i := by
  rw [sum_comm]
  simp_rw [Equiv.sum_comp]
  simp

end SharpT.Frontier.Nine.Ordering.Support
