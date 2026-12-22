import SupportTangent
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 2400000

variable {J : Type} [Fintype J]

def mode (w E len X Y : J → ℝ) (a b u v : ℝ) : ℝ :=
  ∑ j, (w j*((X j*a-Y j*b-len j*u)^2 + (Y j*a+X j*b-len j*v)^2)
    -2*E j*((X j*a-Y j*b)*u + (Y j*a+X j*b)*v))

def mixed (w E len : J → ℝ) (j : J) := w j * len j + E j
def dot (a b : J → ℝ) := ∑ j, a j*b j
def second (w len : J → ℝ) := ∑ j, w j*len j^2

/-- (12) before division. X and Y are the coordinates of 1 minus a unit
    phase. a and b absorb the independent denominator of the lag sums. -/
theorem square_identity (w E len X Y : J → ℝ) (a b u v : ℝ)
    (circle : ∀ j, X j^2+Y j^2 = 2*X j) :
    let A := dot w X
    let C := second w len
    let R := dot (mixed w E len) X
    let I := dot (mixed w E len) Y
    2*A*mode w E len X Y a b u v =
      (2*A*a-R*u-I*v)^2+(2*A*b+I*u-R*v)^2+
      (2*A*C-(R^2+I^2))*(u^2+v^2) := by
  let A := dot w X
  let C := second w len
  let R := dot (mixed w E len) X
  let I := dot (mixed w E len) Y
  have expand : mode w E len X Y a b u v =
      A*(2*(a^2+b^2)) + C*(u^2+v^2) - R*(2*(a*u+b*v)) - I*(2*(a*v-b*u)) := by
    unfold mode A C R I dot second
    rw [sum_mul,sum_mul,sum_mul,sum_mul,←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold mixed
    linear_combination w j * (a^2+b^2) * circle j
  dsimp only
  rw [expand]
  dsimp only [A,C,R,I]
  ring

theorem mode_lower (w E len X Y : J → ℝ) (a b u v cost : ℝ)
    (circle : ∀ j, X j^2+Y j^2 = 2*X j) (pos : 0 < dot w X)
    (margin : 2*dot w X * cost ≤ 2*dot w X*second w len -
      ((dot (mixed w E len) X)^2 + (dot (mixed w E len) Y)^2)) :
    cost*(u^2+v^2) ≤ mode w E len X Y a b u v := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*dot w X by positivity)
  rw [square_identity w E len X Y a b u v circle]
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right margin (by positivity : 0 ≤ u^2+v^2)).trans
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Pair correlations give the cosine expansion without a division at zero. -/
def corr (c : J → ℝ) (D : J → J → ℝ) := ∑ i, ∑ j, c i*c j*D i j

theorem corr_formula (c X Y : J → ℝ) (D : J → J → ℝ)
    (pair : ∀ i j, D i j = X i+X j-X i*X j-Y i*Y j) :
    corr c D = 2*(∑ i, c i)*dot c X - ((dot c X)^2+(dot c Y)^2) := by
  have id : corr c D =
      (∑ i, c i)*dot c X + dot c X*(∑ i, c i)
       - dot c X*dot c X - dot c Y*dot c Y := by
    unfold corr dot
    simp only [sum_mul_sum]
    rw [←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [pair]
    ring
  rw [id]
  ring

theorem cosine_pair (s t : ℝ) :
    1-cos (s-t) = (1-cos s)+(1-cos t)-(1-cos s)*(1-cos t)-sin s*sin t := by
  rw [cos_sub]; ring

theorem unit_circle (s : ℝ) : (1-cos s)^2+sin s^2=2*(1-cos s) := by
  nlinarith only [sin_sq_add_cos_sq s]

/-- The vanishing second moment removes the endpoint exactly. -/
theorem moment_cancel (w E len : J → ℝ) (e : dot E len = 0) :
    let c := mixed w E len
    2*second w len * second w len - 2*(∑ i, c i)*second c len +
      corr c (fun i j => (len i-len j)^2) = 0 := by
  let c := mixed w E len
  have m : dot c len = second w len := by
    unfold c dot second mixed
    unfold dot at e
    simp_rw [add_mul,mul_assoc,←sq,sum_add_distrib,e,add_zero]
  have id : corr c (fun i j => (len i-len j)^2) =
      (∑ i, c i)*second c len+second c len*(∑ i, c i)-dot c len*dot c len*2 := by
    unfold corr second dot
    simp only [sum_mul_sum]
    rw [sum_mul,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_mul,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [m] at id
  change 2*second w len*second w len - 2*(∑ i, c i)*second c len +
    corr c (fun i j => (len i-len j)^2) = 0
  rw [id]
  ring

theorem prefix_bound (r b : ℕ → ℝ) (n : ℕ)
    (dec : ∀ i, i < n → r (i+1) ≤ r i)
    (ini : ∀ i, i ≤ n → 0 ≤ ∑ j ∈ range i, b j) :
    r n*(∑ j ∈ range n, b j) ≤ ∑ j ∈ range n, r j*b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => dec i (by omega)) (fun i hi => ini i (by omega))
    apply (mul_le_mul_of_nonneg_right (dec n (by omega)) (ini (n+1) le_rfl)).trans
    rw [sum_range_succ,sum_range_succ,mul_add]
    exact add_le_add h le_rfl

theorem mode_estimate (w E len X Y : J → ℝ) (a b u v k H d : ℝ)
    (circle : ∀ j, X j^2+Y j^2 = 2*X j) (pos : 0 < dot w X)
    (kp : 0 < k) (hp : 0 ≤ H)
    (db : 1 ≤ d*k^2) (ab : dot w X*k ≤ 3*H)
    (numer : H^2/20000 ≤ second w len * dot w X -
      ((dot (mixed w E len) X)^2+(dot (mixed w E len) Y)^2)/2) :
    H*(u^2+v^2) ≤ 120000*k*(d/2*mode w E len X Y a b u v) := by
  have h := mul_le_mul_of_nonneg_right ab hp
  have lo := mode_lower w E len X Y a b u v (k*H/60000) circle pos (by linarith only [h,numer])
  have dp : 0 ≤ d := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ d*k^2) (by positivity)
  have pos2 : 0 ≤ H*(u^2+v^2) := by positivity
  linarith only [mul_le_mul_of_nonneg_left lo (mul_nonneg kp.le dp),
    mul_le_mul_of_nonneg_right db pos2]

theorem weighted_margin (r b : ℕ → ℝ) (n : ℕ) (k H : ℝ)
    (kp : 0 < k) (dec : ∀ i, i < n → r (i+1) ≤ r i)
    (ini : ∀ i, i ≤ n → 0 ≤ ∑ j ∈ range i, b j)
    (tail : 1/(20*k) ≤ r n)
    (total : k*H^2/1000 ≤ ∑ j ∈ range n, b j) :
    H^2/20000 ≤ ∑ j ∈ range n, r j*b j := by
  apply le_trans _ (prefix_bound r b n dec ini)
  have e : H^2/20000 = 1/(20*k)*(k*H^2/1000) := by field_simp;ring
  rw [e]
  exact mul_le_mul tail total (by positivity) ((by positivity : 0 ≤ 1/(20*k)).trans tail)


end SharpT.Frontier.Nine.Ordering.Support
