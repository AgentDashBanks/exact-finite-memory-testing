import SupportRows
import SupportCoeff
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 2600000
variable {x : ℝ} {k d : ℕ}

def CostRows (x : ℝ) (k d : ℕ) : Prop :=
  let q := 1/(1+x)
  let a := (1-q)*q^k
  0 ≤ slope x k ∧
  (∀ m, 0 < m → m < k → ∃ R : ℝ,
    RowPass x k d (compareRow R (headRow m) 1 (headRow k)) ∧
    slope x k * log R ≤ (1-q)*q^m-1.01*a) ∧
  ∃ T : ℝ, 0 ≤ T ∧ RowPass x k d (compareRow 1 (pinRow (k+1)) T (headRow (k+1))) ∧
    1.03*(a*q) ≤ slope x k*log (1+q*T)

def WeightRows (x : ℝ) (k d : ℕ) (w : Fin (k+1) → ℝ) : Prop :=
  ∀ j, w j = 0 ∨ ∃ R : ℝ, RowPass x k d (compareRow R (pinRow (j.val+1)) 1 (pinRow 0)) ∧
    ∀ m, m=k ∨ m=k+1 → w j ≤ coeff k x m j*
      (1-(log R+len j*(log x-g x m))/3)

lemma cost_rows (xp : 0 < x) (kp : 0 < k) (c : CostRows x k d) :
    LocalCost x k (d+1) := by
  obtain ⟨sp,a,T,tp,b,e⟩ := c
  intro y s
  have depth : 1+d ≤ d+1 := by omega
  constructor
  · intro m mp mk
    obtain ⟨R,r,u⟩ := a m mp mk
    have t := compare_sound xp s depth r
    rw [one_mul,head_value y (by omega),head_value y (by omega)] at t
    apply le_trans _ u
    exact mul_le_mul_of_nonneg_left (log_le_log
      (div_pos (older_pos s.1 kp) (older_pos s.1 mp)) ((div_le_iff₀ (older_pos s.1 mp)).mpr t)) sp
  · have t := compare_sound xp s depth b
    rw [one_mul,head_value y (by omega),pin_value y 1 (by omega),
      show 1+(k+1)=k+2 by omega] at t
    have qp : 0 < 1/(1+x) := by positivity
    apply e.trans
    apply mul_le_mul_of_nonneg_left _ sp
    apply log_le_log (by positivity)
    rw [mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (older_pos s.1 (Nat.succ_pos k))).mpr t) qp.le)

lemma weight_rows (xp : 0 < x) (kp : 0 < k) {w : Fin (k+1) → ℝ} (c : WeightRows x k d w) :
    LocalWeights x k (d+1) w := by
  intro y s j
  rcases c j with h|⟨R,r,a⟩
  · exact Or.inl h
  right
  intro m m0
  have t := compare_sound xp s (show 0+d ≤ d+1 by omega) r
  rw [one_mul,pin_value y 0 (by omega),pin_value y 0 (by omega),zero_add,zero_add] at t
  have h := log_le_log (div_pos (s.1 0) (s.1 (j.val+1))) ((div_le_iff₀ (s.1 _)).mpr t)
  have mp : 0 < m := by omega
  have cp : 0 ≤ coeff k x m j := div_nonneg (raw_pos xp mp _) (moment_pos xp mp _).le
  exact (a m m0).trans (mul_le_mul_of_nonneg_left (by linarith only [h]) cp)

def Certificate (x : ℝ) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (w : Fin (k+1) → ℝ), (∀ j, 0 ≤ w j) ∧ 0 < w 0 ∧
    CostRows x k d ∧ WeightRows x k d w ∧
    ((11 ≤ k ∧ coeffTest x k w) ∨ Band x k w)

theorem from_certificate {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (cert : Certificate x k) : exponent p = prediction x k := by
  have kp : 0 < k := by omega
  have xp : 0 < x := lt_of_lt_of_le (by exact_mod_cast kp) lo
  obtain ⟨d,w,wp,w0,c,b,u⟩ := cert
  refine from_local hp hp1 odds hk lo hi
    ⟨d+1,w,wp,w0,cost_rows xp kp c,weight_rows xp kp b,?_⟩
  exact u.elim (fun h => band_of_coefficients h.1 lo w wp h.2) id
end SharpT.Frontier.Nine.Ordering.Support
