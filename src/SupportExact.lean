import SupportOrder
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

theorem tail_order (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    TailOrder x k := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let C := second (tailW k x) len
  let s := ∑ i, tailC k x i
  let W := entry (tailW k x)
  let P := negC k x
  let l := endC k x
  have id (i : ℕ) (h : i < k) :
      rho (tailW k x) (tailC k x) i = lineScore C s l k W P i := tail_rho k x i h
  have c : 0.62*k ≤ C := (second_size hk lo hi).1
  have cp : 0 ≤ C := by linarith
  have ll : 0.97 ≤ l := (endpoint_size hk lo hi).1
  have lh : l ≤ 1.05 := (endpoint_size hk lo hi).2
  have lp : 0 ≤ l := by linarith
  have e : s+(∑ i ∈ range k, P i) = l := signed_mass k x
  obtain ⟨b,last,d⟩ := negC_control hk lo hi
  have pp (i : ℕ) (h : i < k) : 0 ≤ P i :=
    nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0:ℝ) ≤ 0.45) (b i h).1) kp
  have sp : 0 ≤ s := by
    have u := sum_le_sum (s:=range k) fun i h => (b i (mem_range.mp h)).2
    rw [←mul_sum,sum_const,card_range,nsmul_eq_mul] at u
    have m : ∑ i ∈ range k, P i ≤ 0.97 := le_of_mul_le_mul_left u kp
    linarith only [e,m,ll]
  change (∀ i, i+1 < k → rho (tailW k x) (tailC k x) (i+1) ≤
      rho (tailW k x) (tailC k x) i) ∧ 1/(20*(k:ℝ)) ≤ rho (tailW k x) (tailC k x) (k-1)
  constructor
  · intro i h
    rw [id _ h,id _ (by omega)]
    exact score_decreases C s l W P cp sp lp lh e (weights_decrease hk lo hi)
      pp (fun j h => (b j h).1) last d i h
  rw [id _ (by omega),lineScore,Nat.sub_self,range_zero,sum_empty,add_zero,
    div_le_iff₀ (by positivity : 0 < 20*(k:ℝ))]
  have wh : 1.88 ≤ (k:ℝ)^2 * W (k-1) := (weight_size hk lo hi (by omega : k-1 < k)).1
  have wp : 0 ≤ W (k-1) := nonneg_of_mul_nonneg_right (le_trans
    (by norm_num : (0:ℝ) ≤ 1.88) wh) (sq_pos_of_pos kp)
  have m : (k:ℝ)*P 0 ≤ 0.97 := (b 0 (by omega)).2
  have u := mul_le_mul lh m (mul_nonneg kp.le (pp 0 (by omega))) (by norm_num)
  linarith only [u,wh,mul_le_mul_of_nonneg_right c (mul_nonneg kp.le wp),
    mul_nonneg kp.le (mul_nonneg sp (pp (k-1) (by omega)))]

theorem tail_exact {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    exponent p = prediction x k :=
  from_tail_order hp hp1 odds hk lo hi (tail_order hk lo hi)

/-- The entire high-accuracy interval, with no certificate hypothesis. -/
theorem high_accuracy {p : ℝ} (hp : 200/201 ≤ p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  have b : 0 < 1-p := by linarith
  have lb : (200:ℝ) ≤ p/(1-p) := (le_div_iff₀ b).mpr (by linarith)
  exact tail_exact (by linarith) hp1 (div_mul_cancel₀ _ b.ne')
    (Nat.le_floor (by norm_num;exact lb)) (Nat.floor_le (by linarith))
    (Nat.lt_floor_add_one _).le

end SharpT.Frontier.Nine.Ordering.Support
