import SupportSine
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 2400000

def pre (θ L : ℝ) (m : ℕ) := ∑ i ∈ range m, residual θ L (↑(i+1:ℕ))
lemma squares (m : ℕ) : (∑ i ∈ range m, (↑(i+1:ℕ):ℝ)^2) =
    m*((m:ℝ)+1)*(2*m+1)/6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

lemma pre_eq (θ L : ℝ) (m : ℕ) : pre θ L m =
    L^2 * totalLag m θ - m*((m:ℝ)+1)*(2*m+1)/6*trigLoss θ L := by
  unfold pre residual
  rw [sum_sub_distrib,←mul_sum,←sum_mul,squares]
  rfl

lemma total_upper {θ : ℝ} (tp : 0 < θ) (k : ℕ) :
    totalLag k θ ≤ k*(((k:ℝ)+1)*θ)^2/6 := by
  have e : totalLag k θ ≤ ∑ i ∈ range k, ((↑(i+1:ℕ):ℝ)^2 * (θ^2/2)) := by
    refine sum_le_sum fun i _ => ?_
    rw [←mul_div_assoc]
    exact loss_upper (by positivity) tp.le
  rw [←sum_mul,squares] at e
  linarith only [e, show 0 ≤ (k:ℝ)*((k:ℝ)+1)*θ^2 by positivity]

lemma total_basic (θ : ℝ) (k : ℕ) :
    0 ≤ totalLag k θ ∧ totalLag k θ ≤ 2*k := by
  refine ⟨sum_nonneg fun _ _ => sub_nonneg.mpr (cos_le_one _),?_⟩
  calc
    _ ≤ ∑ _i ∈ range k, (2:ℝ) := sum_le_sum fun i _ => by
      linarith only [neg_one_le_cos ((↑(i+1:ℕ):ℝ)*θ)]
    _ = _ := by simp [mul_comm]

lemma slow_prefix {θ : ℝ} {k m : ℕ} (tp : 0 < θ)
    (low : ((k:ℝ)+1)*θ ≤ 2*π) (mk : m ≤ k) : 0 ≤ pre θ (k+1) m := by
  refine sum_nonneg fun i hi => residual_low tp (by positivity) ?_ low
  exact_mod_cast (show i+1 ≤ k+1 by have := mem_range.mp hi;omega)

lemma slow_whole {θ : ℝ} {k : ℕ} (hk : 11 ≤ k) (tp : 0 < θ)
    (low : ((k:ℝ)+1)*θ ≤ 2*π) :
    ((k:ℝ)+1)^2 * (totalLag k θ)^2 ≤ pre θ (k+1) k * k * 1000 := by
  let m := (k+1)/2
  let L := (k:ℝ)+1
  have b : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by unfold m;omega)
  have m1 : (k:ℝ) ≤ 2*m := by exact_mod_cast (show k ≤ 2*m by unfold m;omega)
  have m2 : L ≤ 3*m := by unfold L;exact_mod_cast (show k+1 ≤ 3*m by unfold m;omega)
  have ls : (k:ℝ)*L^2 ≤ 54*((m:ℝ)*(m+1)*(2*m+1)/6) := by
    have g := mul_le_mul m1 (pow_le_pow_left₀ (by unfold L;positivity) m2 2)
      (sq_nonneg _) (by positivity)
    apply g.trans
    ring_nf
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have e : (∑ i ∈ range m, (↑(i+1:ℕ):ℝ)^2*((L*θ)^4/512)) ≤ pre θ L k := by
    apply le_trans _ (show pre θ L m ≤ pre θ L k from
      sum_le_sum_of_subset_of_nonneg (range_mono (by unfold m;omega)) (fun i hi _ =>
        residual_low tp (by positivity) (by
          unfold L;exact_mod_cast (show i+1 ≤ k+1 by have := mem_range.mp hi;omega)) low))
    refine sum_le_sum fun i hi => ?_
    rw [←mul_div_assoc]
    exact residual_slow_charge tp (by positivity) (by
      unfold L;exact_mod_cast (show 2*(i+1) ≤ k+1 by have := mem_range.mp hi;unfold m at *;omega)) low
  rw [←sum_mul,squares] at e
  have g : k*L^2 * ((L*θ)^4/512) ≤ 54*pre θ L k := by
    linarith only [e,mul_le_mul_of_nonneg_right ls (show 0 ≤ (L*θ)^4/512 by positivity)]
  have ub : totalLag k θ ≤ k*(L*θ)^2/6 := total_upper tp k
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (total_basic θ k).1 ub 2) (sq_nonneg L)
  change L^2*_ ≤ pre θ L k * k * 1000
  apply c.trans
  have z := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) k)
  have pos : 0 ≤ (k:ℝ)^2*L^2*(L*θ)^4 := by positivity
  ring_nf at z pos ⊢
  linear_combination (500/27)*z + (29/3456)*pos

lemma lag_telescoping (θ : ℝ) (m : ℕ) :
    2*sin (θ/2)*totalLag m θ =
    (2*m+1)*sin (θ/2) - sin (((m:ℝ)+1/2)*θ) := by
  induction m with
  | zero => simp [totalLag,one_div,div_eq_mul_inv,mul_comm]
  | succ m ih =>
    unfold totalLag at *
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have a := sin_sub_sin (((m:ℝ)+1+1/2)*θ) (((m:ℝ)+1/2)*θ)
    rw [show (((m:ℝ)+1+1/2)*θ+((m:ℝ)+1/2)*θ)/2=(m+1)*θ by ring,
      show (((m:ℝ)+1+1/2)*θ-((m:ℝ)+1/2)*θ)/2=θ/2 by ring] at a
    linarith only [a]
end SharpT.Frontier.Nine.Ordering.Support
