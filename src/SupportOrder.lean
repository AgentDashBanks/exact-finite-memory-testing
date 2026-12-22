import SupportControl
import SupportDiagonal
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

def lineScore (C s l : ℝ) (k : ℕ) (W P : ℕ → ℝ) (r : ℕ) :=
    C*W r+s*P r-l*P (k-1-r)+∑ i ∈ range (k-1-r), P i*P (i+(r+1))

lemma score_decreases (C s l : ℝ) (W P : ℕ → ℝ) (cp : 0 ≤ C) (sp : 0 ≤ s)
    (lp : 0 ≤ l) (lh : l ≤ 1.05) (e : s+(∑ i ∈ range k, P i) = l)
    (wp : ∀ i, i+1 < k → W (i+1) ≤ W i)
    (pp : ∀ i, i < k → 0 ≤ P i) (lb : ∀ i, i < k → 0.45 ≤ (k:ℝ)*P i)
    (last : 0.56 ≤ (k:ℝ)*P (k-1))
    (d : ∀ i, i+1 < k → (k:ℝ)^2*(P (i+1)-P i) ≤ 0.1)
    (r : ℕ) (rk : r+1 < k) :
    lineScore C s l k W P (r+1) ≤ lineScore C s l k W P r := by
  let m := k-1-(r+1)
  have mk : m+1 < k := by unfold m;omega
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have sum : (k:ℝ)^2*((∑ i ∈ range m, P i*P (i+(r+1+1))) -
      (∑ i ∈ range m, P i*P (i+(r+1)))) ≤ (l-s)*0.1 := by
    rw [←sum_sub_distrib,mul_sum]
    apply le_trans (b:=∑ i ∈ range m, P i*0.1)
    · refine sum_le_sum fun i hi => ?_
      have v := mem_range.mp hi
      have g := mul_le_mul_of_nonneg_left (d (i+(r+1)) (by unfold m at v;omega))
        (pp i (by omega))
      rw [←Nat.add_assoc i (r+1) 1]
      linarith only [g]
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    rw [←e,add_sub_cancel_left]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i hi _ => pp i (mem_range.mp hi)
  have tail := mul_le_mul (lb m (by omega)) last (by norm_num)
    (mul_nonneg pos.le (pp m (by omega)))
  have g := mul_le_mul_of_nonneg_left (wp r rk) cp
  unfold lineScore
  rw [show k-1-r=m+1 by unfold m;omega,sum_range_succ,show m+(r+1)=k-1 by unfold m;omega]
  change C*W (r+1)+s*P (r+1)-l*P m+(∑ i ∈ range m, P i*P (i+(r+1+1))) ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  linarith only [sum,tail,lh,mul_le_mul_of_nonneg_left g (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_left (d r rk) sp,mul_le_mul_of_nonneg_left (d m mk) lp]

lemma weights_decrease (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (i : ℕ) (ih : i+1 < k) :
    entry (tailW k x) (i+1) ≤ entry (tailW k x) i := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have a := root_bounds hk lo hi
  have s : x/L x (k+1) ≤ 1 := a.2.2.1
  have p : 0 < x/L x (k+1) := a.2.1
  simp only [entry,dif_pos (show i+1 < k+1 by omega),dif_pos (show i < k+1 by omega),
    tailW,if_pos ih,if_pos (show i<k by omega),coeff,raw,if_pos (show i+1 < k+1 by omega),
    if_pos (show i < k+1 by omega)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
    (moment_pos xp (Nat.succ_pos k) k).le) (sub_nonneg.mpr ((div_le_one
      (by linarith : (0:ℝ)<k)).mpr (by linarith)))
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_pos p i).le s

lemma signed_mass (k : ℕ) (x : ℝ) :
    (∑ i, tailC k x i)+(∑ i ∈ range k, negC k x i) = endC k x := by
  have e := entry_sum (tailC k x) (fun _ t => t)
  unfold endC negC
  rw [e,sum_neg_distrib]
  ring

end SharpT.Frontier.Nine.Ordering.Support
