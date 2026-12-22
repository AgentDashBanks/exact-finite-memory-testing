import SupportTail
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

def entry (v : Fin (k+1) → ℝ) (i : ℕ) := if h : i < k+1 then v ⟨i,h⟩ else 0

@[simp] lemma entry_at (v : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    entry v i.val = v i := by simp [entry,i.isLt]

lemma entry_sum (v : Fin (k+1) → ℝ) (f : ℕ → ℝ → ℝ) :
    ∑ i, f i.val (v i) = ∑ i ∈ range k, f i (entry v i) + f k (v (Fin.last k)) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  rw [←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [entry,show i.val < k+1 by omega];rfl

lemma long_coeff (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (j : Fin (k+1)) :
    1.94 ≤ (k:ℝ)^2*coeff k x (k+1) j ∧ (k:ℝ)^2*coeff k x (k+1) j ≤ 2.03 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have eq : ∑ i : Fin (k+1), len i = ((k:ℝ)+1)*(k+2)/2 := by
    have u := sum_first (k+1)
    rw [←Fin.sum_univ_eq_sum_range] at u
    simp only [Nat.cast_succ] at u
    unfold len
    rw [u];ring
  have a : 0.99 * (((k:ℝ)+1)*(k+2)/2) ≤ moment k x (k+1) := by
    rw [←eq,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (raw_long_bounds hk lo hi i).1
      (by unfold len;positivity)
  have b : moment k x (k+1) ≤ ((k:ℝ)+1)*(k+2)/2 := by
    rw [←eq]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (by unfold len;positivity)
      (raw_long_bounds hk lo hi i).2
  have p := moment_pos xp (Nat.succ_pos k) k
  obtain ⟨g,h⟩ := raw_long_bounds hk lo hi j
  unfold coeff
  rw [←mul_div_assoc,le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg (k:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))]

def tailC (k : ℕ) (x : ℝ) := mixed (tailW k x) (tiltE k x) len
def endC (k : ℕ) (x : ℝ) := tailC k x (Fin.last k)
def negC (k : ℕ) (x : ℝ) (i : ℕ) := -entry (tailC k x) i

lemma endpoint_size (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    0.97 ≤ endC k x ∧ endC k x ≤ 1.05 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have e : endC k x = coeff k x (k+1) (Fin.last k)/dg x k := by
    have z : coeff k x k (Fin.last k) = 0 := by simp [coeff,raw]
    simp [endC,tailC,mixed,tiltE,z,tailW]
  rw [e,le_div_iff₀ dp,div_le_iff₀ dp]
  obtain ⟨a,b⟩ := long_coeff hk lo hi (Fin.last k)
  obtain ⟨u,v⟩ := gap_scale hk lo hi
  have p : 0 < (k:ℝ)^2 := by positivity
  constructor <;> apply le_of_mul_le_mul_left _ p <;> linarith only [a,b,u,v]

lemma weight_size (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    {i : ℕ} (h : i < k) :
    1.88 ≤ (k:ℝ)^2 * entry (tailW k x) i ∧ (k:ℝ)^2 * entry (tailW k x) i ≤ 2.03 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have a : 6/(k:ℝ) ≤ 0.03 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
  unfold entry
  rw [dif_pos (by omega),tailW,if_pos h,mul_left_comm]
  obtain ⟨g,t⟩ := long_coeff hk lo hi (⟨i,by omega⟩ : Fin (k+1))
  constructor
  · exact le_trans (by norm_num : (1.88:ℝ) ≤ 0.97*1.94)
      (mul_le_mul (by linarith) g (by norm_num) (by linarith))
  exact (mul_le_of_le_one_left (by linarith only [g]) (sub_le_self _ (by positivity))).trans t


lemma second_size (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    0.62*k ≤ second (tailW k x) len ∧ second (tailW k x) len ≤ 0.69*k := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have z := (weight_sign hk xp).2.2
  have e := entry_sum (tailW k x) (fun i t => t*(↑(i+1:ℕ):ℝ)^2)
  rw [z,zero_mul,add_zero] at e
  have t : second (tailW k x) len =
      ∑ i ∈ range k, entry (tailW k x) i*(↑(i+1:ℕ):ℝ)^2 := by
    rw [←e];simp [second,len]
  have aux (i : ℕ) (h : i ∈ range k) := weight_size hk lo hi (mem_range.mp h)
  have a := sum_le_sum fun i h => mul_le_mul_of_nonneg_right (aux i h).1
    (sq_nonneg (↑(i+1:ℕ):ℝ))
  have b := sum_le_sum fun i h => mul_le_mul_of_nonneg_right (aux i h).2
    (sq_nonneg (↑(i+1:ℕ):ℝ))
  simp only [mul_assoc,←mul_sum,squares,←t] at a b
  have p : (0:ℝ)<k := by linarith
  have q : 0 < (k:ℝ)^2 := by positivity
  have r : 2.03*((k:ℝ)+1)*(2*k+1) ≤ 6*0.69*(k:ℝ)^2 := by nlinarith
  constructor
  · apply le_of_mul_le_mul_left _ q
    linarith only [a,p,q,show 0 ≤ (k:ℝ)^3 by positivity]
  apply le_of_mul_le_mul_left _ q
  linarith only [b,mul_le_mul_of_nonneg_left r p.le]

lemma negC_mean (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    0.28*((k:ℝ)+1) ≤ ∑ i ∈ range k, negC k x i*(↑(i+1:ℕ):ℝ) ∧
    (∑ i ∈ range k, negC k x i*(↑(i+1:ℕ):ℝ)) < 0.435*((k:ℝ)+1) := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have u : dot (tailC k x) len = second (tailW k x) len := by
    unfold dot tailC mixed second
    simp_rw [add_mul,mul_assoc,←sq,sum_add_distrib,tilt_first xp (show 0 < k by omega),add_zero]
  have e := entry_sum (tailC k x) (fun i t => t*(↑(i+1:ℕ):ℝ))
  have t : second (tailW k x) len =
      -(∑ i ∈ range k, negC k x i*(↑(i+1:ℕ):ℝ)) + endC k x*((k:ℝ)+1) := by
    rw [←u]
    simpa only [negC,endC,neg_mul,sum_neg_distrib,neg_neg,Nat.cast_succ,dot,len] using e
  have p : 0 ≤ (k:ℝ)+1 := by positivity
  obtain ⟨a,b⟩ := endpoint_size hk lo hi
  obtain ⟨c,d⟩ := second_size hk lo hi
  constructor <;> linarith only [lb,t,c,d,mul_le_mul_of_nonneg_right a p,mul_le_mul_of_nonneg_right b p]

end SharpT.Frontier.Nine.Ordering.Support
