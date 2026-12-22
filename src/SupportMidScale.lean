import SupportMidWeight
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma endpoint_size (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    0.934 ≤ endC k x ∧ endC k x ≤ 1 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have e : endC k x = coeff k x (k+1) (Fin.last k)/dg x k := by
    have z : coeff k x k (Fin.last k) = 0 := by simp [coeff,raw]
    simp [endC,tailC,mixed,tiltE,z,tailW]
  rw [e,le_div_iff₀ dp,div_le_iff₀ dp]
  obtain ⟨g,h⟩ := root_gap kp lo hi
  let j := Fin.last k
  let t := raw k x (k+1) j
  let N := moment k x (k+1)
  have tp : 0.966 ≤ t := (raw_long_bounds hk lo hi j).1
  have rp : 0 < t := by linarith
  have p : 0 < N := moment_pos xp (Nat.succ_pos k) k
  have eq : ∑ i : Fin (k+1), len i = ((k:ℝ)+1)*(k+2)/2 := by
    have u := sum_first (k+1)
    rw [←Fin.sum_univ_eq_sum_range] at u
    simp only [Nat.cast_succ] at u
    unfold len
    rw [u];ring
  have b : N ≤ ((k:ℝ)+1)*(k+2)/2 := by
    rw [←eq]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (by unfold len;positivity)
      (raw_long_bounds hk lo hi i).2
  have c : t*(((k:ℝ)+1)*(k+2)/2) ≤ N := by
    rw [←eq,mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by unfold len;positivity)
    unfold t j raw
    simp only [Fin.val_last,if_pos (Nat.lt_succ_self k),if_pos i.isLt]
    exact pow_le_pow_of_le_one (div_pos xp (lp xp (Nat.succ_pos k))).le
      ((div_le_one (lp xp (Nat.succ_pos k))).mpr (bracketL xp kp lo hi).2) (by omega)
  change 0.934*dg x k ≤ t/N ∧ t/N ≤ 1*dg x k
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · have q := mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ)+2 by positivity)
    have v := mul_le_mul_of_nonneg_left b dp.le
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by linarith)
    linarith only [lb,q,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left tp (Nat.cast_nonneg (α:=ℝ) k)]
  linarith only [mul_le_mul_of_nonneg_left g rp.le,mul_le_mul_of_nonneg_left c dp.le]

lemma weight_size (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    {i : ℕ} (h : i < k) :
    1.75 ≤ (k:ℝ)^2 * entry (tailW k x) i ∧ (k:ℝ)^2 * entry (tailW k x) i ≤ 2.071 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have a : 2.35/(k:ℝ) ≤ 0.04 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
  unfold entry
  rw [dif_pos (by omega),tailW,if_pos h,mul_left_comm]
  obtain ⟨g,t⟩ := long_coeff hk lo hi (⟨i,by omega⟩ : Fin (k+1))
  constructor
  · exact le_trans (by norm_num : (1.75:ℝ) ≤ 0.96*1.83)
      (mul_le_mul (by linarith) g (by norm_num) (by linarith))
  exact (mul_le_of_le_one_left (by linarith only [g]) (sub_le_self _ (by positivity))).trans t


lemma second_size (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    0.58*k ≤ second (tailW k x) len ∧ second (tailW k x) len ≤ endC k x*((k:ℝ)+1)*(2/3) := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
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
  have pd : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp (by omega)) (grow xp (by omega)))
  have vk : 0 < (k:ℝ) := by linarith
  have le : 1-2.35/(k:ℝ) ≤ raw k x (k+1) (Fin.last k) := by
    have l := log_le_sub_one_of_pos (pow_pos (div_pos xp (lp xp (Nat.succ_pos k))) k)
    rw [log_pow,log_div xp.ne' (lp xp (Nat.succ_pos k)).ne'] at l
    have h : -dg x k ≤ log x-log (L x (k+1)) := by
      unfold dg g
      linarith only [log_le_log (lp xp (show 0 < k by omega)) (bracketL xp (by omega) lo hi).1]
    have b : k*dg x k ≤ 2.35/(k:ℝ) := by
      rw [le_div_iff₀ vk]
      linarith only [(gap_scale (by omega : 60 ≤ k) lo hi).2]
    simp only [raw,Fin.val_last,if_pos (Nat.lt_succ_self k)]
    linarith only [l,b,mul_le_mul_of_nonneg_left h vk.le]
  have cap (i : ℕ) (h : i ∈ range k) : entry (tailW k x) i ≤ endC k x*dg x k := by
    have il := mem_range.mp h
    have u : endC k x = coeff k x (k+1) (Fin.last k)/dg x k := by
      have v : coeff k x k (Fin.last k) = 0 := by simp [coeff,raw]
      simp [endC,tailC,mixed,tiltE,v,tailW]
    rw [u,div_mul_cancel₀ _ pd.ne',entry,dif_pos (by omega),tailW,if_pos il,coeff,coeff,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (moment_pos xp (Nat.succ_pos k) k).le
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ((div_le_one vk).mpr (by linarith)))
      (raw_long_bounds hk lo hi _).2).trans le
  have b := sum_le_sum fun i h => mul_le_mul_of_nonneg_right (cap i h)
    (sq_nonneg (↑(i+1:ℕ):ℝ))
  simp only [mul_assoc,←mul_sum,squares,←t] at a
  rw [←t,←mul_sum,squares] at b
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos vk)
    linarith only [a,vk,sq_nonneg (k:ℝ),show 0 ≤ (k:ℝ)^3 by positivity]
  have el := (endpoint_size hk lo hi).1
  have pos : 0 ≤ endC k x := by linarith
  have u := mul_le_mul_of_nonneg_right (root_gap (by omega : 0 < k) lo hi).2
    (mul_nonneg pos (show 0 ≤ 2*(k:ℝ)+1 by positivity))
  linarith only [b,u,pos]

lemma negC_mean (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    0.31125*((k:ℝ)+1) ≤ ∑ i ∈ range k, negC k x i*(↑(i+1:ℕ):ℝ) ∧
    (∑ i ∈ range k, negC k x i*(↑(i+1:ℕ):ℝ)) < 0.43*((k:ℝ)+1) := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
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
  constructor <;> linarith only [lb,t,c,d,mul_le_mul_of_nonneg_right a p,mul_le_mul_of_nonneg_right b p,p]


end SharpT.Frontier.Nine.Ordering.Support.Middle
