import SupportMidWeight
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma root_bounds (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    let T := shortRoot k x
    let S := longRoot k x
    let d := dg x k
    1 ≤ T ∧ 0 < S ∧ S ≤ 1 ∧ d*S ≤ T-S ∧ T-S ≤ d*T ∧
    T ≤ 1.01 ∧ (k:ℝ)^2*(T-S) ≤ 2 := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  obtain ⟨a,b⟩ := bracketL xp kp lo hi
  let T := shortRoot k x
  let S := longRoot k x
  have t : 1 ≤ T := (one_le_div (lp xp kp)).mpr a
  have s : S ≤ 1 := (div_le_one (lp xp (Nat.succ_pos k))).mpr b
  have tp : 0 < T := by linarith
  have sp : 0 < S := div_pos xp (lp xp (Nat.succ_pos k))
  have l : log T-log S = dg x k := by
    unfold T S shortRoot longRoot dg g
    rw [log_div xp.ne' (lp xp kp).ne',log_div xp.ne' (lp xp (Nat.succ_pos k)).ne'];ring
  have e := log_le_sub_one_of_pos (div_pos tp sp)
  have f := log_le_sub_one_of_pos (inv_pos.mpr (div_pos tp sp))
  rw [log_div tp.ne' sp.ne',l,le_sub_iff_add_le,le_div_iff₀ sp] at e
  rw [log_inv,log_div tp.ne' sp.ne',l,inv_div,le_sub_iff_add_le,le_div_iff₀ tp] at f
  have u : (k:ℝ)^2*(T-S) ≤ 2*T := by
    linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_right (gap_scale (by omega : 60 ≤ k) lo hi).2 tp.le]
  have cap : T ≤ 1.01 := by
    have v : (400:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    linarith only [s,u,mul_le_mul_of_nonneg_right v (sub_nonneg.mpr (s.trans t))]
  have kt : (k:ℝ)*T ≤ k+1 := by
    have eq : ∑ i ∈ range k, T^(i+1) = x := power_total xp kp
    apply le_trans _ hi
    rw [←eq,show (k:ℝ)*T = ∑ _i ∈ range k, T by simp]
    exact sum_le_sum fun i _ => by rw [pow_succ];exact le_mul_of_one_le_left tp.le (one_le_pow₀ t)
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have kk := mul_le_mul_of_nonneg_left kt (mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) k))
  exact ⟨t,sp,s,by linarith only [e],by linarith only [f],cap,by linarith only [kk,(root_gap kp lo hi).2,mul_le_mul_of_nonneg_left f (sq_nonneg (k:ℝ))]⟩

def drive (k : ℕ) (x : ℝ) (i : ℕ) :=
  let T := shortRoot k x
  let S := longRoot k x
  let z := 1-2.35/(k:ℝ)
  (T-S)/dg x k - z*S + z*(i+1)*(T-S)

lemma drive_bounds (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    {i : ℕ} (ih : i+1 < k) :
    0 ≤ drive k x i ∧ (k:ℝ)*drive k x i ≤ 4.35 := by
  obtain ⟨a,b,c,d,e,_,v⟩ := root_bounds hk lo hi
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have p : (0:ℝ)<k := by linarith
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  let T := shortRoot k x
  let S := longRoot k x
  let z := 1-2.35/(k:ℝ)
  have ss : S ≤ T := c.trans a
  have zl : 0 ≤ z := sub_nonneg.mpr ((div_le_one p).mpr (by linarith))
  have zu : z ≤ 1 := sub_le_self _ (by positivity)
  have r : S ≤ (T-S)/dg x k := (le_div_iff₀ dp).mpr (by unfold S T;linarith only [d])
  have t : (T-S)/dg x k ≤ T := (div_le_iff₀ dp).mpr (by unfold S T;linarith only [e])
  have q : z*((i:ℝ)+1) ≤ (k:ℝ)-1 := (mul_le_of_le_one_left (by positivity) zu).trans
    (by rw [le_sub_iff_add_le];exact_mod_cast ih)
  change 0 ≤ (T-S)/dg x k - z*S + z*((i:ℝ)+1)*(T-S) ∧
    (k:ℝ)*((T-S)/dg x k - z*S + z*((i:ℝ)+1)*(T-S)) ≤ 4.35
  constructor
  · exact add_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_left b.le zu).trans r))
      (mul_nonneg (by positivity) (sub_nonneg.mpr ss))
  have zz : (k:ℝ)*z*S = (k:ℝ)*S-2.35*S := by unfold z;field_simp;ring
  have v' : (k:ℝ)^2*(T-S) ≤ 2 := v
  have c' : S ≤ 1 := c
  have last := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (sub_nonneg.mpr ss)) p.le
  linear_combination -zz + 2.35*c' + v' + (k:ℝ)*t + last


lemma negC_step (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) {i : ℕ} (ih : i+1 < k) :
    negC k x (i+1) = shortRoot k x * negC k x i +
      entry (coeff k x (k+1)) i * drive k x i := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have eq (m : ℕ) (im : i+1 < m) :
      coeff k x m (⟨i+1,by omega⟩ : Fin (k+1)) =
      (x/L x m)*coeff k x m ⟨i,by omega⟩ := by
    simp only [coeff,raw,if_pos im,if_pos (show i < m by omega),pow_succ]
    ring
  simp only [negC,entry,dif_pos (show i+1 < k+1 by omega),dif_pos (show i < k+1 by omega),
    tailC,mixed,tailW,if_pos ih,if_pos (show i<k by omega),tiltE,len,Nat.cast_succ,
    eq k ih,eq (k+1) (by omega),drive,shortRoot,longRoot]
  simp only [div_eq_mul_inv]
  ring

lemma step_bound (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    {i : ℕ} (ih : i+1 < k) :
    (0 ≤ negC k x i → negC k x i ≤ negC k x (i+1)) ∧
    ((k:ℝ)*negC k x i ≤ 1.05 → (k:ℝ)^2*(negC k x (i+1)-negC k x i) ≤ 0.186) := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have p : (0:ℝ) < k := by linarith
  have xp : 0 < x := by linarith
  obtain ⟨a,_,b,_,_,_,e⟩ := root_bounds hk lo hi
  obtain ⟨u,v⟩ := drive_bounds hk lo hi ih
  have s : 0 ≤ entry (coeff k x (k+1)) i := by
    rw [entry,dif_pos (by omega)]
    exact div_nonneg (raw_pos xp (by omega) _) (moment_pos xp (by omega) k).le
  have r : (k:ℝ)^2 * entry (coeff k x (k+1)) i ≤ 2.071 := by
    rw [entry,dif_pos (by omega)]
    exact (long_coeff hk lo hi _).2
  rw [negC_step hk lo ih]
  constructor
  · intro z
    exact (le_mul_of_one_le_left z a).trans (le_add_of_nonneg_right (mul_nonneg s u))
  intro g
  have f : (k:ℝ)^2*(shortRoot k x-1) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left b _) (sq_nonneg _)).trans e
  have m := mul_le_mul_of_nonneg_left g (mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr a))
  have n := mul_le_mul r v (mul_nonneg p.le u) (by norm_num)
  apply le_of_mul_le_mul_left _ p
  linarith only [m,n,lb,f]

lemma weights_decrease (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (i : ℕ) (ih : i+1 < k) :
    entry (tailW k x) (i+1) ≤ entry (tailW k x) i := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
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


end SharpT.Frontier.Nine.Ordering.Support.Middle
