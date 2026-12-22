import SupportMagnitude
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

def shortRoot (k : ℕ) (x : ℝ) := x/L x k
def longRoot (k : ℕ) (x : ℝ) := x/L x (k+1)

lemma root_bounds (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    let T := shortRoot k x
    let S := longRoot k x
    let d := dg x k
    1 ≤ T ∧ 0 < S ∧ S ≤ 1 ∧ d*S ≤ T-S ∧ T-S ≤ d*T ∧
    T ≤ 1.01 ∧ (k:ℝ)^2*(T-S) ≤ 2.1 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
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
      mul_le_mul_of_nonneg_right (gap_scale hk lo hi).2 tp.le]
  have cap : T ≤ 1.01 := by
    have v : (400:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    linarith only [s,u,mul_le_mul_of_nonneg_right v (sub_nonneg.mpr (s.trans t))]
  exact ⟨t,sp,s,by linarith only [e],by linarith only [f],cap,by linarith only [u,cap]⟩

def drive (k : ℕ) (x : ℝ) (i : ℕ) :=
  let T := shortRoot k x
  let S := longRoot k x
  let z := 1-6/(k:ℝ)
  (T-S)/dg x k - z*S + z*(i+1)*(T-S)

lemma drive_bounds (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    {i : ℕ} (ih : i+1 < k) :
    0 ≤ drive k x i ∧ (k:ℝ)*drive k x i ≤ 8.2 := by
  obtain ⟨a,b,c,d,e,_,v⟩ := root_bounds hk lo hi
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have p : (0:ℝ)<k := by linarith
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  let T := shortRoot k x
  let S := longRoot k x
  let z := 1-6/(k:ℝ)
  have ss : S ≤ T := c.trans a
  have zl : 0 ≤ z := sub_nonneg.mpr ((div_le_one p).mpr (by linarith))
  have zu : z ≤ 1 := sub_le_self _ (by positivity)
  have r : S ≤ (T-S)/dg x k := (le_div_iff₀ dp).mpr (by unfold S T;linarith only [d])
  have t : (T-S)/dg x k ≤ T := (div_le_iff₀ dp).mpr (by unfold S T;linarith only [e])
  have q : z*((i:ℝ)+1) ≤ k := (mul_le_of_le_one_left (by positivity) zu).trans
    (by exact_mod_cast ih.le)
  change 0 ≤ (T-S)/dg x k - z*S + z*((i:ℝ)+1)*(T-S) ∧
    (k:ℝ)*((T-S)/dg x k - z*S + z*((i:ℝ)+1)*(T-S)) ≤ 8.2
  constructor
  · exact add_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_left b.le zu).trans r))
      (mul_nonneg (by positivity) (sub_nonneg.mpr ss))
  have zz : (k:ℝ)*z*S = (k:ℝ)*S-6*S := by unfold z;field_simp;ring
  have first : (k:ℝ)*(T-S) ≤ 0.1 := by
    apply le_of_mul_le_mul_left _ p
    change (k:ℝ)^2*(T-S) ≤ 2.1 at v
    linarith only [v,lb]
  have v' : (k:ℝ)^2*(T-S) ≤ 2.1 := v
  have c' : S ≤ 1 := c
  have last := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (sub_nonneg.mpr ss)) p.le
  linear_combination first - zz + 6*c' + v' + (k:ℝ)*t + last


lemma negC_step (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) {i : ℕ} (ih : i+1 < k) :
    negC k x (i+1) = shortRoot k x * negC k x i +
      entry (coeff k x (k+1)) i * drive k x i := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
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

lemma step_bound (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    {i : ℕ} (ih : i+1 < k) :
    (0 ≤ negC k x i → negC k x i ≤ negC k x (i+1)) ∧
    ((k:ℝ)*negC k x i ≤ 1 → (k:ℝ)^2*(negC k x (i+1)-negC k x i) ≤ 0.1) := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have p : (0:ℝ) < k := by linarith
  have xp : 0 < x := by linarith
  obtain ⟨a,_,b,_,_,_,e⟩ := root_bounds hk lo hi
  obtain ⟨u,v⟩ := drive_bounds hk lo hi ih
  have s : 0 ≤ entry (coeff k x (k+1)) i := by
    rw [entry,dif_pos (by omega)]
    exact div_nonneg (raw_pos xp (by omega) _) (moment_pos xp (by omega) k).le
  have r : (k:ℝ)^2 * entry (coeff k x (k+1)) i ≤ 2.03 := by
    rw [entry,dif_pos (by omega)]
    exact (long_coeff hk lo hi _).2
  rw [negC_step hk lo ih]
  constructor
  · intro z
    exact (le_mul_of_one_le_left z a).trans (le_add_of_nonneg_right (mul_nonneg s u))
  intro g
  have f : (k:ℝ)^2*(shortRoot k x-1) ≤ 2.1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left b _) (sq_nonneg _)).trans e
  have m := mul_le_mul_of_nonneg_left g (mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr a))
  have n := mul_le_mul r v (mul_nonneg p.le u) (by norm_num)
  apply le_of_mul_le_mul_left _ p
  linarith only [m,n,lb,f]

end SharpT.Frontier.Nine.Ordering.Support
