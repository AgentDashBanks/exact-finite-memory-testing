import SupportPoly
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma power_total (xp : 0 < x) (kp : 0 < k) :
    (∑ i ∈ range k, (x/L x k)^(i+1)) = x := by
  simp_rw [pow_succ]
  rw [←sum_mul]
  change AnyWindow.total x (L x k) k * (x/L x k) = x
  rw [(specL xp kp).2,mul_div_cancel₀ _ (lp xp kp).ne']

lemma power_price {T S d : ℝ} (tp : 1 ≤ T) (sp : 0 < S) (sh : S ≤ 1)
    (dp : 0 ≤ d) (e : log T-log S = d) (j : ℕ) (jh : j ≤ k+1) :
    S^(k+1)*(j*d) ≤ T^j-S^j ∧
    (1-((k:ℝ)+1)*d)*(T^j-S^j) ≤ S^(k+1)*(j*d) := by
  have t0 : 0 < T := by linarith
  have p := pow_pos sp j
  have t := pow_pos t0 j
  have a : S^(k+1) ≤ S^j := pow_le_pow_of_le_one sp.le sh jh
  have b : S^j ≤ T^j := pow_le_pow_left₀ sp.le (sh.trans tp) _
  have l : log (T^j/S^j) = j*d := by
    rw [log_div t.ne' p.ne',log_pow,log_pow,←mul_sub,e]
  have u := log_le_sub_one_of_pos (div_pos t p)
  rw [l,le_sub_iff_add_le,le_div_iff₀ p] at u
  have v := log_le_sub_one_of_pos (inv_pos.mpr (div_pos t p))
  rw [log_inv,l,inv_div,le_sub_iff_add_le,le_div_iff₀ t] at v
  have m : (1-((k:ℝ)+1)*d)*T^j ≤ S^(k+1) := by
    have w := log_le_sub_one_of_pos (div_pos (pow_pos sp (k+1)) t)
    rw [log_div (pow_pos sp _).ne' t.ne',log_pow,log_pow,Nat.cast_succ,le_sub_iff_add_le,
      le_div_iff₀ t] at w
    have jl : (j:ℝ) ≤ k+1 := by exact_mod_cast jh
    rw [←e]
    linarith only [w,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right jl (log_nonneg tp)) t.le]
  constructor
  · linarith only [u,mul_le_mul_of_nonneg_right a (show 0 ≤ (j:ℝ)*d by positivity)]
  rcases le_total 0 (1-((k:ℝ)+1)*d) with pos|neg
  · linarith only [mul_le_mul_of_nonneg_left v pos,
      mul_le_mul_of_nonneg_right m (show 0 ≤ (j:ℝ)*d by positivity)]
  exact (mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr b)).trans (by positivity)

lemma sum_first (k : ℕ) : ∑ i ∈ range k, (↑(i+1:ℕ):ℝ) = (k:ℝ)*(k+1)/2 := by
  induction k with
  | zero => simp
  | succ k h => rw [sum_range_succ,h,Nat.cast_succ];ring

theorem root_gap (kp : 0 < k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    2 ≤ dg x k*((k:ℝ)+1)*(k+2) ∧ dg x k*k*(k+1) ≤ 2 := by
  have xp : 0 < x := lt_of_lt_of_le (by exact_mod_cast kp) lo
  let T := x/L x k
  let S := x/L x (k+1)
  let d := dg x k
  have p := lp xp kp
  have l := lp xp (Nat.succ_pos k)
  have sp : 0 < S := div_pos xp l
  obtain ⟨t,s⟩ := bracketL xp kp lo hi
  have dp : 0 < d := sub_pos.mpr (log_lt_log p (grow xp kp))
  have e : log T-log S = d := by
    unfold T S d dg g
    rw [log_div xp.ne' p.ne',log_div xp.ne' l.ne'];ring
  have a (i : ℕ) (h : i ∈ range k) :=
    power_price (k:=k) (T:=T) ((one_le_div p).mpr t) sp ((div_le_one l).mpr s) dp.le e
      (i+1) (by have := mem_range.mp h;omega)
  have z : ∑ i ∈ range k, (T^(i+1)-S^(i+1)) = S^(k+1) := by
    have w : ∑ i ∈ range (k+1), S^(i+1) = x := power_total xp (by omega)
    rw [sum_range_succ] at w
    rw [sum_sub_distrib,show ∑ i ∈ range k, T^(i+1) = x from power_total xp kp]
    linarith only [w]
  have upper := sum_le_sum fun i h => (a i h).1
  have lower := sum_le_sum fun i h => (a i h).2
  rw [←mul_sum,←sum_mul,sum_first,z] at upper
  rw [←mul_sum,z,←mul_sum,←sum_mul,sum_first] at lower
  change 2 ≤ d*((k:ℝ)+1)*(k+2) ∧ d*k*(k+1) ≤ 2
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos sp (k+1))
    linarith only [lower]
  apply le_of_mul_le_mul_left _ (pow_pos sp (k+1))
  linarith only [upper]


lemma gap_scale (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    1.94 ≤ dg x k*(k:ℝ)^2 ∧ dg x k*(k:ℝ)^2 ≤ 2 := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  obtain ⟨a,b⟩ := root_gap kp lo hi
  have c : 1.94*((k:ℝ)+1)*(k+2) ≤ 2*(k:ℝ)^2 := by nlinarith
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_left c dp.le]
  linarith only [b,mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) k)]

end SharpT.Frontier.Nine.Ordering.Support
