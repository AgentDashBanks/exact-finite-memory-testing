import SupportTilt
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 3000000

variable {k m n : ℕ} [NeZero n] {x t : ℝ}

def len (j : Fin (k+1)) := (j.val:ℝ)+1
def raw (k : ℕ) (x : ℝ) (m : ℕ) (j : Fin (k+1)) :=
  if j.val < m then (x/L x m)^j.val else 0
def moment (k : ℕ) (x : ℝ) (m : ℕ) :=
  ∑ j, raw k x m j * len j
def coeff (k : ℕ) (x : ℝ) (m : ℕ) (j : Fin (k+1)) :=
  raw k x m j / moment k x m
def tiltE (k : ℕ) (x : ℝ) (j : Fin (k+1)) :=
  (coeff k x (k+1) j-coeff k x k j)/dg x k
def tiltH (k : ℕ) (x t : ℝ) (v : Fin n → ℝ) (i : Fin n) (j : Fin (k+1)) :=
  (len j*(log x-log t-g x k) + (log (v i)-log (v (back n j.val i))))/dg x k

lemma cut_sum (F : ℕ → ℝ) (h : m ≤ k+1) :
    (∑ j : Fin (k+1), if j.val < m then F j.val else 0) = ∑ j ∈ range m, F j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then F j else 0) (k+1),←sum_filter]
  have e : (range (k+1)).filter (fun j => j < m) = range m := by
    ext j
    simp; omega
  rw [e]

lemma raw_total (xp : 0 < x) (mp : 0 < m) (cap : m ≤ k+1) :
    (∑ j, raw k x m j) = L x m :=
  (cut_sum (fun j => (x/L x m)^j) cap).trans (specL xp mp).2

lemma raw_pos (xp : 0 < x) (mp : 0 < m) (j : Fin (k+1)) : 0 ≤ raw k x m j := by
  have := lp xp mp
  unfold raw
  split <;> positivity

lemma moment_pos (xp : 0 < x) (mp : 0 < m) (k : ℕ) : 0 < moment k x m := by
  apply sum_pos' (fun j _ => mul_nonneg (raw_pos xp mp j) (by unfold len;positivity))
  exact ⟨0,mem_univ _,by simp [raw,len,mp]⟩

lemma coeff_mean (xp : 0 < x) (mp : 0 < m) (k : ℕ) :
    ∑ j, coeff k x m j*len j = 1 := by
  unfold coeff
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div]
  exact div_self (moment_pos xp mp k).ne'

omit [NeZero n] in
lemma selected (dp : 0 < dg x k) {u : Fin n → ℝ} (bit : ∀ i, u i=0 ∨ u i=1)
    (i : Fin n) (j : Fin (k+1)) :
    coeff k x k j + dg x k*u i*tiltE k x j = coeff k x (sizes k u i) j := by
  unfold tiltE sizes
  rcases bit i with h|h
  · simp [h]
  · simp only [h,one_ne_zero,if_false,mul_one,mul_div_cancel₀ _ dp.ne']
    ring

lemma tilt_exp (xp : 0 < x) (tp : 0 < t) (kp : 0 < k) (dp : 0 < dg x k)
    (v : Fin n → ℝ) (vp : ∀ i, 0 < v i)
    {u : Fin n → ℝ} (bit : ∀ i, u i=0 ∨ u i=1)
    (i : Fin n) (j : Fin (k+1)) :
    let m := sizes k u i
    (x/L x m)^j.val * exp (-(dg x k*(tiltH k x t v i j-len j*u i))) =
      L x m/(x*v i) * (t^(j.val+1)*v (back n j.val i)) := by
  let m := sizes k u i
  have mp : 0 < m := by unfold m sizes;split <;> omega
  have lp' := lp xp mp
  have gm : g x m = g x k+dg x k*u i := by
    unfold m sizes dg
    rcases bit i with e|e <;> simp [e]
  have arg : -(dg x k*(tiltH k x t v i j-len j*u i)) =
      ((j.val+1:ℕ):ℝ) * log (t*L x m/x) + log (v (back n j.val i)) - log (v i) := by
    rw [log_div (by positivity) xp.ne',log_mul tp.ne' lp'.ne',Nat.cast_add,Nat.cast_one]
    unfold tiltH len
    rw [mul_sub,mul_div_cancel₀ _ dp.ne']
    unfold g at *
    linear_combination -(j.val+1:ℝ)*gm
  dsimp only
  rw [arg,exp_sub,exp_add,exp_nat_mul,exp_log (by positivity),exp_log (vp _),exp_log (vp _)]
  change (x/L x m)^j.val * ((t*L x m/x)^(j.val+1)*v (back n j.val i)/v i) =
    L x m/(x*v i) * (t^(j.val+1)*v (back n j.val i))
  have vpos := vp i
  rw [pow_succ,pow_succ,div_pow,div_pow,mul_pow]
  field_simp
  ring

lemma tilt_law (xp : 0 < x) (tp : 0 < t) (kp : 0 < k) (dp : 0 < dg x k)
    (v : Fin n → ℝ) (vp : ∀ i, 0 < v i)
    {u : Fin n → ℝ} (bit : ∀ i, u i=0 ∨ u i=1)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i)
    (i : Fin n) :
    ∑ j, coeff k x (sizes k u i) j * exp (-(dg x k*(tiltH k x t v i j-len j*u i))) =
      ∑ j, coeff k x (sizes k u i) j := by
  let m := sizes k u i
  have mp : 0 < m := by unfold m sizes;split <;> omega
  have cap : m ≤ k+1 := by unfold m sizes;split <;> omega
  unfold coeff
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div,←sum_div,raw_total xp mp cap]
  congr 1
  let F (j : ℕ) := t^(j+1)*v (back n j i)
  calc
    _ = ∑ j : Fin (k+1), (L x m/(x*v i))*(if j.val < m then F j.val else 0) := by
      apply sum_congr rfl
      intro j _
      unfold raw
      change (if j.val < m then (x/L x m)^j.val else 0)*_ = _
      split
      · exact tilt_exp xp tp kp dp v vp bit i j
      · simp
    _ = L x m := by
      rw [←mul_sum,cut_sum F cap]
      change L x m/(x*v i)*transfer (sizes k u) t v i = _
      rw [←law,div_mul_cancel₀ _ (mul_pos xp (vp i)).ne']

def WeightBound (k : ℕ) (x t : ℝ) (v u : Fin n → ℝ) (w : Fin (k+1) → ℝ) :=
  ∀ i j, w j = 0 ∨ w j ≤ coeff k x (sizes k u i) j*
    (1-dg x k*(tiltH k x t v i j-len j*u i)/3)

/-- Equation (11) for actual tilted periodic solutions, with the
    normalization, pure means and logarithmic endpoint derived above. -/
theorem tilt_growth (xp : 0 < x) (tp : 0 < t) (kp : 0 < k)
    (v : Fin n → ℝ) (vp : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (bit : ∀ i, u i=0 ∨ u i=1)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i)
    (w : Fin (k+1) → ℝ) (bd : WeightBound k x t v u w) :
    dg x k/2 * energy w (tiltE k x) len u (tiltH k x t v) ≤
      n*(log x-log t-g x k)/dg x k - ∑ i, u i := by
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  let h := fun _ : Fin n => (log x-log t-g x k)/dg x k
  have mp (i) : 0 < sizes k u i := by unfold sizes;split <;> omega
  have shift (j : Fin (k+1)) : ∑ i, tiltH k x t v i j = len j * ∑ i, h i := by
    have lag : ∑ i, log (v (back n j.val i)) = ∑ i, log (v i) :=
      Equiv.sum_comp (back n j.val) (fun i => log (v i))
    unfold tiltH h
    rw [←sum_div,sum_add_distrib,sum_sub_distrib,lag,sub_self,add_zero,sum_const,sum_const]
    simp only [nsmul_eq_mul]
    ring
  have out : (∑ i, h i) = n*(log x-log t-g x k)/dg x k := by
    simp [h,mul_div_assoc]
  rw [←out]
  apply tangent (coeff k x k) _ _ _ _ _ _ _ dp (coeff_mean xp kp k) shift
  · intro i j
    rw [selected dp bit]
    exact div_nonneg (raw_pos xp (mp i) j) (moment_pos xp (mp i) k).le
  · intro i
    simp_rw [selected dp bit]
    exact coeff_mean xp (mp i) k
  · intro i
    simp_rw [selected dp bit]
    exact tilt_law xp tp kp dp v vp bit law i
  · intro i j
    rw [selected dp bit]
    exact bd i j

end SharpT.Frontier.Nine.Ordering.Support
