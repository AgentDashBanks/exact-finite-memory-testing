import SupportRootCurve
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def accel (k : ℕ) (t : ℝ) :=
  (secondMoment k t-(mean k t)^2)/(mean k t)^3

lemma speed_deriv (l : 2 ≤ k) (h : k ≤ 4) (t : ℝ) :
    HasDerivAt (speed k) (accel k t) t := by
  have kp : 0 < k := by omega
  have m := mean_one kp t
  have mp : 0 < mean k t := by linarith
  have q := HasDerivAt.sum (u:=range k) fun i _ =>
    (atom_deriv (curve_deriv l h t) i).mul_const (↑(i+1:ℕ):ℝ)
  have e (i : ℕ) :
      atom k i t*((↑(i+1:ℕ):ℝ)*(1-speed k t)-1)*(↑(i+1:ℕ):ℝ) =
      atom k i t*(↑(i+1:ℕ):ℝ)^2*(1-speed k t)-atom k i t*(↑(i+1:ℕ):ℝ) := by ring
  simp_rw [e] at q
  rw [sum_sub_distrib,←sum_mul] at q
  have d : HasDerivAt (mean k) (secondMoment k t*(1-speed k t)-mean k t) t := q
  convert ((hasDerivAt_const t (1:ℝ)).div d mp.ne').const_sub 1 using 1
  unfold accel speed
  field_simp
  <;> ring

theorem speed_limits (kp : 0 < k) (t : ℝ) :
    0 ≤ speed k t ∧ speed k t ≤ 1 := by
  have m := mean_one kp t
  have mp : 0 < mean k t := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one mp).mpr m),sub_le_self _ (by positivity)⟩

lemma dispersion (kp : 0 < k) (t u : ℝ) :
    (∑ i ∈ range k, atom k i t * ((↑(i+1:ℕ):ℝ)-u)^2) =
    secondMoment k t - (mean k t)^2 + (mean k t-u)^2 := by
  have id (i : ℕ) : atom k i t * ((↑(i+1:ℕ):ℝ)-u)^2 =
      atom k i t * (↑(i+1:ℕ):ℝ)^2 - atom k i t*(↑(i+1:ℕ):ℝ)*(2*u)+atom k i t*u^2 := by ring
  simp_rw [id]
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_mul,atoms_sum kp]
  unfold mean secondMoment
  ring

theorem accel_limits (kp : 0 < k) (t : ℝ) :
    0 ≤ accel k t ∧ accel k t ≤ ((k:ℝ)-1)^2/4 := by
  have m := mean_one kp t
  have mp : 0 < mean k t := by linarith
  let d := ((k:ℝ)+1)/2
  let y := ((k:ℝ)-1)^2/4
  have p : 0 ≤ secondMoment k t - (mean k t)^2 := by
    have z := dispersion kp t (mean k t)
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at z
    rw [←z]
    exact sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)
  have b : secondMoment k t - (mean k t)^2 ≤ y := by
    have z := sum_le_sum (s:=range k) (f:=fun i => atom k i t*((↑(i+1:ℕ):ℝ)-d)^2)
      (g:=fun i => atom k i t*y) (fun i hi => by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        have e : (↑(i+1:ℕ):ℝ) ≤ k := by exact_mod_cast mem_range.mp hi
        have f : (1:ℝ) ≤ (↑(i+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i+1 by omega)
        unfold d y
        nlinarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f)])
    rw [dispersion kp,←sum_mul,atoms_sum kp,one_mul] at z
    linarith only [z,sq_nonneg (mean k t-d)]
  exact ⟨div_nonneg p (pow_pos mp _).le,
    (div_le_self p (one_le_pow₀ m)).trans b⟩
end SharpT.Frontier.Nine.Ordering.Support.Middle
