import SupportSlopeBounds
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def curve (k : ℕ) (t : ℝ) := log (L (exp t) k)
def atom (k i : ℕ) (t : ℝ) := exp ((↑(i+1:ℕ):ℝ)*(t-curve k t)-t)
def mean (k : ℕ) (t : ℝ) := ∑ i ∈ range k, atom k i t * (↑(i+1:ℕ):ℝ)
def secondMoment (k : ℕ) (t : ℝ) := ∑ i ∈ range k, atom k i t * (↑(i+1:ℕ):ℝ)^2
def speed (k : ℕ) (t : ℝ) := 1-1/mean k t

lemma atoms_sum (kp : 0 < k) (t : ℝ) : ∑ i ∈ range k, atom k i t = 1 := by
  have ep := exp_pos t
  have u (i : ℕ) : atom k i t = (exp t/L (exp t) k)^(i+1)/exp t := by
    rw [atom,curve,exp_sub,exp_nat_mul,exp_sub,exp_log (lp ep kp)]
  simp_rw [u]
  rw [←sum_div,power_total ep kp,div_self ep.ne']

lemma mean_one (kp : 0 < k) (t : ℝ) : 1 ≤ mean k t := by
  rw [←atoms_sum kp t]
  apply sum_le_sum
  intro i _
  apply le_mul_of_one_le_right (exp_pos _).le
  exact_mod_cast (show 1 ≤ i+1 by omega)

open Filter Topology
lemma curve_smooth (l : 2 ≤ k) (h : k ≤ 4) (t : ℝ) :
    DifferentiableAt ℝ (curve k) t := by
  have smooth : DifferentiableAt ℝ (fun v => L v k) (exp t) := by
    have ep := exp_pos t
    interval_cases k
    · have eq : (fun v => L v 2) =ᶠ[𝓝 (exp t)] Grade.R := by
        filter_upwards [lt_mem_nhds ep] with v hv using L_two hv
      have d := (((hasDerivAt_id' (exp t)).const_mul 4).const_add 1).sqrt (by linarith)
      exact ((d.const_add 1).div_const 2).differentiableAt.congr_of_eventuallyEq eq
    · have eq : (fun v => L v 3) =ᶠ[𝓝 (exp t)] U := by
        filter_upwards [lt_mem_nhds ep] with v hv using cubic_root hv
      exact (U_derivative ep).differentiableAt.congr_of_eventuallyEq eq
    exact (Fifth.dw ep).differentiableAt
  exact (smooth.comp t (hasDerivAt_exp t).differentiableAt).log (lp (exp_pos t) (by omega : 0 < k)).ne'

lemma atom_deriv {t a : ℝ} (d : HasDerivAt (curve k) a t) (i : ℕ) :
    HasDerivAt (atom k i) (atom k i t * ((↑(i+1:ℕ):ℝ)*(1-a)-1)) t := by
  exact ((((hasDerivAt_id' t).sub d).const_mul (↑(i+1:ℕ):ℝ)).sub (hasDerivAt_id' t)).exp

lemma curve_deriv (l : 2 ≤ k) (h : k ≤ 4) (t : ℝ) :
    HasDerivAt (curve k) (speed k t) t := by
  let a := deriv (curve k) t
  have d : HasDerivAt (curve k) a t := (curve_smooth l h t).hasDerivAt
  have kp : 0 < k := by omega
  have z := HasDerivAt.sum (u:=range k) fun i _ => atom_deriv d i
  have e : (fun v => ∑ i ∈ range k, atom k i v) = fun _ => 1 := funext (atoms_sum kp)
  rw [e] at z
  have q := z.unique (hasDerivAt_const t (1:ℝ))
  simp only [mul_sub,mul_one,sum_sub_distrib,atoms_sum kp,←mul_assoc,←sum_mul] at q
  have mp : 0 < mean k t := zero_lt_one.trans_le (mean_one kp t)
  have b : speed k t = a := by
    have c : 1/mean k t = 1-a := by
      rw [div_eq_iff mp.ne']
      unfold mean
      linarith only [q]
    rw [speed,c]; ring
  rw [b];exact d
end SharpT.Frontier.Nine.Ordering.Support.Middle
