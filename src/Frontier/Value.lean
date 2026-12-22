import Frontier.Parameters
noncomputable section
namespace SharpT.Frontier
open Grade Real
lemma Rhalf : R (2:ℝ)⁻¹ = (1+√3)/2 := by unfold R; norm_num

theorem corner_value : exponent (2/3) = log (1+√3)/2 := by
  rw [rate_exact (by norm_num) le_rfl, show (2:ℝ)/3/(1-2/3)=2 by norm_num,rate,Rtwo,Rhalf,
    log_div (by positivity) (by norm_num)]
  have l := log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring

theorem rate_derivative : HasDerivAt rate
    ((1 + (2/3)*(f 2/g 2) - (1-1/√3)/2)/4) 2 := by
  have h : HasDerivAt g (1/6) 2 := by
    have v := ((hasDerivAt_id' (2:ℝ)).log (by norm_num)).sub excess_deriv
    have e : g = (fun x => log x) - excess := by
      ext x
      simp [excess]
    rw [e]
    convert v using 1
    norm_num
  have q : HasDerivAt f (-(1-1/√3)/4) 2 := by
    have i := (hasDerivAt_id' (2:ℝ)).inv (by norm_num)
    have r := (((i.const_mul 4).const_add 1).sqrt (by norm_num)).const_add 1
    have t : HasDerivAt (fun t : ℝ => R t⁻¹) _ 2 := r.div_const 2
    have a := t.log (R_pos (inv_pos.mpr (by norm_num : (0:ℝ)<2))).ne'
    convert a using 1
    rw [Rhalf]
    norm_num
    field_simp
    linear_combination (-4*√3)*sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have gp : 0 < g 2 := log_pos (R_gt (by norm_num))
  have a := (((hasDerivAt_id' (2:ℝ)).log (by norm_num)).div_const 2).mul
    ((q.div h gp.ne').const_add 1)
  convert a using 1
  change _ = 1 / 2 / 2 * (1 + f 2/g 2) + log 2 / 2 * _
  rw [show log 2=g 2 by simp [g,Rtwo]]
  field_simp
  ring
end SharpT.Frontier

namespace SharpT.Frontier
open Real Grade
theorem old_derivative :
    HasDerivAt (fun p : ℝ => rate (p/(1-p)))
    ((1 + (2/3)*(f 2/g 2) - (1-1/√3)/2)/4*9) (2/3) := by
  have e : HasDerivAt rate
      ((1 + (2/3)*(f 2/g 2) - (1-1/√3)/2)/4) ((fun p : ℝ => p/(1-p)) (2/3)) := by
    dsimp only
    rw [show (2:ℝ)/3/(1-2/3)=2 by norm_num]
    exact rate_derivative
  have od : HasDerivAt (fun p : ℝ => p/(1-p)) 9 (2/3) := by
    have h := hasDerivAt_id' ((2:ℝ)/3)
    convert h.div (h.const_sub 1) (by norm_num) using 1
    norm_num
  exact e.comp (2/3) od
end SharpT.Frontier
