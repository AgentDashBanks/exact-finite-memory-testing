import Frontier.Three
noncomputable section
namespace SharpT.Frontier.Nine
open Real Grade Filter Topology
variable {x v p : ℝ}

def slope9 : ℝ := 9/4*(1-(1-1/√3)/2+2/3*chord 2)
def predicted (p : ℝ) := formula (odds p)
def adjust (x : ℝ) := (f x/g x-chord x)/2

lemma align (hx : 0 < x) : rate x - formula x = adjust x * excess x := by
  have gp : 0 < g x := log_pos (R_gt hx)
  change log x/2*(1+f x/g x) - _ = _
  unfold formula adjust excess
  field_simp
  ring

lemma anchor : predicted (2/3)=exponent (2/3) := by
  rw [← rates_align,old,predicted,odds_at]
  linarith [align (by norm_num : (0:ℝ)<2),show adjust 2 * excess 2 = 0 by rw [excess_zero,mul_zero]]

theorem predicted_derivative : Tendsto (rise predicted) (𝓝[>] 0) (𝓝 slope9) := by
  have t := shift.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have l := odds_deriv.continuousAt.tendsto.comp t
  rw [odds_at] at l
  have xp : (0:ℝ)<2 := by norm_num
  have c : ContinuousAt adjust 2 := by
    have a : ContinuousAt f 2 := by
      have r : ContinuousAt (fun y : ℝ => R y⁻¹) 2 := by
        unfold R; fun_prop (disch := norm_num)
      exact r.log (R_pos (inv_pos.mpr xp)).ne'
    have b : ContinuousAt g 2 := by
      have r : ContinuousAt R 2 := by unfold R; fun_prop
      exact r.log (R_pos xp).ne'
    exact ((a.div b (log_pos (R_gt xp)).ne').sub (chord_cont xp)).div_const 2
  have hd : HasDerivAt excess (1/3) (odds (2/3)) := by rw [odds_at]; exact excess_deriv
  have de : HasDerivAt (fun p => excess (odds p)) 3 (2/3) := by
    have k := hd.comp (2/3) odds_deriv
    norm_num at k
    exact k
  have d : Tendsto (rise (fun p => excess (odds p))) (𝓝[>] 0) (𝓝 3) := by
    unfold rise
    simpa only [div_eq_inv_mul,smul_eq_mul] using de.tendsto_slope_zero_right
  have a : Tendsto (rise old) (𝓝[>] 0)
      (𝓝 ((1+(2/3)*(f 2/g 2)-(1-1/√3)/2)/4*9)) := by
    unfold rise old odds
    simpa only [div_eq_inv_mul,smul_eq_mul] using old_derivative.tendsto_slope_zero_right
  have y := a.sub ((c.tendsto.comp l).mul d)
  rw [show (1+(2/3)*(f 2/g 2)-(1-1/√3)/2)/4*9-adjust 2*3=slope9 by
    unfold slope9 adjust; ring] at y
  apply y.congr'
  filter_upwards [l.eventually (lt_mem_nhds xp)] with h h0
  change 0 < odds (2/3+h) at h0
  change (old (2/3+h)-old (2/3))/h - adjust (odds (2/3+h))*
    ((excess (odds (2/3+h))-excess (odds (2/3)))/h) =
    (predicted (2/3+h)-predicted (2/3))/h
  rw [odds_at,excess_zero,sub_zero,anchor,rates_align,← mul_div_assoc,← sub_div]
  congr 1
  unfold old predicted
  linarith only [align h0]

end SharpT.Frontier.Nine
