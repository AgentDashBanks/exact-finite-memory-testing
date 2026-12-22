import Frontier.Parameters
noncomputable section
namespace SharpT.Frontier
open Grade Real Filter Topology

def Conveyor := ∀ x : ℝ, 2 ≤ x → exponent (x/(1+x)) ≤ ceiling x
def gap (x : ℝ) := (f x/g x-beta x)/2
def loss (x : ℝ) := rate x - exponent (x/(1+x))

lemma gap_cont : ContinuousAt gap 2 := by
  obtain ⟨fp,fg,sl,ta,_,_,_⟩ := tilt_ok (le_refl 2)
  have gp := fp.trans fg
  have xp : (0:ℝ)<2 := by norm_num
  have cf : ContinuousAt f 2 := by
    apply ContinuousAt.log (f := fun x : ℝ => R x⁻¹) _ (R_pos (inv_pos.mpr xp)).ne'
    unfold R
    fun_prop (disch := norm_num)
  have cg : ContinuousAt g 2 := by
    apply ContinuousAt.log _ (R_pos xp).ne'
    unfold R
    fun_prop
  have cs : ContinuousAt slack 2 := by
    have d : (1:ℝ)-2⁻¹^2 > 0 := by norm_num
    have a := inv_pos.mpr (R_pos (inv_pos.mpr xp))
    have l := R_gt (inv_pos.mpr xp)
    have char (t : ℝ) (pt : 0 < t) : (R t)⁻¹ + t*((R t)⁻¹)^2 = 1 := by
      have pos := R_pos pt
      have k := congrArg (fun y : ℝ => y*((R t)⁻¹)^2) (R_eq pt)
      dsimp at k
      rw [← mul_pow, mul_inv_cancel₀ pos.ne',one_pow,add_mul,
        sq ((R t)⁻¹),← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul] at k
      simpa only [sq] using k.symm
    have h : (R (2:ℝ)⁻¹)⁻¹+2⁻¹*((R 2⁻¹)⁻¹)^2=1 := char _ (inv_pos.mpr xp)
    have h1 : 1-2⁻¹*((R 2⁻¹)⁻¹)^2 ≠ 0 := by linarith
    have h2 : 1-(1+2)*(2⁻¹*((R 2⁻¹)⁻¹)^2) ≠ 0 := by
      have h3 : R 2⁻¹ < 3/2 := by nlinarith [R_eq (inv_pos.mpr xp)]
      have h4 : (2:ℝ)/3 < (R 2⁻¹)⁻¹ := by rw [← one_div, div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
      linarith
    have cr : ContinuousAt R 2 := by unfold R; fun_prop
    have ci : ContinuousAt (fun x : ℝ => R x⁻¹) 2 := by unfold R; fun_prop (disch := norm_num)
    unfold slack slope
    dsimp only
    fun_prop (disch := first | exact h1 | exact h2 | exact (R_pos xp).ne' |
      exact (R_pos (inv_pos.mpr xp)).ne' | positivity | norm_num)
  have ct : ContinuousAt tilt 2 :=
    (cg.add ((continuousAt_const.add ((cg.div cf fp.ne').mul cs)).log
      (show 1+g 2/f 2*slack 2 ≠ 0 by positivity))).div cf fp.ne'
  exact ((cf.div cg gp.ne').sub (continuousAt_const.div ct (zero_lt_one.trans ta).ne')).div_const _

theorem corner_of (upper : Conveyor) : ¬ DifferentiableAt ℝ exponent (2/3) := by
  intro h
  have eq (x : ℝ) (hx : 1 < x) : x/(1+x)/(1-x/(1+x))=x := by
    have q : 1-x/(1+x)=1/(1+x) := by field_simp
    rw [q]; field_simp
  have he : loss 2 = 0 := by
    unfold loss
    rw [rate_exact (by norm_num) (by norm_num),eq _ (by norm_num),sub_self]
  have ge : ∀ᶠ x in 𝓝 (2:ℝ), 0 ≤ loss x := by
    filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with x hx
    have pos : 0 < 1+x := by linarith
    have l := rate_upper (p:=x/(1+x)) ((lt_div_iff₀ pos).mpr (by linarith))
      ((div_lt_iff₀ pos).mpr (by linarith))
    rw [eq x hx] at l
    exact sub_nonneg.mpr l
  have dl : DifferentiableAt ℝ loss 2 := by
    have c : DifferentiableAt ℝ (fun x : ℝ => x/(1+x)) 2 :=
      differentiableAt_id.div (differentiableAt_const _ |>.add differentiableAt_id) (by norm_num)
    apply smooth_rate.sub
    exact DifferentiableAt.comp 2 (f:=fun x : ℝ => x/(1+x))
      (show DifferentiableAt ℝ exponent (2/(1+2)) by norm_num; norm_num at h; exact h) c
  have m : IsLocalMin loss 2 := ge.mono (fun _ a => he ▸ a)
  have dl0 := m.hasDerivAt_eq_zero dl.hasDerivAt
  set b := gap 2/2
  have pos : 0 < gap 2 := div_pos (sub_pos.mpr (tilt_ok (le_refl 2)).2.2.2.2.2.1) (by norm_num)
  have bp : 0 < b := by unfold b; positivity
  have ml : IsLocalMin (fun x => loss x-b*excess x) 2 := by
    filter_upwards [ge, gap_cont.eventually (lt_mem_nhds (show b < gap 2 by unfold b; linarith)),
      lt_mem_nhds (by norm_num : (1:ℝ)<2)] with x hl hg hx
    change loss 2-b*excess 2 ≤ loss x-b*excess x
    rw [he,excess_zero,mul_zero,sub_zero]
    rcases le_or_gt x 2 with l|l
    · have h0 : excess x ≤ 0 := sub_nonpos.mpr (log_le_log (by linarith) (R_ge hx l))
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos bp.le h0).trans hl)
    have e : rate x-ceiling x=gap x*excess x := by
      have gp : 0 < g x := log_pos (R_gt (by linarith))
      change log x / 2 * (1 + f x / g x)-_ = _
      unfold ceiling gap excess
      field_simp
      ring
    have u := upper x l.le
    have v := mul_le_mul_of_nonneg_right (le_of_lt hg) (sub_nonneg.mpr (strong_root l).le)
    change b*excess x ≤ gap x*excess x at v
    unfold loss
    linarith only [u,v,e]
  have dh := ml.hasDerivAt_eq_zero (dl.hasDerivAt.sub (excess_deriv.const_mul b))
  linarith
end SharpT.Frontier
