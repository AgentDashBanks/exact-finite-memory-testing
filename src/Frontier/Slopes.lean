import Frontier.Main
noncomputable section
namespace SharpT.Frontier
open Grade Real Filter Topology
def odds (p : ℝ) := p/(1-p)
def old (p : ℝ) := rate (odds p)
def rise (F : ℝ → ℝ) (h : ℝ) := (F (2/3+h)-F (2/3))/h
def separation := 3*gap 2

lemma odds_at : odds (2/3)=2 := by norm_num [odds]
lemma odds_deriv : HasDerivAt odds (9:ℝ) (2/3) := by
  have h := hasDerivAt_id' ((2:ℝ)/3)
  convert h.div (h.const_sub 1) (by norm_num) using 1
  norm_num
lemma old_smooth : DifferentiableAt ℝ old (2/3) := by
  have h : DifferentiableAt ℝ rate (odds (2/3)) := by rw [odds_at]; exact smooth_rate
  exact h.comp _ odds_deriv.differentiableAt

lemma shift : Tendsto (fun h : ℝ => 2/3+h) (𝓝 0) (𝓝 (2/3)) := by
  simpa using (tendsto_const_nhds (x:=(2:ℝ)/3) (f:=𝓝 (0:ℝ))).add tendsto_id

lemma rates_align : old (2/3)=exponent (2/3) := (rate_exact (by norm_num) le_rfl).symm

theorem left_slope :
    Tendsto (rise exponent) (𝓝[<] 0) (𝓝 (deriv old (2/3))) := by
  have l : Tendsto (rise old) (𝓝[<] 0) (𝓝 (deriv old (2/3))) := by
    unfold rise
    simpa only [div_eq_inv_mul,smul_eq_mul] using
      (old_smooth.hasDerivAt.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE 0))
  apply l.congr'
  have t := shift.mono_left (nhdsWithin_le_nhds (s:=Set.Iio 0))
  filter_upwards [self_mem_nhdsWithin,t.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<2/3))]
    with h hl hu
  change h < 0 at hl
  unfold rise
  rw [rates_align,rate_exact hu (by linarith)]
  rfl

theorem separation_pos : 0 < separation := mul_pos (by norm_num)
  (div_pos (sub_pos.mpr (tilt_ok (le_refl 2)).2.2.2.2.2.1) (by norm_num))

theorem right_slope {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, rise exponent h ≤ deriv old (2/3)-separation+ε := by
  have t := shift.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have go : Tendsto (fun h => gap (odds (2/3+h))) (𝓝[>] 0) (𝓝 (gap 2)) := by
    have l := odds_deriv.continuousAt.tendsto.comp t
    rw [odds_at] at l
    exact gap_cont.tendsto.comp l
  have hd : HasDerivAt excess (1/3) (odds (2/3)) := by rw [odds_at]; exact excess_deriv
  have de : HasDerivAt (fun p => excess (odds p)) 3 (2/3) := by
    have k := hd.comp (2/3) odds_deriv
    norm_num at k
    exact k
  have a : Tendsto (rise old) (𝓝[>] 0) (𝓝 (deriv old (2/3))) := by
    unfold rise
    simpa only [div_eq_inv_mul,smul_eq_mul] using old_smooth.hasDerivAt.tendsto_slope_zero_right
  have d : Tendsto (rise (fun p => excess (odds p))) (𝓝[>] 0) (𝓝 3) := by
    unfold rise
    simpa only [div_eq_inv_mul,smul_eq_mul] using de.tendsto_slope_zero_right
  have ev := (a.sub (go.mul d)).eventually (gt_mem_nhds
    (show deriv old (2/3) - gap 2*3 < deriv old (2/3)-separation+ε by unfold separation; linarith))
  filter_upwards [ev,self_mem_nhdsWithin,t.eventually (gt_mem_nhds (by norm_num : (2:ℝ)/3<1))]
    with h v h0 hl
  change 0 < h at h0
  change 2/3+h < 1 at hl
  apply le_trans _ (le_of_lt v)
  set p := 2/3+h
  have q : 0 < 1-p := by linarith
  have hx : 2 ≤ odds p := (le_div_iff₀ q).mpr (by unfold p; linarith)
  have u := strong_upper (show 1/2 < p by unfold p; linarith) hl hx (div_mul_cancel₀ _ q.ne')
  have e : old p-ceiling (odds p)=gap (odds p)*excess (odds p) := by
    have gp : 0 < g (odds p) := log_pos (R_gt (by linarith))
    change log (odds p)/2*(1+ f (odds p)/g (odds p))-_ = _
    unfold ceiling gap excess
    field_simp
    ring
  change (exponent p-exponent (2/3))/h ≤ (old p-old (2/3))/h -
    gap (odds p)*((excess (odds p)-excess (odds (2/3)))/h)
  rw [rates_align,odds_at,excess_zero,sub_zero,← mul_div_assoc,← sub_div,div_le_div_iff_of_pos_right h0]
  linarith only [e,u]
end SharpT.Frontier
