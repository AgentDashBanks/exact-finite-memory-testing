import Frontier.Quarter
noncomputable section
namespace SharpT.Frontier.Nine
open Real Grade Filter Topology
variable {x v p : ℝ}

lemma Uthree : U 3 = 3 := by
  have h := (spec (by norm_num : (0:ℝ)<3)).2
  have e : residual 3 3 = 0 := by norm_num [residual]
  have p : (0:ℝ) < 3 := by norm_num
  rcases lt_trichotomy (U 3) 3 with l|l|l
  · linarith [decreasing p (Upos p) l]
  · exact l
  linarith [decreasing p p l]

lemma U_derivative (hv : 0 < v) :
    HasDerivAt U ((U v+v+v)/(U v^2+U v*U v+U v^2-U v-U v-v)) v := by
  let B := fun t : ℝ => U t^2+U t*U v+U v^2-U t-U v-t
  have h : 0 < B v := by
    have p := RU hv
    unfold B
    nlinarith [R_eq hv,R_gt hv]
  have c : ContinuousAt B v := by
    have e := Ucont hv
    unfold B; fun_prop
  have d : ContinuousAt (fun t => (U v+t+v)/B t) v :=
    ((continuousAt_const.add continuousAt_id).add continuousAt_const).div c h.ne'
  have eq (t : ℝ) (ht : 0<t) : U t ^ 3 = U t ^ 2 + t*U t + t^2 := by
    simpa [root] using characteristic (k:=3) ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (d.tendsto.mono_left (nhdsWithin_le_nhds (s:={v}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hv),
    mem_nhdsWithin_of_mem_nhds (c.eventually (lt_mem_nhds h))] with t ne ht bt
  change t ≠ v at ne
  change 0 < B t at bt
  rw [slope_def_field]
  apply (div_eq_div_iff bt.ne' (sub_ne_zero.mpr ne)).mpr
  unfold B
  linear_combination eq v hv - eq t ht

def room (p : ℝ) := log (odds p)-log (U (odds p))
lemma odds75 : odds (3/4) = 3 := by norm_num [odds]
lemma room_zero : room (3/4) = 0 := by simp [room,odds75,Uthree]
theorem room_rate : HasDerivAt room (8/3) (3/4) := by
  have u := U_derivative (by norm_num : (0:ℝ)<3)
  rw [Uthree] at u
  have e : HasDerivAt U (1/2) (odds (3/4)) := by rw [odds75]; convert u using 1; norm_num
  have od : HasDerivAt odds 16 (3/4) := by
    have h := hasDerivAt_id' ((3:ℝ)/4)
    convert h.div (h.const_sub 1) (by norm_num) using 1
    norm_num
  have xp : 0 < odds (3/4) := by rw [odds75]; norm_num
  convert (od.log xp.ne').sub ((e.comp _ od).log (Upos xp).ne') using 1
  simp only [Function.comp_apply,odds75,Uthree]; norm_num

theorem pure_three (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (hx : 3 ≤ x) : (log x+log (U x⁻¹))/2 ≤ exponent p := by
  have xp : 0 < x := by linarith
  have h : U x ≤ x := by
    by_contra! l
    have d := decreasing xp xp l
    rw [(spec xp).2,residual,div_self xp.ne'] at d
    linarith
  have w : (log (U x)-log x,log x+log (U x⁻¹)) ∈ whole x := by
    simpa [root] using (limitPoint (k:=3) (Or.inr rfl) xp)
  have r : log x+log (U x⁻¹) ≤ 2*exponent p :=
    (exact_blocks hp hp1 e (by linarith)).2 ⟨_,⟨w,sub_nonpos.mpr (log_le_log (Upos xp) h)⟩,rfl⟩
  linarith

def base3 (p : ℝ) := (log (odds p)+log (U (odds p)⁻¹))/2
def touches (b : ℝ) := ∀ᶠ p : ℝ in 𝓝 (3/4),
  exponent p ≤ base3 p + b/2*room p

lemma base_smooth : DifferentiableAt ℝ base3 (3/4) := by
  have o : DifferentiableAt ℝ odds (3/4) := by
    exact differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) (by norm_num)
  have h : 0 < odds (3/4) := by rw [odds75]; norm_num
  have d := o.inv h.ne'
  have u := (U_derivative (inv_pos.mpr h)).differentiableAt.comp ((3:ℝ)/4) d
  exact ((o.log h.ne').add (u.log (Upos (inv_pos.mpr h)).ne')).div_const _

theorem endpoint_lower : base3 (3/4) ≤ exponent (3/4) := by
  unfold base3
  rw [odds75]
  exact pure_three (by norm_num) (by norm_num) (by norm_num) le_rfl

theorem corner75_of_touches (first : touches (3/25)) (second : touches (1561/10000)) :
    ¬ DifferentiableAt ℝ exponent (3/4) := by
  intro h
  have d := (base_smooth.sub h).hasDerivAt
  have flat (b : ℝ) (hb : touches b) :
      deriv (base3 - exponent) (3/4)+b/2*(8/3)=0 := by
    have m : IsLocalMin (fun t => (base3-exponent) t + b/2*room t) (3/4) := by
      filter_upwards [hb] with t ht
      change base3 (3/4)-exponent (3/4)+b/2*room (3/4) ≤ base3 t-exponent t+b/2*room t
      rw [room_zero]
      linarith only [endpoint_lower,ht]
    exact m.hasDerivAt_eq_zero (d.add (room_rate.const_mul (b/2)))
  linarith only [flat _ first,flat _ second]

theorem different_slopes : (0.048:ℝ) < (8/3)/2*(1561/10000-3/25) := by norm_num

end SharpT.Frontier.Nine
