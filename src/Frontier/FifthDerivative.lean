import Frontier.FifthExp
noncomputable section
namespace SharpT.Frontier.Nine.Fifth
open Real Grade Filter Topology

open AnyWindow
variable {v : ℝ}
lemma wcont (hv : 0 < v) : ContinuousAt W v := by
  have ev := lt_mem_nhds hv
  have eq (t : ℝ) (p : 0<t) : AnyWindow.total t (W t) 4 = W t := (specL p (by decide)).2
  have c (a : ℝ) (ha : 0 < a) : ContinuousAt (fun w => AnyWindow.total w a 4) v := by
    unfold AnyWindow.total; fun_prop
  apply tendsto_order.mpr
  constructor
  · intro a h
    by_cases ha : 0 < a
    · have d : a < AnyWindow.total v a 4 := h.trans_le ((eq v hv).ge.trans (dec hv ha h.le 4))
      filter_upwards [ev,(c a ha).eventually (lt_mem_nhds d)] with w hw hd
      change a < AnyWindow.total w a 4 at hd
      by_contra! l
      linarith only [dec hw (wp hw) l 4,eq w hw,l,hd]
    filter_upwards [ev] with w hw
    exact lt_of_le_of_lt (le_of_not_gt ha) (wp hw)
  · intro a h
    have d : AnyWindow.total v a 4 < a := (dec hv (wp hv) h.le 4).trans_lt ((eq v hv).le.trans_lt h)
    filter_upwards [ev,(c a ((wp hv).trans h)).eventually (gt_mem_nhds d)] with w hw hd
    change AnyWindow.total w a 4 < a at hd
    by_contra! l
    linarith only [dec hw ((wp hv).trans h) l 4,eq w hw,l,hd]

def den (v t : ℝ) := W t^3+W t^2*W v+W t*W v^2+W v^3-
     (W t^2+W t*W v+W v^2)-t*(W t+W v)-t^2
def num (v t : ℝ) := W v^2+(t+v)*W v+(t^2+t*v+v^2)
theorem dw (hv : 0 < v) : HasDerivAt W (num v v / den v v) v := by
  have p := wp hv
  have h : 0 < den v v := by
    have t : W v*den v v = W v^3 + 2*v*W v^2+3*v^2*W v+4*v^3 := by
      unfold den
      linear_combination 4 * weq hv
    exact pos_of_mul_pos_right (t.symm ▸ (by positivity :
      0 < W v^3 + 2*v*W v^2+3*v^2*W v+4*v^3)) p.le
  have c : ContinuousAt (den v) v := by
    have e := wcont hv
    unfold den; fun_prop
  have d : ContinuousAt (fun t => num v t/den v t) v :=
    (show ContinuousAt (num v) v by unfold num; fun_prop).div c h.ne'
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (d.tendsto.mono_left (nhdsWithin_le_nhds (s:={v}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hv),
    mem_nhdsWithin_of_mem_nhds (c.eventually (lt_mem_nhds h))] with t ne ht bt
  change t ≠ v at ne
  change 0 < den v t at bt
  rw [slope_def_field]
  apply (div_eq_div_iff bt.ne' (sub_ne_zero.mpr ne)).mpr
  unfold den num
  linear_combination weq hv - weq ht

def room (p : ℝ) := log (odds p)-log (W (odds p))
def base (p : ℝ) := (log (odds p)+log (W (odds p)⁻¹))/2
def touches (b : ℝ) := ∀ᶠ p : ℝ in 𝓝 (4/5), exponent p ≤ base p + b/2*room p
lemma odds80 : odds (4/5) = 4 := by norm_num [odds]
lemma room_zero : room (4/5) = 0 := by simp [room,odds80,w4]
theorem room_rate : HasDerivAt room (5/2) (4/5) := by
  have u := dw (by norm_num : (0:ℝ)<4)
  unfold num den at u
  rw [w4] at u
  have e : HasDerivAt W (3/5) (odds (4/5)) := by rw [odds80]; convert u using 1; norm_num
  have od : HasDerivAt odds 25 (4/5) := by
    have h := hasDerivAt_id' ((4:ℝ)/5)
    convert h.div (h.const_sub 1) (by norm_num) using 1
    norm_num
  have xp : 0 < odds (4/5) := by rw [odds80]; norm_num
  convert (od.log xp.ne').sub ((e.comp _ od).log (wp xp).ne') using 1
  simp only [Function.comp_apply,odds80,w4]; norm_num

lemma base_smooth : DifferentiableAt ℝ base (4/5) := by
  have o : DifferentiableAt ℝ odds (4/5) := by
    exact differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) (by norm_num)
  have h : 0 < odds (4/5) := by rw [odds80]; norm_num
  have d := o.inv h.ne'
  have u := (dw (inv_pos.mpr h)).differentiableAt.comp ((4:ℝ)/5) d
  exact ((o.log h.ne').add (u.log (wp (inv_pos.mpr h)).ne')).div_const _
lemma endpoint_lower : base (4/5) ≤ exponent (4/5) := by
  unfold base
  rw [odds80]
  have c := AnyWindow.limitPoint (by decide : 0<4) (by norm_num : (0:ℝ)<4)
  change (log (W 4)-log 4,log 4+log (W (4:ℝ)⁻¹)) ∈ whole 4 at c
  rw [w4,sub_self] at c
  have h : log 4+log (W (4:ℝ)⁻¹) ≤ 2*exponent (4/5) :=
    (exact_blocks (by norm_num) (by norm_num) (by norm_num : (4:ℝ)*(1-4/5)=4/5)
      (by norm_num)).2 ⟨_,⟨c,le_rfl⟩,rfl⟩
  linarith

end SharpT.Frontier.Nine.Fifth
