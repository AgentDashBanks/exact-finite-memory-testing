import Frontier.Support
import SharpT.Exact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace SharpT.Frontier
open Grade Real Filter Topology

def f (x : ℝ) := log (R x⁻¹)
def g (x : ℝ) := log (R x)
def excess (x : ℝ) := log x - g x
def slack (x : ℝ) :=
  let z := x⁻¹
  let c := (R z)⁻¹
  let d := (R x)⁻¹
  let t := z*c^2
  let h := 1-z^2
  min (slope t (x*d^2)*(z*h/(1+z*h)-t))
    (slope ((1+x)*t) ((1+x)*d^2)*((1+x)*(z/(1+z*h+z))-(1+x)*t))
def tilt (x : ℝ) := (g x + log (1+g x/f x*slack x))/f x
def beta (x : ℝ) := 1/tilt x
def fee (x : ℝ) := f x - g x/tilt x
def ceiling (x : ℝ) := (log x + f x + beta x*excess x)/2

lemma tilt_ok {x : ℝ} (hx : 2 ≤ x) :
    0 < f x ∧ f x < g x ∧ 0 < slack x ∧
    1 < tilt x ∧ 0 < fee x ∧ beta x < f x/g x ∧
    exp (tilt x*fee x) ≤ 1+tilt x*slack x := by
  have xp : 0 < x := by linarith
  have zp := inv_pos.mpr xp
  have zh : x⁻¹ ≤ 1/2 := by rw [one_div]; exact (inv_le_inv₀ xp (by norm_num : (0:ℝ)<2)).mpr hx
  have fg : f x < g x := by
    apply log_lt_log (R_pos zp)
    unfold R
    linarith [Real.sqrt_lt_sqrt (by positivity : 0 ≤ 1+4*x⁻¹)
      (show 1+4*x⁻¹ < 1+4*x by linarith)]
  have fp : 0 < f x := log_pos (R_gt zp)
  have cp := inv_pos.mpr (R_pos zp)
  have dp := inv_pos.mpr (R_pos xp)
  have char (t : ℝ) (pt : 0 < t) : (R t)⁻¹ + t*((R t)⁻¹)^2 = 1 := by
    have pos := R_pos pt
    have k := congrArg (fun y : ℝ => y*((R t)⁻¹)^2) (R_eq pt)
    dsimp at k
    rw [← mul_pow, mul_inv_cancel₀ pos.ne',one_pow,add_mul,
      sq ((R t)⁻¹),← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul] at k
    simpa only [sq] using k.symm
  have ce := char _ zp
  have de := char _ xp
  have d : (R x⁻¹)⁻¹ < x*(R x)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div (R x⁻¹),div_lt_div_iff₀ (R_pos zp) (R_pos xp)]
    have e : (x*R x⁻¹)^2=x*(x*R x⁻¹)+x := by rw [mul_pow,R_eq zp]; field_simp; ring
    by_contra! l
    nlinarith only [R_eq xp,e,mul_nonneg
      (show 0 ≤ R x-x*R x⁻¹ by linarith only [l])
      (show 0 ≤ R x+x*R x⁻¹-1 by nlinarith [R_gt xp,R_gt zp]),
      mul_pos (show 0 < x-1 by linarith) (mul_pos xp (R_pos zp))]
  obtain ⟨l,h⟩ := split_gaps zp zh cp ce
  obtain ⟨a,b⟩ := slope_signs hx zp (mul_inv_cancel₀ xp.ne') cp dp ce de d
  have sl : 0 < slack x :=
    lt_min (mul_pos a (sub_pos.mpr h)) (mul_pos_of_neg_of_neg b
      (sub_neg.mpr (mul_lt_mul_of_pos_left l (by positivity))))
  exact ⟨fp,fg,sl,choose_tilt fp fg sl⟩

lemma ceiling_lt {x : ℝ} (hx : 2 < x) : ceiling x < rate x := by
  obtain ⟨p,l,_,_,_,b,_⟩ := tilt_ok hx.le
  exact strict_drop (strong_root hx) b (p.trans l)

lemma Rtwo : R 2 = 2 := by
  have := R_eq (by norm_num : (0:ℝ)<2)
  nlinarith [R_gt (by norm_num : (0:ℝ)<2)]

lemma excess_zero : excess 2 = 0 := by simp [excess,g,Rtwo]

lemma smooth_rate : DifferentiableAt ℝ rate 2 := by
  have rp : DifferentiableAt ℝ R 2 :=
    (differentiableAt_const _ |>.add ((differentiableAt_const _ |>.add
      ((differentiableAt_const _).mul differentiableAt_id)).sqrt (by norm_num))).div_const _
  have ri : DifferentiableAt ℝ (fun x : ℝ => R x⁻¹) 2 :=
    (differentiableAt_const _ |>.add ((differentiableAt_const _ |>.add
      ((differentiableAt_const _).mul (differentiableAt_id.inv (by norm_num)))).sqrt
        (by norm_num))).div_const _
  have pos : (0:ℝ) < 2 := by norm_num
  exact ((differentiableAt_id.log pos.ne').div_const _).mul ((differentiableAt_const _).add
    ((ri.log (R_pos (inv_pos.mpr pos)).ne').div (rp.log (R_pos pos).ne') (log_pos (R_gt pos)).ne'))

lemma excess_deriv : HasDerivAt excess (1/3) 2 := by
  have r : HasDerivAt R (1/3) 2 := by
    have h := (((hasDerivAt_id' (2:ℝ)).const_mul 4).const_add 1).sqrt (by norm_num)
    have se : √(1+4*2:ℝ)=3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1+4*2),Real.sqrt_nonneg (1+4*2)]
    convert (h.const_add 1).div_const 2 using 1
    rw [se]; norm_num
  have l := ((hasDerivAt_id' (2:ℝ)).log (by norm_num)).sub (r.log (by rw [Rtwo]; norm_num))
  convert l using 1
  rw [Rtwo]; norm_num
end SharpT.Frontier
