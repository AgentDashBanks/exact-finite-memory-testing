import SharpT.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Local reciprocal-power comparisons for a split. This module proves
the analytic step, independently of the path and graph combinatorics. -/
noncomputable section
namespace SharpT.Reciprocal
open Real Grade
variable {a x y z c h : ℝ}

lemma power_line (ha : 1 ≤ a) (hx : 0 ≤ x) :
    1 + a*(x-1) ≤ x^a := by
  have ap : 0 < a := by linarith
  rcases hx.eq_or_lt with e|e
  · rw [← e,zero_rpow ap.ne']; linarith
  have b := log_le_sub_one_of_pos (inv_pos.mpr e)
  rw [log_inv] at b
  have d := mul_le_mul_of_nonneg_left b e.le
  rw [mul_sub,mul_inv_cancel₀ e.ne'] at d
  have f : x-1 ≤ x * log x := by linarith
  have k := mul_le_mul_of_nonneg_left (add_one_le_exp (log x * (a-1))) e.le
  rw [← rpow_def_of_pos e] at k
  have t : x * x^(a-1) = x^a := by
    have hy := rpow_add e (a-1) 1
    rw [sub_add_cancel,Real.rpow_one,mul_comm] at hy
    exact hy.symm
  rw [t] at k
  linarith [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr ha)]

lemma line (ha : 1 ≤ a) (hx : 0 ≤ x) (hy : 0 < y) {s : ℝ} (hs : y^a = s*y) :
    s*y + a*s*(x-y) ≤ x^a := by
  have w := mul_le_mul_of_nonneg_right (power_line ha (div_nonneg hx hy.le)) (rpow_nonneg hy.le a)
  rw [← mul_rpow (div_nonneg hx hy.le) hy.le, div_mul_cancel₀ _ hy.ne',hs] at w
  have k : x/y*(s*y) = x*s := by field_simp; ring
  linarith [congrArg (a * ·) k]

def bad (z a x : ℝ) := (x/z)^a/z
lemma bad_line (ha : 1 ≤ a) (hz : 0 < z) (hx : 0 ≤ x) (hy : 0 < y)
    {s : ℝ} (hs : y^a = s*y) :
    s*y/z + a*(s/z^2)*(x-z*y) ≤ bad z a x := by
  have b := line ha (div_nonneg hx hz.le) hy hs
  unfold bad
  apply (le_div_iff₀ hz).mpr
  apply le_trans _ b
  exact le_of_eq (by field_simp; ring)

structure Ref (z a c h : ℝ) : Prop where
  zpos : 0 < z
  zle : z ≤ 1
  cpos : 0 < c
  az : 1 ≤ a
  hge : z ≤ h
  fix : c^a=h*c
  orig : c + z*c^2 = 1
  dual : h*c + (h*c)^2/z = 1

lemma sq_ref (q : Ref z a c h) : (c^2)^a = h^2*c^2 := by
  rw [sq, mul_rpow q.cpos.le q.cpos.le,q.fix]; ring

theorem binary (q : Ref z a c h) (lo : z*c^2 ≤ x) (hi : x ≤ 1) :
    1 ≤ bad z a x + (1-x)^a := by
  have hz := q.zpos
  have hc := q.cpos
  have hxp : 0 ≤ x := le_trans (by positivity) lo
  have b := bad_line q.az hz hxp (by positivity) (sq_ref q)
  have g := line q.az (sub_nonneg.mpr hi) hc q.fix
  have hh : 0 < h := lt_of_lt_of_le hz q.hge
  have slope : h ≤ h^2/z^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show z^2 ≤ h by nlinarith [q.zle,q.hge]) hh.le]
  have off : 1-x-c = -(x-z*c^2) := by linarith [q.orig]
  rw [off] at g
  have v := mul_nonneg (mul_nonneg (zero_le_one.trans q.az) (sub_nonneg.mpr slope))
    (sub_nonneg.mpr lo)
  have norm : h*c + h^2*c^2/z = 1 := by rw [← mul_pow]; exact q.dual
  linarith only [b,g,v,norm]

theorem pair (q : Ref z a c h) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1)
    (lo : x ≤ z*c^2) (hi : 1-(1+1/z)*x ≤ y) :
    1 ≤ bad z a x + bad z a y + (1-x-y)^a := by
  have hz := q.zpos
  have hc := q.cpos
  have hh : 0 < h := lt_of_lt_of_le hz q.hge
  have cube : (c^3)^a = h^3*c^3 := by
    rw [pow_succ, mul_rpow (sq_nonneg _) hc.le,sq_ref q,q.fix]; ring
  have b := bad_line q.az hz hx (by positivity) (sq_ref q)
  have d := bad_line q.az hz hy (by positivity) cube
  have g := line q.az (show 0 ≤ 1-x-y by linarith) (by positivity) (sq_ref q)
  have sum : z*c^2 + z*c^3 + c^2 = 1 := by
    linarith only [q.orig,congrArg (c * ·) q.orig]
  have norm : h^2*c^2/z + h^3*c^3/z + h^2*c^2 = 1 := by
    have l := q.dual
    have k := congrArg ((h*c) * ·) q.dual
    dsimp only at k
    simp only [div_eq_mul_inv] at l k ⊢
    linarith only [l,k]
  have s : (1+1/z)*(z*c^2) + z*c^3 = 1 := by
    rw [show (1+1/z)*(z*c^2) = z*c^2+c^2 by field_simp; ring]
    linarith only [sum]
  have d1 : h^2/z^2 - h^2 ≤ (1+1/z)*(h^3/z^2-h^2) := by
    have ee : (1+1/z)*(h^3/z^2-h^2)-(h^2/z^2-h^2) =
        (1+1/z)*(h-z)*h^2/z^2 := by field_simp; ring
    apply sub_nonneg.mp
    rw [ee]
    have := sub_nonneg.mpr q.hge
    positivity
  have d2 : 0 ≤ h^3/z^2-h^2 := by
    rw [sub_nonneg,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (show z^2 ≤ h by nlinarith [q.hge,q.zle]) (sq_nonneg h)]
  have am := zero_le_one.trans q.az
  have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 (sub_nonneg.mpr lo)) am
  have e2 := mul_le_mul_of_nonneg_left (show (1+1/z)*(z*c^2-x) ≤ y-z*c^3 by
    linarith only [s,hi]) (mul_nonneg am d2)
  have off : 1-x-y-c^2 = -(x-z*c^2)-(y-z*c^3) := by linarith only [sum]
  rw [off] at g
  linarith only [e1,e2,b,d,g,norm]

def alpha (z : ℝ) := log (R z⁻¹) / log (R z)

theorem reference (hz : 0 < z) (hz' : z < 1) :
    Ref z (alpha z) (R z)⁻¹ (R z/R z⁻¹) := by
  have i := inv_pos.mpr hz
  have f := R_pos hz
  have g := R_pos i
  have j := log_pos (R_gt hz)
  have w : z < z⁻¹ := lt_trans hz' (one_lt_inv_iff₀.mpr ⟨hz,hz'⟩)
  have v : R z < R z⁻¹ := by
    unfold R
    linarith [Real.sqrt_lt_sqrt (show 0 ≤ 1+4*z by linarith)
      (show 1+4*z < 1+4*z⁻¹ by linarith)]
  have e : R z / R z⁻¹ * (R z)⁻¹ = (R z⁻¹)⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm, mul_inv_cancel₀ f.ne',one_mul]
  have char (t : ℝ) (pt : 0 < t) : (R t)⁻¹ + t*((R t)⁻¹)^2 = 1 := by
    have pos := R_pos pt
    have k := congrArg (fun y : ℝ => y*((R t)⁻¹)^2) (R_eq pt)
    dsimp at k
    rw [← mul_pow, mul_inv_cancel₀ pos.ne',one_pow,add_mul,
      sq ((R t)⁻¹),← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul] at k
    simpa only [sq] using k.symm
  refine ⟨hz,hz'.le,inv_pos.mpr f,?_,?_,?_,?_,?_⟩
  · exact (one_le_div j).mpr (log_le_log f v.le)
  · rw [le_div_iff₀ g]
    have t : (z*R z⁻¹)^2 = z*(z*R z⁻¹)+z := by
      rw [mul_pow,R_eq i]
      field_simp
      <;> ring
    apply le_of_not_gt
    intro hh
    have wg : 0 < z*R z⁻¹ := mul_pos hz g
    linarith only [R_eq hz,t,mul_pos (sub_pos.mpr hh)
      (show 0 < z*R z⁻¹ + R z - 1 by linarith [R_gt hz]),
      mul_lt_mul_of_pos_right hz' wg]
  · rw [e,rpow_def_of_pos (inv_pos.mpr f),log_inv,alpha,
        show -log (R z)*(log (R z⁻¹)/log (R z)) = -log (R z⁻¹) by
          rw [neg_mul,mul_div_cancel₀ _ j.ne'],exp_neg,exp_log g]
  · exact char z hz
  · rw [e,div_eq_inv_mul]; exact char _ i

theorem slope_test (hz : 0 < z) (hz' : z ≤ 1) :
    z*(R z)⁻¹ < z/(1+z) + (z/(1+z))^2 := by
  have hp := R_pos hz
  have ub : R z ≤ 2 := by nlinarith [R_eq hz]
  have lb : z/2 ≤ R z - 1 := by nlinarith [R_eq hz,R_gt hz]
  have h : (1+z)^2 < (1+2*z)*R z := by
    nlinarith [mul_le_mul_of_nonneg_left lb hz.le]
  rw [← div_eq_mul_inv, show z/(1+z)+(z/(1+z))^2 = z*(1+2*z)/(1+z)^2 by
    field_simp; ring, div_lt_div_iff₀ hp (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h hz]

/-- Eliminate the intermediate log mass in the two stationary estimates. -/
theorem eliminate {Y D F G : ℝ} (ha : 1 ≤ a) (h : a*F ≤ G)
    (spread : 2*Y ≤ 2*D+F-G) (middle : 2*Y ≤ D+F) :
    Y ≤ (D/2)*(1+1/a) := by
  have t : 0 < a := by linarith
  have k : 2*a*Y ≤ D*(a+1) := by
    linarith only [h,spread,mul_le_mul_of_nonneg_left middle (sub_nonneg.mpr ha)]
  rw [show (D/2)*(1+1/a) = D*(a+1)/(2*a) by field_simp]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

#print axioms binary
#print axioms pair
#print axioms reference
#print axioms slope_test
#print axioms eliminate
end SharpT.Reciprocal
