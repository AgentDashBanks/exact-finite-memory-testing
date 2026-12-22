import Frontier.Parameters
import Frontier.Block
import Mathlib.Analysis.MeanInequalities
noncomputable section
namespace SharpT.Frontier
open Real Grade

structure Law (x b C : ℝ) : Prop where
  x2 : 2 ≤ x
  bp : 0 < b
  bl : b < 1
  cl : 1 ≤ C
  bound : ∀ n : ℕ, ∀ s : Word, Lad s → Live s n →
    Z s x⁻¹ n ≤ C^n * (Z s x n)^b

lemma tilt_spec {x : ℝ} (hx : 2 ≤ x) :
    Tilt x x⁻¹ (R x⁻¹)⁻¹ (R x)⁻¹ (tilt x) (exp (tilt x*fee x)) := by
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
  obtain ⟨_,_,_,ha,hk,_,hw⟩ := tilt_ok hx
  have ap := zero_lt_one.trans ha
  refine ⟨hx,zp,zh,mul_inv_cancel₀ xp.ne',cp,dp,ce,de,ha.le,
    one_le_exp_iff.mpr (mul_pos ap hk).le,?_,a,b,?_,?_⟩
  · rw [rpow_def_of_pos cp,log_inv,← exp_add,show tilt x*fee x + -log (R x⁻¹)*tilt x = -log (R x) by
      unfold fee f g; field_simp; ring,exp_neg,exp_log (R_pos xp)]
  · rw [mul_assoc (tilt x)]
    exact hw.trans (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (min_le_left _ _) ap.le))
  · rw [mul_assoc (tilt x)]
    exact hw.trans (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (min_le_right _ _) ap.le))

theorem strong_law {x : ℝ} (hx : 2 ≤ x) : Law x (beta x) (exp (fee x)) := by
  obtain ⟨_,_,_,ha,hk,_,_⟩ := tilt_ok hx
  have ap := zero_lt_one.trans ha
  have xp : 0 < x := by linarith
  have bp : 0 < beta x := one_div_pos.mpr ap
  have ab : tilt x*beta x=1 := by unfold beta; field_simp
  refine ⟨hx,bp,(div_lt_iff₀ ap).mpr (by simpa),one_le_exp_iff.mpr hk.le,?_⟩
  intro n s l v
  have h := block_induction (tilt_spec hx) n s l v
  have zn : 0 ≤ Z s x⁻¹ n := Z_nonneg (by positivity)
  have xn : 0 ≤ Z s x n := Z_nonneg xp.le
  have r := rpow_le_rpow (rpow_nonneg zn _) h bp.le
  rw [← rpow_mul zn,ab,rpow_one,mul_rpow (by positivity) xn,
    ← rpow_natCast_mul (exp_pos _).le,mul_comm (n:ℝ), rpow_mul_natCast (exp_pos _).le,
    rpow_def_of_pos (exp_pos _),log_exp,
    show tilt x*fee x*beta x=fee x by rw [mul_right_comm,ab,one_mul]] at r
  exact r

lemma mix_add {b A B U V : ℝ} (bp : 0 < b) (bl : b < 1)
    (a : 0 ≤ A) (d : 0 ≤ B) (u : 0 ≤ U) (v : 0 ≤ V) :
    A^b*U^(1-b)+B^b*V^(1-b) ≤ (A+B)^b*(U+V)^(1-b) := by
  have cp : 0 < 1-b := by linarith
  rcases (add_nonneg a d).eq_or_lt with eq|h
  · rw [show A=0 by linarith,show B=0 by linarith]
    simp [zero_rpow bp.ne']
  rcases (add_nonneg u v).eq_or_lt with eq|k
  · rw [show U=0 by linarith,show V=0 by linarith]
    simp [zero_rpow cp.ne']
  rw [← div_le_one (by positivity),add_div,mul_div_mul_comm,mul_div_mul_comm (B^b),
    ← div_rpow a h.le,← div_rpow u k.le,← div_rpow d h.le,← div_rpow v k.le]
  apply (add_le_add (geom_mean_le_arith_mean2_weighted bp.le cp.le
    (div_nonneg a h.le) (div_nonneg u k.le) (by ring))
    (geom_mean_le_arith_mean2_weighted bp.le cp.le
    (div_nonneg d h.le) (div_nonneg v k.le) (by ring))).trans
  rw [add_add_add_comm,← mul_add,← mul_add,← add_div,← add_div,div_self h.ne',div_self k.ne']
  linarith
end SharpT.Frontier
