import Reflection
import Frontier.IntFinal
import Frontier.FifthFinal
import Frontier.BridgeFinal
import Frontier.Main
import Mathlib.Analysis.Calculus.TangentCone

noncomputable section
namespace SharpT.Full
open Real Grade Filter Topology
set_option maxHeartbeats 1000000

theorem reflect_exp (p : ℝ) : exponent (1-p) = exponent p := by
  simp only [exponent, reflect_OPT]

theorem fair_exp : exponent (1/2) = 0 := center_limit.liminf_eq

def low (p : ℝ) := rate (p/(1-p))

lemma rate_deriv : HasDerivAt rate 1 1 := by
  have rp := R_pos (show (0:ℝ)<1 by norm_num)
  have lp := log_pos (R_gt (show (0:ℝ)<1 by norm_num))
  have dr : DifferentiableAt ℝ R 1 :=
    (((((hasDerivAt_id' (1:ℝ)).const_mul 4).const_add 1).sqrt
      (by norm_num)).const_add 1 |>.div_const 2).differentiableAt
  have di : DifferentiableAt ℝ (fun t : ℝ => R t⁻¹) 1 :=
    (show DifferentiableAt ℝ R ((1:ℝ)⁻¹) by simpa using dr).comp 1
      ((hasDerivAt_id' (1:ℝ)).inv (by norm_num)).differentiableAt
  have a : DifferentiableAt ℝ (fun t : ℝ => 1 + log (R t⁻¹)/log (R t)) 1 :=
    (differentiableAt_const _).add
      ((di.log (by simpa using rp.ne')).div (dr.log rp.ne') lp.ne')
  have d := ((Real.hasDerivAt_log (show (1:ℝ) ≠ 0 by norm_num)).div_const 2).mul a.hasDerivAt
  convert d using 1
  norm_num [div_self lp.ne']

lemma low_deriv : HasDerivAt low 4 (1/2) := by
  have d := hasDerivAt_id' ((1:ℝ)/2)
  have r : HasDerivAt (fun t : ℝ => t/(1-t)) 4 (1/2) := by
    convert d.div (d.const_sub 1) (by norm_num) using 1
    norm_num
  have dr : HasDerivAt rate 1 ((1:ℝ)/2/(1-1/2)) := by
    norm_num
    exact rate_deriv
  simpa only [one_mul] using dr.comp (h := fun t : ℝ => t/(1-t)) ((1:ℝ)/2) r

lemma low_equal {p : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 2/3) : exponent p = low p := by
  rcases hp.eq_or_lt with e|l
  · subst p
    rw [fair_exp]
    norm_num [low,rate]
  exact rate_exact l hu

theorem right_slope : HasDerivWithinAt exponent 4 (Set.Ici (1/2)) (1/2) := by
  refine low_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ (low_equal le_rfl (by norm_num))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (1:ℝ)/2 < 2/3 by norm_num))] with p l u
  exact low_equal l (le_of_lt u)

theorem left_slope : HasDerivWithinAt exponent (-4) (Set.Iic (1/2)) (1/2) := by
  have d : HasDerivAt low 4 (1 - 1/2) := by rw [show (1:ℝ)-1/2 = 1/2 by norm_num]; exact low_deriv
  have h : HasDerivAt (fun t => low (1-t)) (-4) (1/2) := by
    simpa using d.comp _ ((hasDerivAt_id' ((1:ℝ)/2)).const_sub 1)
  have e (p : ℝ) (l : 1/3 ≤ p) (u : p ≤ 1/2) : exponent p = low (1-p) :=
    (reflect_exp p).symm.trans (low_equal (by linarith) (by linarith))
  refine h.hasDerivWithinAt.congr_of_eventuallyEq ?_ (e _ (by norm_num) le_rfl)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (1:ℝ)/3 < 1/2 by norm_num))] with p u l
  exact e p (le_of_lt l) u

theorem central_corner : ¬DifferentiableAt ℝ exponent (1/2) := by
  intro h
  have a := uniqueDiffOn_Ici ((1:ℝ)/2) _ Set.left_mem_Ici
  have b := uniqueDiffOn_Iic ((1:ℝ)/2) _ Set.right_mem_Iic
  have r := (right_slope.derivWithin a).symm.trans (h.hasDerivAt.hasDerivWithinAt.derivWithin a)
  have l := (left_slope.derivWithin b).symm.trans (h.hasDerivAt.hasDerivWithinAt.derivWithin b)
  linarith

theorem upper_corner (k : ℕ) (hk : 2 ≤ k) :
    ¬DifferentiableAt ℝ exponent ((k:ℝ)/(k+1)) := by
  by_cases h : 5 ≤ k
  · exact (Frontier.Integers.integer_odds k h).2.2
  interval_cases k
  · norm_num; exact Frontier.two_thirds_corner
  · norm_num; exact Frontier.Nine.Bridge.corner75
  · norm_num; exact Frontier.Nine.Fifth.corner80

theorem lower_corner (k : ℕ) (hk : 2 ≤ k) :
    ¬DifferentiableAt ℝ exponent (1/((k:ℝ)+1)) := by
  intro h
  let a := (k:ℝ)/(k+1)
  have e : 1-a = 1/((k:ℝ)+1) := by unfold a; field_simp
  rw [← e] at h
  have d : DifferentiableAt ℝ (fun p => exponent (1-p)) a :=
    h.comp a ((hasDerivAt_id' a).const_sub 1).differentiableAt
  simp only [reflect_exp] at d
  exact upper_corner k hk d
end SharpT.Full
