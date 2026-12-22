import RelaxFactor
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}

lemma tail_band {b : Bool} (p : Valid b t) (i : ℕ) :
    Band t (fun v => exp v^i/(1-damp b v)) 0 ((i:ℝ)+1) 2 := by
  suffices a : Band t (fun v => 1/(1-damp b v)) 0 1 2 by
    have m := ((pow_band (t:=t) i).mul a).widen
      (by positivity : (0:ℝ) ≤ i+0) le_rfl (by norm_num : (0:ℝ)+2 ≤ 2)
    simpa only [←mul_div_assoc,mul_one] using m
  cases b
  · simp only [damp,Bool.false_eq_true,false_and,if_false,sub_zero,div_one]
    exact band_base (by norm_num) (by norm_num) (by norm_num)
  have h := p rfl
  have j := ((jet_const (t:=t) 1).sub jet_id.exp).log
    (by linarith : 0 < 1-exp t)
  let s := exp t/(1-exp t)
  let q := exp t/(1-exp t)^2
  have sp := exp_pos t
  have m : 0 < 1-exp t := by linarith
  have s1 : s ≤ 1 := (div_le_one m).mpr (by linarith)
  have sp' : 0 ≤ s := div_nonneg sp.le m.le
  have qp : 0 ≤ q := div_nonneg sp.le (sq_nonneg _)
  have q2 : q ≤ 2 := (div_le_iff₀ (sq_pos_of_pos m)).mpr (by nlinarith)
  have k : Jet t (fun x => 0-log (1-exp x)) s q := by
    convert (jet_const 0).sub j using 1 <;> dsimp [s,q] <;> field_simp <;> ring
  apply (of_exp k sp' s1 (by linarith : (-2:ℝ) ≤ q) q2).congr
  filter_upwards [damp_eq p] with x e
  have v := sub_pos.mpr (dampL true x)
  simp only [if_true] at e
  rw [←e,zero_sub,exp_neg,exp_log v,one_div]

lemma base_power {x : ℝ} (xp : 0 ≤ x) {i : ℕ} (hi : (i:ℝ) ≤ u) :
    Band t (fun v => exp v^i*x) 0 u 2 := by
  exact ((pow_band i).mul (const_band xp)).widen (by positivity) (by linarith) (by norm_num)

end SharpT.Frontier.Nine.Ordering.Support.Relax
