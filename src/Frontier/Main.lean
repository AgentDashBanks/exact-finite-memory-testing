import Frontier.Finite
import Frontier.Corner
noncomputable section
namespace SharpT.Frontier
open Grade Real Filter Topology Graph
variable {x b C p : ℝ}
theorem law_eventually (hp : 1/2 < p) (hp1 : p < 1) (law : Law x b C) (e : x*(1-p)=p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, -log (OPT p N) / N ≤ price x b C/2 + ε := by
  let δ := log 4 + price x b C + log x
  have hlog := isLittleO_log_id_atTop.bound (show 0 < ε/4 by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*δ/ε)] with N hl hN1 hNδ
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  simp only [Real.norm_eq_abs, id] at hl
  have hl' : log N ≤ ε / 4 * N := (le_abs_self _).trans (by rwa [abs_of_pos hN0] at hl)
  have h := strong_finite hp hp1 law e hN1
  unfold Graph.budget at h
  rw [div_le_iff₀ hN0]
  have d := (div_le_iff₀ hε).mp hNδ
  unfold δ at d
  linarith only [d,h,hl']

theorem law_upper (hp : 1/2 < p) (hp1 : p < 1) (law : Law x b C) (e : x*(1-p)=p) :
    exponent p ≤ price x b C/2 := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => -log (OPT p N) / N) := by
    refine isBoundedUnder_of ⟨0, fun N => ?_⟩
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have hpos : 0 < OPT p N := lt_of_lt_of_le (exp_pos _) (OPT_ge hp hp1 h)
      have := log_nonpos hpos.le (OPT_le_one hp hp1 h)
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  exact liminf_le_of_frequently_le (law_eventually hp hp1 law e hε).frequently hbdd

theorem strong_upper (hp : 1/2 < p) (hp1 : p < 1) (hx : 2 ≤ x) (e : x*(1-p)=p) :
    exponent p ≤ ceiling x := by
  apply (law_upper hp hp1 (strong_law hx) e).trans
  unfold price ceiling fee excess beta
  rw [log_exp]
  exact le_of_eq (by ring)

theorem conveyor : Conveyor := by
  intro x hx
  have d : 0 < 1+x := by linarith
  apply strong_upper ((lt_div_iff₀ d).mpr (by linarith)) ((div_lt_iff₀ d).mpr (by linarith)) hx
  field_simp
  <;> ring

theorem strict_continuation (hp : 2/3 < p) (hp1 : p < 1) :
    exponent p < rate (p/(1-p)) := by
  have d : 0 < 1-p := by linarith
  have h : 2 < p/(1-p) := (lt_div_iff₀ d).mpr (by linarith)
  exact (strong_upper (by linarith) hp1 h.le (div_mul_cancel₀ p d.ne')).trans_lt (ceiling_lt h)

theorem two_thirds_corner : ¬ DifferentiableAt ℝ exponent (2/3) :=
  corner_of conveyor

#print axioms strong_law
#print axioms law_upper
#print axioms strict_continuation
#print axioms two_thirds_corner
end SharpT.Frontier
