import Frontier.Blend
import Frontier.Dual
import Frontier.Truncate
import Frontier.Main
noncomputable section
namespace SharpT.Frontier
open Grade Real Graph Filter Topology
variable {x p : ℝ} {m : ℕ}
theorem certificate (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) (xl : 2 ≤ x)
    (hm : 0 < m) :
    0 ≤ exponent p - best x m/2 ∧ exponent p - best x m/2 ≤ toll x/(2*m) := by
  constructor
  · apply sub_nonneg.mpr
    apply le_of_forall_pos_le_add
    intro ε he
    rw [← sub_le_iff_le_add]
    apply le_liminf_of_le
    · exact isCoboundedUnder_ge_of_eventually_le atTop (Edet_eventually hp hp1 he)
    exact best_ach hp hp1 e xl hm ε he
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨b,bp,bl,h⟩ := near_separator xl hm he
    have a := law_upper hp hp1 (truncate_law xl hm bp bl h) e
    rw [price,log_exp] at a
    rw [show toll x/(2*m)=toll x/m/2 by ring]
    linarith

theorem block_limit (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) (xl : 2 ≤ x) :
    Tendsto (fun m : ℕ => best x m/2) atTop (𝓝 (exponent p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (toll x / (2*ε))] with m hm h
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_lt_iff₀ (by positivity : 0 < 2*ε)] at h
  obtain ⟨u,v⟩ := certificate hp hp1 e xl hm
  have l : toll x/(2*m) < ε := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem machine_limit (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) (xl : 2 ≤ x) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop (𝓝 (exponent p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep : 0 < ε/4 := by linarith
  obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (toll x / (ε/2)))).exists
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have d : toll x / m < ε/2 := by
    rw [div_lt_iff₀ (by linarith : 0 < ε/2)] at h
    rw [div_lt_iff₀ mp]; linarith
  obtain ⟨u,v⟩ := certificate hp hp1 e xl hm
  rw [show toll x/(2*m)=toll x/m/2 by ring] at v
  obtain ⟨b,bp,bl,t⟩ := near_separator xl hm ep
  have law := truncate_law xl hm bp bl t
  filter_upwards [best_ach hp hp1 e xl hm (ε/4) ep,law_eventually hp hp1 law e ep] with N l a
  rw [price,log_exp] at a
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
end SharpT.Frontier
