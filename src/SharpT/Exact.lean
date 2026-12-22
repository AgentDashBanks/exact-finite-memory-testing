import SharpT.RecStationary
import SharpT.Headline

/-! Exact finite-size converse, limit in memory size and identification of the liminf. -/
noncomputable section
namespace SharpT
open Finset Real Filter Grade Topology
namespace Graph
variable {G : Graph}
def cap (p : ℝ) (N : ℕ) : ℝ :=
  rate (p/(1-p)) * ((N:ℝ) - 1) + log (2 * N) + log (p/(1-p))/2

lemma cap_mono {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N M : ℕ} (h1 : 1 ≤ N) (h : N ≤ M) :
    cap p N ≤ cap p M := by
  have hq : 0 < 1 - p := by linarith
  have hδ : 0 < log (p/(1-p)) := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have hk := (rate_pos ((one_lt_div hq).mpr (show 1-p < p by linarith))).le
  have hNM : (N:ℝ) ≤ M := by exact_mod_cast h
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hl : log (2 * (N:ℝ)) ≤ log (2 * M) := log_le_log (by linarith) (by linarith)
  unfold cap
  nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ) - 1 ≤ M - 1 by linarith) hk]


theorem ED_cap (hne : G.V.Nonempty) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (g : ℕ → Bool) :
    exp (-cap p G.V.card) ≤ G.ED p g := by
  have hp0 : 0 < p := by linarith
  obtain ⟨U, hU, ha, hb, hirr⟩ := closed_class hne
  obtain ⟨s0, hs0⟩ := hirr.1
  obtain ⟨θ, hθ⟩ := ed_ge_pe hirr hp hp1 g hs0
  have hsb := exact_stationary hirr hp hp1
  have hPe0 := Pe_pos hirr hp0 hp1
  have e1 : exp (-cap p U.card) ≤ (G.restrict U ha hb).Pe p := by
    rw [← exp_log hPe0]
    apply exp_le_exp.mpr
    unfold cap
    exact neg_le.mp hsb
  have e2 : cap p U.card ≤ cap p G.V.card := cap_mono hp hp1 (card_pos.mpr hirr.1) (card_le_card hU)
  have e3 : (G.restrict U ha hb).errLim p g θ s0 = G.errLim p g θ s0 :=
    (restrict_errLim hp0 hp1 hs0 hU g).symm
  have e4 : G.errLim p g θ s0 ≤ G.ED p g := le_csSup (ED_bdd p g) ⟨θ, s0, hU hs0, rfl⟩
  calc exp (-cap p G.V.card) ≤ exp (-cap p U.card) := exp_le_exp.mpr (by linarith)
    _ ≤ (G.restrict U ha hb).Pe p := e1
    _ ≤ (G.restrict U ha hb).errLim p g θ s0 := hθ
    _ = G.errLim p g θ s0 := e3
    _ ≤ G.ED p g := e4

end Graph

open Graph in
lemma OPT_cap {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    exp (-cap p N) ≤ OPT p N := by
  apply le_csInf
  · refine ⟨_, ⟨range N, fun _ => 0, fun _ => 0, fun _ _ => mem_range.mpr (show 0 < N by omega),
      fun _ _ => mem_range.mpr (show 0 < N by omega)⟩, card_range N, fun _ => true, rfl⟩
  · rintro e ⟨G, hG, g, rfl⟩
    have hne : G.V.Nonempty := card_pos.mp (by omega)
    have := ED_cap hne hp hp1 g
    rwa [hG] at this


theorem exact_finite {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    -log (OPT p N) ≤ Graph.cap p N := by
  have h := OPT_cap hp hp1 hN
  have := log_le_log (exp_pos _) h
  rw [log_exp] at this
  linarith


theorem upper_eventually {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, -log (OPT p N) / N ≤
      rate (p/(1-p)) + ε := by
  have hq : 0 < 1 - p := by linarith
  set δ := log (p/(1-p))
  have hδ : 0 < δ := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have hlog := (isLittleO_log_id_atTop.bound (show 0 < ε / 8 by linarith))
  have h2N : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [h2N.eventually hlog, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * δ / ε)] with N hl hN1 hNδ
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0:ℝ) < N := by linarith
  simp only [Real.norm_eq_abs, id] at hl
  have hl' : log (2 * N) ≤ ε / 8 * (2 * N) := by
    calc log (2 * (N:ℝ)) ≤ |log (2 * N)| := le_abs_self _
      _ ≤ ε / 8 * |2 * (N:ℝ)| := hl
      _ = ε / 8 * (2 * N) := by rw [abs_of_pos (by linarith)]
  have hδN : δ ≤ ε / 2 * N := by
    have := (div_le_iff₀ hε).mp hNδ
    linarith

  have h := exact_finite hp hp1 hN1
  unfold Graph.cap at h
  have r := rate_pos ((one_lt_div hq).mpr (show 1-p < p by linarith))
  rw [div_le_iff₀ hN0]
  linarith

theorem rate_upper {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p ≤ rate (p/(1-p)) := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => -log (OPT p N) / N) := by
    refine isBoundedUnder_of ⟨0, fun N => ?_⟩
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have hpos : 0 < OPT p N := lt_of_lt_of_le (exp_pos _) (OPT_ge hp hp1 h)
      have := log_nonpos hpos.le (OPT_le_one hp hp1 h)
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  exact liminf_le_of_frequently_le (upper_eventually hp hp1 hε).frequently hbdd

theorem graded_eventually {p : ℝ} (hp : 1/2 < p) (hp2 : p ≤ 2/3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, rate (p/(1-p)) - ε ≤ -log (OPT p N) / N := by
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1-p := by linarith
  set x := p/(1-p)
  have hx : 1 < x := (one_lt_div hq).mpr (by linarith)
  have h2 : x ≤ 2 := (div_le_iff₀ hq).mpr (by linarith)
  have e : (1-p)*x=p := mul_div_cancel₀ _ hq.ne'

  have hlog := isLittleO_log_id_atTop.bound (show 0 < ε/4 by linarith)
  have h2N : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [h2N.eventually hlog, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*cost x p / ε)] with N hl hn hc
  have npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [Real.norm_eq_abs,id] at hl
  have hl' : log (2 * N) ≤ ε / 4 * (2 * N) := by
    calc log (2 * (N:ℝ)) ≤ |log (2 * N)| := le_abs_self _
      _ ≤ ε / 4 * |2 * (N:ℝ)| := hl
      _ = ε / 4 * (2 * N) := by rw [abs_of_pos (by linarith)]
  apply (le_div_iff₀ npos).mpr
  linarith [graded_finite hp hp1 hx h2 e N hn, (div_le_iff₀ hε).mp hc]


theorem rate_limit {p : ℝ} (hp : 1/2 < p) (hp2 : p ≤ 2/3) :
    Tendsto (fun N : ℕ => -log (OPT p N) / N) atTop (𝓝 (rate (p/(1-p)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have half : 0 < ε/2 := by linarith
  filter_upwards [graded_eventually hp hp2 half,upper_eventually hp (by linarith) half] with N l u
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem rate_exact {p : ℝ} (hp : 1/2 < p) (hp2 : p ≤ 2/3) :
    exponent p = rate (p/(1-p)) :=
  le_antisymm (rate_upper hp (by linarith)) (graded_le hp hp2)

end SharpT
