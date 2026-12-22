import SharpT.Gap
import SharpT.Achievable

/-! The weak-signal price of determinism, from OPT with worst truth and start.
    The explicit two-sided estimate suffices for both the big-O result and
    the one-sided limit. No cubic coefficient is assumed to exist. -/
noncomputable section
namespace SharpT.Grade
open Filter Real Topology Asymptotics

def delta (p : ℝ) := log (p/(1-p))
def eta := 1/C
def envelope : ℝ := 4/C + 2/C^2

lemma envelope_pos : 0 < envelope := by
  unfold envelope
  have := Cpos
  positivity

lemma dpos {p : ℝ} (hp : 1/2 < p) (hp' : p ≤ 3/5) : 0 < delta p :=
  log_pos ((one_lt_div (show 0 < 1-p by linarith)).mpr (by linarith))

theorem sandwich {p : ℝ} (hp : 1/2 < p) (hp' : p ≤ 3/5) :
    delta p - eta * (delta p)^2 - (4/C)*(delta p)^3 ≤ exponent p ∧
    exponent p ≤ delta p - eta * (delta p)^2 + (2/C^2)*(delta p)^3 := by
  have hq : 0 < 1-p := by linarith
  have hx : 1 < p/(1-p) := (one_lt_div hq).mpr (by linarith)
  have hx' : p/(1-p) ≤ 3/2 := (div_le_iff₀ hq).mpr (by linarith)
  have a := (rate_lower hx hx').trans (graded_le hp (by linarith))
  have b := (Edet_le hp (by linarith)).trans (upper_gap (dpos hp hp').le)
  unfold eta
  rw [one_div,inv_mul_eq_div]
  exact ⟨a,b⟩

theorem error_bound {p : ℝ} (hp : 1/2 < p) (hp' : p ≤ 3/5) :
    |exponent p - (delta p - eta*(delta p)^2)| ≤ envelope*(delta p)^3 := by
  have h := sandwich hp hp'
  have d := dpos hp hp'
  have := Cpos
  unfold envelope
  exact abs_le.mpr ⟨by linarith [h.1,show 0 ≤ (2/C^2)*(delta p)^3 by positivity],
    by linarith [h.2,show 0 ≤ (4/C)*(delta p)^3 by positivity]⟩

lemma near : ∀ᶠ p : ℝ in 𝓝[>] (1/2 : ℝ), 1/2 < p ∧ p ≤ 3/5 := by
  have l : ∀ᶠ p : ℝ in 𝓝[>] (1/2 : ℝ), 1/2 < p := self_mem_nhdsWithin
  have h : ∀ᶠ p : ℝ in 𝓝[>] (1/2 : ℝ), p < 3/5 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [l,h] with p a b
  exact ⟨a,b.le⟩

/-- Full equality through order two, with a cubic remainder. -/
theorem weak_signal :
    (fun p => exponent p - (delta p - eta*(delta p)^2))
      =O[𝓝[>] (1/2 : ℝ)] (fun p => (delta p)^3) := by
  apply isBigO_iff.mpr
  refine ⟨envelope, ?_⟩
  filter_upwards [near] with p h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos (dpos h.1 h.2) 3)]
  exact error_bound h.1 h.2

lemma delta_zero : Tendsto delta (𝓝[>] (1/2 : ℝ)) (𝓝 0) := by
  have a : Tendsto (fun p : ℝ => p) (𝓝[>] (1/2:ℝ)) (𝓝 (1/2 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have b := (a.div ((tendsto_const_nhds (x := (1:ℝ))).sub a) (by norm_num)).log (by norm_num)
  norm_num at b
  exact b

/-- Exact leading coefficient of the deterministic penalty. -/
theorem penalty_limit :
    Tendsto (fun p => (delta p - exponent p)/(delta p)^2) (𝓝[>] (1/2:ℝ))
      (𝓝 (1/(√5 * φ * log φ))) := by
  change Tendsto _ _ (𝓝 eta)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have t := delta_zero.eventually (gt_mem_nhds (div_pos he envelope_pos))
  filter_upwards [near,t] with p h ht
  have d := dpos h.1 h.2
  have e := error_bound h.1 h.2
  have k := (lt_div_iff₀ envelope_pos).mp (show delta p < ε/envelope from ht)
  rw [Real.dist_eq, abs_lt]
  have pos := pow_pos d 2
  have s := mul_lt_mul_of_pos_right k pos
  have z := abs_le.mp e
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pos]
    linarith [z.2]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
    linarith [z.1]

end SharpT.Grade
