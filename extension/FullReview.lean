import Review
import Corners
import Smooth

noncomputable section
namespace SharpT.Full
open Grade Real Filter Topology Frontier.Nine.AnyWindow
open Frontier.Nine.Ordering.Support.Relax.Stride
set_option maxHeartbeats 1200000

/-- A zero optimal error gives an infinite exponent, independently of Real.log 0. -/
def score (p : ℝ) (N : ℕ) : EReal :=
  if OPT p N = 0 then ⊤ else ↑(-log (OPT p N) / N)

def branch (p : ℝ) : ℝ := prediction (p/(1-p)) ⌊p/(1-p)⌋₊

def curve (p : ℝ) : EReal :=
  if p = 0 ∨ p = 1 then ⊤ else
    if p = 1/2 then 0 else ↑(branch (max p (1-p)))

lemma interior {p : ℝ} (hp : 1/2 < p) (hu : p < 1) :
    Tendsto (score p) atTop (𝓝 (↑(branch p) : EReal)) := by
  apply (EReal.tendsto_coe.mpr (optimal_error_exponent hp hu)).congr'
  filter_upwards [eventually_ge_atTop 1] with N h
  have u := (exp_pos _).trans_le (OPT_ge hp hu h)
  simp only [score, if_neg u.ne']

theorem full_interval {p : ℝ} (hl : 0 ≤ p) (hu : p ≤ 1) :
    Tendsto (score p) atTop (𝓝 (curve p)) := by
  unfold curve
  split
  · rename_i h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with N hn
    rcases h with rfl|rfl
    · simp [score,inverted hn]
    · simp [score,perfect hn]
  · rename_i h
    push_neg at h
    split
    · subst p
      have c : Tendsto (fun N : ℕ => (↑(-log (OPT (1/2) N) / N : ℝ) : EReal)) atTop (𝓝 0) := by
        simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr center_limit
      apply c.congr'
      filter_upwards [eventually_ge_atTop 2] with N hn
      simp only [score,fair hn,if_neg (show (1:ℝ)/2 ≠ 0 by norm_num)]
    · rename_i n
      rcases lt_or_gt_of_ne n with l|r
      · rw [max_eq_right (by linarith : p ≤ 1-p)]
        have e : score p = score (1-p) := by funext N; simp only [score,reflect_OPT]
        rw [e]
        exact interior (by linarith) (by linarith [lt_of_le_of_ne hl h.1.symm])
      · rw [max_eq_left (by linarith : 1-p ≤ p)]
        exact interior r (lt_of_le_of_ne hu h.2)

theorem finite_curve {p : ℝ} (hl : 0 < p) (hu : p < 1) :
    curve p = ↑(exponent p) := by
  unfold curve
  rw [if_neg (by exact not_or.mpr ⟨hl.ne',hu.ne⟩)]
  split
  · subst p; simp only [fair_exp,EReal.coe_zero]
  · rename_i n
    rcases lt_or_gt_of_ne n with l|r
    · rw [max_eq_right (by linarith : p ≤ 1-p)]
      exact congrArg (fun t : ℝ => (t : EReal))
        ((exact_full (show 1/2 < 1-p by linarith) (by linarith)).symm.trans (reflect_exp p))
    · rw [max_eq_left (by linarith : 1-p ≤ p)]
      exact congrArg (fun t : ℝ => (t : EReal)) (exact_full r hu).symm

lemma between {p : ℝ} (hp : 1/2 < p) (hu : p < 1)
    (hne : ∀ k : ℕ, 2 ≤ k → p ≠ (k:ℝ)/(k+1)) :
    DifferentiableAt ℝ exponent p := by
  let x : ℝ → ℝ := fun v => v/(1-v)
  let k := ⌊x p⌋₊
  have d : 0 < 1-p := by linarith
  have xp : 1 < x p := (one_lt_div d).mpr (by linarith)
  have hk : 1 ≤ k := Nat.le_floor (by norm_num; exact xp.le)
  have l : (k:ℝ) < x p := by
    refine lt_of_le_of_ne (Nat.floor_le (by linarith : 0 ≤ x p)) ?_
    intro e
    have j : (1:ℝ) < k := xp.trans_eq e.symm
    have b : 1 < k := by exact_mod_cast j
    apply hne k b
    rw [eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0)]
    linarith [(div_eq_iff d.ne').mp (show p/(1-p) = k from e.symm)]
  have u : x p < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have dx : DifferentiableAt ℝ x p :=
    ((hasDerivAt_id' p).div ((hasDerivAt_id' p).const_sub 1) d.ne').differentiableAt
  refine ((smooth_prediction hk (by linarith : 0 < x p)).comp p dx).congr_of_eventuallyEq ?_
  filter_upwards [dx.continuousAt.eventually (Ioo_mem_nhds l u),
    Ioo_mem_nhds hp hu] with t ht tt
  have e : ⌊x t⌋₊ = k := Nat.floor_eq_iff (show 0 ≤ x t from (Nat.cast_nonneg k).trans ht.1.le) |>.mpr ⟨ht.1.le, ht.2⟩
  change exponent t = prediction (x t) k
  rw [← e]
  exact exact_full tt.1 tt.2

theorem all_corners {p : ℝ} (hl : 0 < p) (hu : p < 1) :
    ¬DifferentiableAt ℝ exponent p ↔ p = 1/2 ∨
      ∃ k : ℕ, 2 ≤ k ∧ (p = (k:ℝ)/(k+1) ∨ p = 1/((k:ℝ)+1)) := by
  constructor
  · intro n
    by_contra! a
    apply n
    rcases lt_or_gt_of_ne a.1 with l|r
    · have d : DifferentiableAt ℝ exponent (1-p) := by
        apply between (by linarith) (by linarith)
        intro k hk e
        apply (a.2 k hk).2
        rw [eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0)]
        linarith [(eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0)).mp e]
      have v : DifferentiableAt ℝ (fun t => exponent (1-t)) p :=
        d.comp p ((hasDerivAt_id' p).const_sub 1).differentiableAt
      simpa only [reflect_exp] using v
    · exact between r hu (fun k hk => (a.2 k hk).1)
  · rintro (rfl|⟨k,hk,rfl|rfl⟩)
    · exact central_corner
    · exact upper_corner k hk
    · exact lower_corner k hk

#check full_interval
#check all_corners
#print score
#print curve
#print branch
#print axioms reflect_OPT
#print axioms perfect
#print axioms inverted
#print axioms fair
#print axioms right_slope
#print axioms left_slope
#print axioms full_interval
#print axioms finite_curve
#print axioms all_corners
end SharpT.Full
