import Frontier.ExactBlocks
import Frontier.Slopes
import Frontier.Value
noncomputable section
namespace SharpT.Frontier.Nine
open Real Grade Filter Topology
variable {x v p : ℝ}

def residual (v t : ℝ) := 1+v/t+(v/t)^2-t

lemma decreasing (hv : 0 < v) {a b : ℝ} (ha : 0 < a) (h : a < b) :
    residual v b < residual v a := by
  have h' := div_lt_div_of_pos_left hv ha h
  unfold residual
  linarith [pow_le_pow_left₀ (div_nonneg hv.le (ha.trans h).le) h'.le 2]

lemma root_exists (hv : 0 < v) : ∃ t, 1 < t ∧ residual v t = 0 := by
  have e : (1:ℝ) ≤ 2+v := by linarith
  have c : ContinuousOn (residual v) (Set.Icc 1 (2+v)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    unfold residual
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have a : 0 < residual v 1 := by simp [residual]; nlinarith
  have b : residual v (2+v) ≤ 0 := by
    have h : v/(2+v) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h2 : v/(2+v) ≤ v := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    unfold residual
    nlinarith [show 0 < v/(2+v) by positivity]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' e c (show (0:ℝ) ∈ Set.Icc _ _ from ⟨b,a.le⟩)
  exact ⟨t,lt_of_le_of_ne ht.1 (by intro h; rw [← h] at eq; linarith),eq⟩

def U (v : ℝ) := if h : 0 < v then (root_exists h).choose else 1
lemma spec (hv : 0 < v) : 1 < U v ∧ residual v (U v) = 0 := by
  rw [U,dif_pos hv]; exact (root_exists hv).choose_spec
lemma Upos (hv : 0 < v) : 0 < U v := one_pos.trans (spec hv).1
lemma compareU (hv : 0 < v) {a : ℝ} (_ha : 0 < a) (h : 0 ≤ residual v a) :
    a ≤ U v := by
  by_contra! l
  linarith [decreasing hv (Upos hv) l,(spec hv).2]
lemma RU (hv : 0 < v) : R v < U v := by
  have rp := R_pos hv
  have d : 1+v/R v=R v := by field_simp; nlinarith [R_eq hv]
  have e : 0 < residual v (R v) := by
    unfold residual
    rw [d,add_sub_cancel_left]
    positivity
  exact lt_of_le_of_ne (compareU hv rp e.le) (by intro h; rw [h,(spec hv).2] at e; exact lt_irrefl _ e)

lemma Ucont (hv : 0 < v) : ContinuousAt U v := by
  have ev := lt_mem_nhds hv
  have c (a : ℝ) (ha : 0 < a) : ContinuousAt (fun w => residual w a) v := by
    unfold residual; fun_prop
  apply tendsto_order.mpr
  constructor
  · intro a h
    by_cases ha : 0 < a
    · have d : 0 < residual v a := by linarith [decreasing hv ha h,(spec hv).2]
      filter_upwards [ev,(c a ha).eventually (lt_mem_nhds d)] with w hw hd
      change 0 < residual w a at hd
      exact lt_of_le_of_ne (compareU hw ha hd.le)
        (by intro he; rw [he,(spec hw).2] at hd; exact lt_irrefl _ hd)
    filter_upwards [ev] with w hw
    exact lt_of_le_of_lt (le_of_not_gt ha) (Upos hw)
  · intro a h
    have d : residual v a < 0 := by linarith [decreasing hv (Upos hv) h,(spec hv).2]
    filter_upwards [ev,(c a ((Upos hv).trans h)).eventually (gt_mem_nhds d)] with w hw hd
    change residual w a < 0 at hd
    rcases lt_trichotomy (U w) a with u|u|u
    · exact u
    · rw [← u,(spec hw).2] at hd; exact (lt_irrefl _ hd).elim
    linarith [decreasing hw ((Upos hv).trans h) u,(spec hw).2]

def chord (x : ℝ) := (log (U x⁻¹)-f x)/(log (U x)-g x)
def formula (x : ℝ) := (log x+f x+chord x*excess x)/2
lemma gap_pos (hv : 0 < v) : 0 < log (U v)-log (R v) :=
  sub_pos.mpr (log_lt_log (R_pos hv) (RU hv))
lemma chord_pos (hv : 0 < v) : 0 < chord v :=
  div_pos (gap_pos (inv_pos.mpr hv)) (gap_pos hv)
lemma chord_cont (hv : 0 < v) : ContinuousAt chord v := by
  have c {w : ℝ} (hw : 0 < w) : ContinuousAt (fun t => log (U t)-log (R t)) w := by
    have e : ContinuousAt R w := by unfold R; fun_prop
    exact ((Ucont hw).log (Upos hw).ne').sub (e.log (R_pos hw).ne')
  exact ((c (inv_pos.mpr hv)).comp (continuousAt_id.inv₀ hv.ne')).div (c hv) (gap_pos hv).ne'

end SharpT.Frontier.Nine
