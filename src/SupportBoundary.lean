import SupportMidExact
import Frontier.BridgeFinal
import Frontier.FifthFinal
import Frontier.IntFinal
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma cubic_root (xp : 0 < x) : L x 3 = U x := by
  have l : Nine.residual x (L x 3) = 0 := by
    have t := (specL xp (by decide : 0 < 3)).2
    norm_num [AnyWindow.total,Finset.sum_range_succ] at t
    unfold Nine.residual
    linarith only [t]
  have r := (Nine.spec xp).2
  rcases lt_trichotomy (L x 3) (U x) with h|h|h
  · linarith only [l,r,decreasing xp (lp xp (by decide : 0 < 3)) h]
  · exact h
  linarith only [l,r,decreasing xp (Upos xp) h]

lemma two_formula (xp : 0 < x) : prediction x 2 = formula x := by
  unfold prediction formula chord excess Frontier.f Frontier.g
  rw [L_two xp,L_two (inv_pos.mpr xp),cubic_root xp,cubic_root (inv_pos.mpr xp)]

theorem initial_two {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (lo : 2 ≤ x) (hi : x ≤ 2.000004) : exponent p = prediction x 2 := by
  rw [two_formula (by linarith)]
  exact Bridge.theorem9.1 p x hp hp1 odds lo hi

lemma at_integer (hk : 0 < k) :
    prediction k k = (log k + log (L (k:ℝ)⁻¹ k))/2 := by
  have xp : (0:ℝ) < k := by positivity
  have a : L k k ≤ k := (bracketL xp hk le_rfl (by linarith)).1
  have e : AnyWindow.total k k k = k := by simp [AnyWindow.total,div_self xp.ne']
  have b := AnyWindow.dec xp (lp xp hk) a k
  rw [e,(specL xp hk).2] at b
  unfold prediction
  simp [le_antisymm a b]

theorem all_integer (hk : 2 ≤ k) :
    exponent ((k:ℝ)/(k+1)) = prediction k k := by
  by_cases h : 5 ≤ k
  · rw [at_integer (by omega)]
    exact (Integers.integer_odds k h).1
  interval_cases k
  · norm_num
    apply initial_two <;> norm_num
  · rw [at_integer (by decide)]
    norm_num
    rw [one_div,cubic_root (by norm_num : (0:ℝ)<(3:ℝ)⁻¹)]
    exact Bridge.value75
  · rw [at_integer (by decide)]
    norm_num
    rw [one_div]
    exact Fifth.value80

end SharpT.Frontier.Nine.Ordering.Support.Middle
