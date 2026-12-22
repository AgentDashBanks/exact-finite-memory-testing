import Frontier.BridgeExp
import Frontier.BridgeMix
import Frontier.FifthRaw
noncomputable section
namespace SharpT.Frontier.Nine.Fifth
open Real Grade Filter Topology

def val (n : ℕ) := (n:ℝ)/D
def unbias (n : ℕ) := val n - 4
lemma dp : (0:ℝ)<D := by norm_num [D]
lemma valpos (n : ℕ) : 0 ≤ val n := div_nonneg (Nat.cast_nonneg n) dp.le
lemma scale_pos : (0:ℝ)<scale := by unfold scale; push_cast; have := dp; positivity
theorem exponential (y : ℕ) :
    ((cube y:ℝ)/scale)^64 ≤ exp (unbias y) := by
  let s := unbias y / 64
  have a : (cube y:ℝ)/scale = 1+s+s^2/2+s^3/6 := by
    unfold s unbias val cube scale D
    push_cast
    ring
  have b : exp (unbias y) = exp s ^ 64 := by
    rw [← exp_nat_mul]; unfold s; push_cast; ring_nf
  rw [b]
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) scale_pos.le)
    (a.le.trans (Bridge.taylor s)) 64


def W (v : ℝ) := AnyWindow.L v 4
lemma wp {v : ℝ} (h : 0 < v) : 0 < W v := AnyWindow.lp h (by decide)
lemma weq {v : ℝ} (h : 0 < v) :
    W v ^ 4 = W v ^ 3 + v*W v^2 + v^2*W v + v^3 := by
  have e : AnyWindow.total v (W v) 4 = W v := (AnyWindow.specL h (by decide)).2
  have p := wp h
  norm_num [AnyWindow.total,Finset.sum_range_succ] at e
  field_simp at e
  first | linarith | apply mul_left_cancel₀ (show W v ^ 3 ≠ 0 by positivity); linarith
        | apply mul_left_cancel₀ (show W v ^ 2 ≠ 0 by positivity); linarith
        | apply mul_left_cancel₀ (wp h).ne'; linarith
lemma w1 {v : ℝ} (h : 0 < v) : 1 ≤ W v := (AnyWindow.specL h (by decide)).1
lemma w4 : W 4 = 4 := by
  have e := AnyWindow.bracketL (by norm_num : (0:ℝ)<4) (k:=4) (by decide) (by norm_num) (by norm_num)
  have g := AnyWindow.bracketL (by norm_num : (0:ℝ)<4) (k:=3) (by decide) (by norm_num) (by norm_num)
  exact le_antisymm e.1 g.2

end SharpT.Frontier.Nine.Fifth
