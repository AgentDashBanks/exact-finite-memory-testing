import SupportCubic
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def separated (i : ℕ) : Bool :=
  if i < 756 then decide (rootLo i 2 + 1 ≤ rootLo i 0) else true

theorem root_separation : Packed.scan separated 10 0 = true := by decide +kernel

def deltaLow (i : ℕ) :=
  let t := probe (rootLo i 0)/probe (rootLo i 2+1)-1
  cubic t-t^4/4

def deltaHigh (i : ℕ) :=
  cubic (probe (rootLo i 1+1)/probe (rootLo i 3)-1)

theorem enclose_gap {i : ℕ} (hi : i < 756) {x : ℝ}
    (a : cut i ≤ 8192*x) (b : 8192*x ≤ cut (i+1)) :
    deltaLow i ≤ dg x (index i) ∧ dg x (index i) ≤ deltaHigh i := by
  have check := Packed.scan_sound mesh_test (Nat.zero_le i) (show i < 0+2^10 by omega)
  rw [okCut,if_pos hi,decide_eq_true_eq] at check
  have h := Packed.scan_sound brackets (Nat.zero_le i) (show i < 0+2^10 by omega)
  simp only [testCell,if_pos hi,Bool.and_eq_true] at h
  have kp : 0 < index i := by omega
  have kl : 0 < cut i := by omega
  have kr : 0 < cut (i+1) := by omega
  have l : (cut i:ℝ)/8192 ≤ x := by linarith
  have r : x ≤ (cut (i+1):ℝ)/8192 := by linarith
  have lp : (0:ℝ) < (cut i:ℝ)/8192 := by positivity
  have xp := lp.trans_le l
  have kp' := Nat.succ_pos (index i)
  have rp : (0:ℝ) < (cut (i+1):ℝ)/8192 := xp.trans_le r
  have sc : (0:ℝ) < scale18 := by norm_num [scale18]
  have order := Packed.scan_sound root_separation (Nat.zero_le i) (show i < 0+2^10 by omega)
  rw [separated,if_pos hi,decide_eq_true_eq] at order
  have e : probe (rootLo i 2+1) ≤ probe (rootLo i 0) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr order) sc.le
  have p : 0 < probe (rootLo i 2+1) := by unfold probe;positivity
  have t : testRoot (index i + 1) (cut (i+1)) (rootLo i 3) = true := h.2
  rw [testRoot,decide_eq_true_eq] at t
  have p' : 0 < probe (rootLo i 3) := div_pos (Nat.cast_pos.mpr t.1) sc
  exact ⟨(log_gap_bounds kp lp (testRoot_sound kp kl h.1.1.1).1
    (testRoot_sound kp' kl h.1.2).2 p e).trans (gap_mono kp lp l),
    (gap_mono kp xp r).trans (log_gap_top kp rp (testRoot_sound kp kr h.1.1.2).2
      (testRoot_sound kp' kr h.2).1 p')⟩
end SharpT.Frontier.Nine.Ordering.Support.Middle
