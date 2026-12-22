import Frontier.BridgeJoin
import Frontier.BridgeReduceTwo
import Frontier.BridgeReduceThree
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

theorem support9 {x : ℝ} (l : 2 ≤ x) (u : x ≤ 2.000004) : Support x :=
  at_two ⟨Two.bounds,Two.pay0⟩ l u

theorem theorem9 :
    (∀ p x : ℝ, 1/2 < p → p < 1 → x*(1-p)=p → 2 ≤ x → x ≤ 2.000004 →
      exponent p = formula x) ∧ Tendsto (rise exponent) (𝓝[>] 0) (𝓝 slope9) :=
  ⟨fun _ _ hp hp1 e xl xh => exact_of_support hp hp1 e xl (by linarith) (support9 xl xh),
    right_of_support (by norm_num : (2:ℝ)<2.000004) (by norm_num) (fun _ => support9)⟩

theorem first_support : touches (3/25) := by
  have h := at_three (b:=120000000) (h:=Three.h0) ⟨Three.bounds,Three.pay0⟩
  rwa [show val 120000000 = 3/25 by norm_num [val,D]] at h

theorem second_support : touches (1561/10000) := by
  have h := at_three (b:=156100000) (h:=Three.h1) ⟨Three.bounds,Three.pay1⟩
  rwa [show val 156100000 = 1561/10000 by norm_num [val,D]] at h

theorem corner75 : ¬ DifferentiableAt ℝ exponent (3/4) :=
  corner75_of_touches first_support second_support

theorem value75 : exponent (3/4) = (log 3 + log (U (3:ℝ)⁻¹))/2 := by
  have m := first_support
  unfold touches at m
  have h := m.self_of_nhds
  rw [room_zero,mul_zero,add_zero] at h
  simpa [base3,odds75] using le_antisymm h endpoint_lower
#print axioms theorem9
#print axioms corner75
#print axioms value75

end SharpT.Frontier.Nine.Bridge
