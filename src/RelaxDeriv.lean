import RelaxScore
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair

lemma smallJet (e : SecondPath.Edge) (l : 2 ≤ exp t) :
    ∃ y z, Jet t (SecondPath.small e) y z ∧ |y| ≤ 18 ∧ |z| ≤ 81 := by
  have p : Valid true (-t) := by
    intro _
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨y,z,h,d,g⟩ := value_bound p e.1 e.2.2.1 e.2.1.val
  refine ⟨-y,z,h.reflect.congr ?_,by rwa [abs_neg],g⟩
  have tt : 0 < t := one_lt_exp_iff.mp (by linarith)
  filter_upwards [lt_mem_nhds tt] with x hx
  have xp := one_lt_exp_iff.mpr hx
  simp only [SecondPath.small,dif_pos xp,value,side,damp,Bridge.Zside,exp_neg,neg_neg_of_pos hx,
    and_self,if_true]

lemma largeJet (e : SecondPath.Edge) (l : 2 ≤ exp t) :
    ∃ y z, Jet t (SecondPath.large e) y z ∧ |y| ≤ 18 ∧ |z| ≤ 81 := by
  have p : Valid false t := by simp [Valid]
  obtain ⟨y,z,h,d,g⟩ := value_bound p e.1 e.2.2.2 e.2.1.val
  refine ⟨y,z,h.congr ?_,d,g⟩
  have tt : 0 < t := one_lt_exp_iff.mp (by linarith)
  filter_upwards [lt_mem_nhds tt] with x hx
  have xp := one_lt_exp_iff.mpr hx
  simp [SecondPath.large,xp,value,side,damp,Bridge.Xside]

end Pair

namespace Triple

lemma smallJet (e : Route.Edge) (l : 3 ≤ exp t) :
    ∃ y z, Jet t (Route.small e) y z ∧ |y| ≤ 22 ∧ |z| ≤ 129 := by
  have p : Valid true (-t) := by
    intro _
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨y,z,h,d,g⟩ := value_bound p e.1 e.2.2.1 e.2.1.val
  refine ⟨-y,z,h.reflect.congr ?_,by rwa [abs_neg],g⟩
  have tt : 0 < t := one_lt_exp_iff.mp (by linarith)
  filter_upwards [lt_mem_nhds tt] with x hx
  have xp := one_lt_exp_iff.mpr hx
  simp only [Route.small,dif_pos xp,value,side,damp,Fifth.Zside,exp_neg,neg_neg_of_pos hx,
    and_self,if_true]

lemma largeJet (e : Route.Edge) (l : 3 ≤ exp t) :
    ∃ y z, Jet t (Route.large e) y z ∧ |y| ≤ 22 ∧ |z| ≤ 129 := by
  have p : Valid false t := by simp [Valid]
  obtain ⟨y,z,h,d,g⟩ := value_bound p e.1 e.2.2.2 e.2.1.val
  refine ⟨y,z,h.congr ?_,d,g⟩
  have tt : 0 < t := one_lt_exp_iff.mp (by linarith)
  filter_upwards [lt_mem_nhds tt] with x hx
  have xp := one_lt_exp_iff.mpr hx
  simp [Route.large,xp,value,side,damp,Fifth.Xside]

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
