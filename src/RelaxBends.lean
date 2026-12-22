import RelaxDeriv
import RelaxCost
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair

theorem regular (e : SecondPath.Edge) (l : 2 ≤ exp t) (h : exp t ≤ 3) :
    -81 ≤ deriv (deriv (SecondPath.small e)) t ∧ |SecondPath.large e t| ≤ 4 ∧
      |deriv (SecondPath.large e) t| ≤ 18 ∧ |deriv (deriv (SecondPath.large e)) t| ≤ 81 := by
  obtain ⟨y,z,i,_,k⟩ := smallJet e l
  obtain ⟨y',z',i',d,g⟩ := largeJet e l
  rw [i.second.deriv,i'.first.deriv,i'.second.deriv]
  refine ⟨(abs_le.mp k).1,?_,d,g⟩
  have hp : 1 < exp t := by linarith
  simp only [SecondPath.large,dif_pos hp]
  exact cost l h hp _ (SecondPath.start_positive _ _ _) _ _

theorem bends : SecondPath.Bends := by
  intro n l h e _
  have a : (1280:ℝ) ≤ n := by exact_mod_cast l
  have b : ((n+1:ℕ):ℝ) ≤ 1920 := by exact_mod_cast h
  have bounds (t : ℝ) (m : t ∈ Set.Icc (Two.node n) (Two.node (n+1))) :
      2 ≤ exp t ∧ exp t ≤ 3 := by
    have f := exp_le_exp.mpr m.1
    have g := exp_le_exp.mpr m.2
    rw [Two.node,exp_log (by linarith)] at f
    rw [Two.node,exp_log (by positivity)] at g
    constructor <;> linarith
  refine ⟨deriv (SecondPath.small e),deriv (SecondPath.large e),deriv (deriv (SecondPath.small e)),
    deriv (deriv (SecondPath.large e)),?_,?_,?_,?_,?_⟩
  · intro t m
    obtain ⟨_,_,k,_⟩ := smallJet e (bounds t m).1
    exact k.first.differentiableAt.hasDerivAt
  · intro t m
    obtain ⟨_,_,k,_⟩ := smallJet e (bounds t m).1
    exact k.second.differentiableAt.hasDerivAt
  · intro t m
    obtain ⟨_,_,k,_⟩ := largeJet e (bounds t m).1
    exact k.first.differentiableAt.hasDerivAt
  · intro t m
    obtain ⟨_,_,k,_⟩ := largeJet e (bounds t m).1
    exact k.second.differentiableAt.hasDerivAt
  intro t m
  obtain ⟨p,q⟩ := bounds t m
  obtain ⟨s,v,w,z⟩ := regular e p q
  exact ⟨by linarith,v,by linarith,by linarith⟩

end Pair

namespace Triple

theorem regular (e : Route.Edge) (l : 3 ≤ exp t) (h : exp t ≤ 4) :
    -129 ≤ deriv (deriv (Route.small e)) t ∧ |Route.large e t| ≤ 7 ∧
      |deriv (Route.large e) t| ≤ 22 ∧ |deriv (deriv (Route.large e)) t| ≤ 129 := by
  obtain ⟨y,z,i,_,k⟩ := smallJet e l
  obtain ⟨y',z',i',d,g⟩ := largeJet e l
  rw [i.second.deriv,i'.first.deriv,i'.second.deriv]
  refine ⟨(abs_le.mp k).1,?_,d,g⟩
  have hp : 1 < exp t := by linarith
  simp only [Route.large,dif_pos hp]
  exact cost l h hp _ (Route.start_positive _ _ _) _ _

theorem bends : Route.Bends := by
  intro n l h e _
  have a : (2592:ℝ) ≤ n := by exact_mod_cast l
  have b : ((n+1:ℕ):ℝ) ≤ 3456 := by exact_mod_cast h
  have bounds (t : ℝ) (m : t ∈ Set.Icc (Three.node n) (Three.node (n+1))) :
      3 ≤ exp t ∧ exp t ≤ 4 := by
    have f := exp_le_exp.mpr m.1
    have g := exp_le_exp.mpr m.2
    rw [Three.node,exp_log (by linarith)] at f
    rw [Three.node,exp_log (by positivity)] at g
    constructor <;> linarith
  refine ⟨deriv (Route.small e),deriv (Route.large e),deriv (deriv (Route.small e)),
    deriv (deriv (Route.large e)),?_,?_,?_,?_,?_⟩
  · intro t m
    obtain ⟨_,_,k,_⟩ := smallJet e (bounds t m).1
    exact k.first.differentiableAt.hasDerivAt
  · intro t m
    obtain ⟨_,_,k,_⟩ := smallJet e (bounds t m).1
    exact k.second.differentiableAt.hasDerivAt
  · intro t m
    obtain ⟨_,_,k,_⟩ := largeJet e (bounds t m).1
    exact k.first.differentiableAt.hasDerivAt
  · intro t m
    obtain ⟨_,_,k,_⟩ := largeJet e (bounds t m).1
    exact k.second.differentiableAt.hasDerivAt
  intro t m
  obtain ⟨p,q⟩ := bounds t m
  obtain ⟨s,v,w,z⟩ := regular e p q
  exact ⟨by linarith,v,by linarith,by linarith⟩

end Triple

theorem reduced {P : ℕ → Bridge.H → ℝ} {Q : ℕ → Route.H → ℝ}
    (n2 : SecondPath.Nodes P) (n3 : Route.Nodes Q)
    (tests : Middle.MeshTests) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ :=
  verification_target n2 Pair.bends n3 Triple.bends tests hp hp1

end SharpT.Frontier.Nine.Ordering.Support.Relax
