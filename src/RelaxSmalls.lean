import RelaxSegment
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Grade AnyWindow
open scoped Classical
set_option maxHeartbeats 4000000
theorem assemble2 (all2 : ∀ n : ℕ, 1280 ≤ n → n ≤ 1920 → Pair.Solved n) : ∃ P, SecondPath.Nodes P := by
  let P (n : ℕ) := if h : 1280 ≤ n ∧ n ≤ 1920 then
    Classical.choose (all2 n h.1 h.2) else (fun _ => (0:ℝ))
  refine ⟨P,?_⟩
  intro n l h e
  have y := Classical.choose_spec (all2 n l h) e
  simpa only [SecondPath.graph,P,dif_pos (And.intro l h)] using y
theorem assemble3 (all3 : ∀ n : ℕ, 2592 ≤ n → n ≤ 3456 → Triple.Solved n) : ∃ P, Route.Nodes P := by
  let P (n : ℕ) := if h : 2592 ≤ n ∧ n ≤ 3456 then
    Classical.choose (all3 n h.1 h.2) else (fun _ => (0:ℝ))
  refine ⟨P,?_⟩
  intro n l h e
  have y := Classical.choose_spec (all3 n l h) e
  simpa only [Route.graph,P,dif_pos (And.intro l h)] using y

theorem complete_small (all2 : ∀ n : ℕ, 1280 ≤ n → n ≤ 1920 → Pair.Solved n)
    (all3 : ∀ n : ℕ, 2592 ≤ n → n ≤ 3456 → Triple.Solved n)
    {p : ℝ} (lo : 2/3 ≤ p) (hi : p ≤ 4/5) :
    exponent p = prediction (p/(1-p)) (if p < 3/4 then 2 else 3) := by
  have hp : 1/2 < p := by linarith
  have hp1 : p < 1 := by linarith
  have b : 0 < 1-p := by linarith
  have odds := div_mul_cancel₀ p b.ne'
  split
  · rename_i h
    have l : 2 ≤ p/(1-p) := (le_div_iff₀ b).mpr (by linarith)
    have u : p/(1-p) ≤ 3 := (div_le_iff₀ b).mpr (by linarith)
    obtain ⟨_,t⟩ := assemble2 all2
    apply middle_sufficient hp hp1 odds (by decide : 2 ≤ 2) (by norm_num;exact l) (by norm_num;exact u)
    exact SecondPath.fixed_of_checked l u (SecondPath.checked t Pair.bends)
  rename_i h
  have l : 3 ≤ p/(1-p) := (le_div_iff₀ b).mpr (by linarith)
  have u : p/(1-p) ≤ 4 := (div_le_iff₀ b).mpr (by linarith)
  obtain ⟨_,t⟩ := assemble3 all3
  apply middle_sufficient hp hp1 odds (by decide : 2 ≤ 3) (by norm_num;exact l) (by norm_num;exact u)
  exact Route.fixed_of_checked l u (Route.checked t Triple.bends)

#print axioms complete_small
end SharpT.Frontier.Nine.Ordering.Support.Relax
