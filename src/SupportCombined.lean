import SupportBoundary
import SupportTwo
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
open Filter Topology

theorem above60_limit {p : ℝ} (hp : 60/61 ≤ p) (hp1 : p < 1) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop
      (𝓝 (prediction (p/(1-p)) ⌊p/(1-p)⌋₊)) := by
  rw [←above60 hp hp1]
  have b : 0 < 1-p := by linarith
  exact machine_limit (by linarith) hp1 (div_mul_cancel₀ p b.ne')
    ((le_div_iff₀ b).mpr (by linarith))

def TwoData : Prop :=
  ∃ (V E : Type) (_ : Finite V) (G : Two.Test V E),
    G.Checked ∧ ∀ x : ℝ, 2.000004 < x → x < 3 → G.Covers x

def ThreeData : Prop :=
  ∃ (V E : Type) (_ : Finite V) (G : Three.Test V E),
    G.Checked ∧ ∀ x : ℝ, 3 < x → x < 4 → G.Covers x

def CellData : Prop :=
  ∀ k : ℕ, 4 ≤ k → k < 60 → ∀ x : ℝ, k < x → x < (k:ℝ)+1 → FiniteTests x k

theorem complete_of_data (two : TwoData) (three : ThreeData) (cells : CellData)
    {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  let x := p/(1-p)
  let k := ⌊x⌋₊
  have b : 0 < 1-p := by linarith
  have xp : 1 < x := (one_lt_div b).mpr (by linarith)
  have kl : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have ku : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have o : x*(1-p)=p := div_mul_cancel₀ p b.ne'
  change exponent p = prediction x k
  by_cases h : 2 ≤ k
  · by_cases u : 60 ≤ k
    · exact tail_exact hp hp1 o u kl ku.le
    rcases kl.eq_or_lt with e|e
    · rw [←e] at o ⊢
      have pe : p = (k:ℝ)/(k+1) := (eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0)).mpr (by linarith)
      rw [pe]
      exact all_integer h
    by_cases h4 : 4 ≤ k
    · exact from_finite hp hp1 o h4 kl ku.le (cells k h4 (by omega) x e ku)
    interval_cases k
    · norm_num at e ku
      by_cases c : x ≤ 2.000004
      · exact initial_two hp hp1 o e.le c
      obtain ⟨V,E,inst,G,test,paths⟩ := two
      exact G.whole_interval test e.le ku.le (paths x (lt_of_not_ge c) ku) hp hp1 o
    norm_num at e ku
    obtain ⟨V,E,inst,G,test,paths⟩ := three
    exact G.whole_interval test e.le ku.le (paths x e ku) hp hp1 o
  have a : 1 ≤ k := Nat.le_floor (by norm_num;exact xp.le)
  have t : k = 1 := by omega
  rw [t,first_prediction (by linarith)]
  apply rate_exact hp
  rw [t,Nat.cast_one] at ku
  unfold x at ku
  rw [div_lt_iff₀ b] at ku
  linarith

end SharpT.Frontier.Nine.Ordering.Support.Middle
