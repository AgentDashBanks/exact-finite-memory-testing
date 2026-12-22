import SupportThirdPath
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Grade AnyWindow

namespace SecondPath
open Bridge (Side V Zside Xside A applyWord H target depth code reward)

abbrev Edge := H × Fin 4 × V × V

def start (s : Side) (q : H) (v : V) : V :=
  let y := applyWord s (depth q) (code q) v
  if 0 < A y then y else applyWord s (depth q) (code q) Bridge.seed

def score (e : Edge) (t : ℝ) : ℝ :=
  let v := exp t
  if h : 1 < v then
    reward (Zside h) (start (Zside h) e.1 e.2.2.1) (code e.1) e.2.1.val (AnyWindow.L v⁻¹ 2) -
    Ordering.slope v 2 *
      reward (Xside h) (start (Xside h) e.1 e.2.2.2) (code e.1) e.2.1.val (AnyWindow.L v 2)
  else 0

def graph (p : ℕ → H → ℝ) : Two.Test H Edge where
  src := Prod.fst
  dst e := target e.1 e.2.1.val e.2.1.isLt
  score := score
  potential := p

theorem fixed_of_checked {x : ℝ} (xl : 2 ≤ x) (xu : x ≤ 3) {p : ℕ → H → ℝ}
    (u : (graph p).Checked) :
    Bridge.Fixed x (log (AnyWindow.L x⁻¹ 2)) (log (AnyWindow.L x 2)) (Ordering.slope x 2) := by
  have xp : 1 < x := by linarith
  obtain ⟨F,f⟩ := (graph p).all_real_edges u xl xu
  apply fixedRoute xp F
  intro q j hj zq xq zp bp
  have t := f (q,⟨j,hj⟩,zq,xq)
  simp only [graph,score,exp_log (zero_lt_one.trans xp),dif_pos xp,start,if_pos zp,if_pos bp] at t
  exact t

end SecondPath

namespace Route
open Fifth (Side V Zside Xside A applyWord)

abbrev Edge := H × Fin 5 × V × V

def start (s : Side) (q : H) (v : V) : V :=
  let y := applyWord s (depth q) (code q) v
  if 0 < A y then y else applyWord s (depth q) (code q) Fifth.seed

def score (e : Edge) (t : ℝ) : ℝ :=
  let v := exp t
  if h : 1 < v then
    reward (Zside h) (start (Zside h) e.1 e.2.2.1) (code e.1) e.2.1.val (AnyWindow.L v⁻¹ 3) -
    Ordering.slope v 3 *
      reward (Xside h) (start (Xside h) e.1 e.2.2.2) (code e.1) e.2.1.val (AnyWindow.L v 3)
  else 0

def graph (p : ℕ → H → ℝ) : Three.Test H Edge where
  src := Prod.fst
  dst e := target e.1 e.2.1.val e.2.1.isLt
  score := score
  potential := p

theorem fixed_of_checked {x : ℝ} (xl : 3 ≤ x) (xu : x ≤ 4) {p : ℕ → H → ℝ}
    (u : (graph p).Checked) :
    Bridge.Fixed x (log (AnyWindow.L x⁻¹ 3)) (log (AnyWindow.L x 3)) (Ordering.slope x 3) := by
  have xp : 1 < x := by linarith
  obtain ⟨F,f⟩ := (graph p).all_real_edges u xl xu
  apply fixedRoute xp F
  intro q j hj zq xq zp bp
  have t := f (q,⟨j,hj⟩,zq,xq)
  simp only [graph,score,exp_log (zero_lt_one.trans xp),dif_pos xp,start,if_pos zp,if_pos bp] at t
  exact t

end Route

namespace Middle

theorem complete_of_graphs {P : ℕ → Bridge.H → ℝ} {Q : ℕ → Route.H → ℝ}
    (two : (SecondPath.graph P).Checked) (three : (Route.graph Q).Checked)
    (cells : CellData)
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
      apply middle_sufficient hp hp1 o (by decide : 2 ≤ 2) (by norm_num;exact e.le) (by norm_num;exact ku.le)
      exact SecondPath.fixed_of_checked e.le ku.le two
    norm_num at e ku
    apply middle_sufficient hp hp1 o (by decide : 2 ≤ 3) (by norm_num;exact e.le) (by norm_num;exact ku.le)
    exact Route.fixed_of_checked e.le ku.le three
  have a : 1 ≤ k := Nat.le_floor (by norm_num;exact xp.le)
  have t : k = 1 := by omega
  rw [t,first_prediction (by linarith)]
  apply rate_exact hp
  rw [t,Nat.cast_one] at ku
  unfold x at ku
  rw [div_lt_iff₀ b] at ku
  linarith

end Middle
end SharpT.Frontier.Nine.Ordering.Support
