import SupportMatched
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Grade AnyWindow Middle
open scoped Classical

namespace SecondPath

def small (e : Edge) (t : ℝ) :=
  if hp : 1 < exp t then
    let z := Bridge.Zside hp
    Bridge.reward z (start z e.1 e.2.2.1) (Bridge.code e.1) e.2.1.val (L (exp t)⁻¹ 2)
  else 0

def large (e : Edge) (t : ℝ) :=
  if hp : 1 < exp t then
    let z := Bridge.Xside hp
    Bridge.reward z (start z e.1 e.2.2.2) (Bridge.code e.1) e.2.1.val (L (exp t) 2)
  else 0

lemma score_eq (e : Edge) : score e = residue 2 (small e) (large e) := by
  funext t
  simp only [score,residue,beta_eq,small,large]
  split <;> simp

def Nodes (P : ℕ → Bridge.H → ℝ) := ∀ n : ℕ, 1280 ≤ n → n ≤ 1920 → ∀ e : Edge,
  let d := P n ((graph P).dst e) - P n ((graph P).src e)
  if matched e then 0 ≤ d else score e (Two.node n) + 1/10000 ≤ d

def Bends := ∀ n : ℕ, 1280 ≤ n → n < 1920 → ∀ e : Edge, ¬ matched e →
  ∃ I' J' I'' J'' : ℝ → ℝ, Regular (Two.node n) (Two.node (n+1))
    4 34 85 (small e) (large e) I' J' I'' J''

theorem checked {P : ℕ → Bridge.H → ℝ} (a : Nodes P) (b : Bends) : (graph P).Checked := by
  intro n l u e
  have m := a n l u.le e
  have r := a (n+1) (by omega) (by omega) e
  dsimp only at m r ⊢
  by_cases h : matched e
  · rw [if_pos h] at m r
    exact Or.inl ⟨fun t _ => matched_zero e h t,m,r⟩
  rw [if_neg h] at m r
  refine Or.inr ⟨?_,m,r⟩
  obtain ⟨I',J',I'',J'',f⟩ := b n l u e h
  have ll : (1280:ℝ) ≤ n := by exact_mod_cast l
  have p : 2 ≤ exp (Two.node n) := by
    rw [Two.node,exp_log (by linarith)]
    linarith
  simp only [graph,score_eq]
  exact lift2 p f

end SecondPath

namespace Route

def small (e : Edge) (t : ℝ) :=
  if hp : 1 < exp t then
    let z := Fifth.Zside hp
    reward z (start z e.1 e.2.2.1) (code e.1) e.2.1.val (L (exp t)⁻¹ 3)
  else 0

def large (e : Edge) (t : ℝ) :=
  if hp : 1 < exp t then
    let z := Fifth.Xside hp
    reward z (start z e.1 e.2.2.2) (code e.1) e.2.1.val (L (exp t) 3)
  else 0

lemma score_eq (e : Edge) : score e = residue 3 (small e) (large e) := by
  funext t
  simp only [score,residue,beta_eq,small,large]
  split <;> simp

def Nodes (P : ℕ → H → ℝ) := ∀ n : ℕ, 2592 ≤ n → n ≤ 3456 → ∀ e : Edge,
  let d := P n ((graph P).dst e) - P n ((graph P).src e)
  if matched e then 0 ≤ d else score e (Three.node n) + 6/100000 ≤ d

def Bends := ∀ n : ℕ, 2592 ≤ n → n < 3456 → ∀ e : Edge, ¬ matched e →
  ∃ I' J' I'' J'' : ℝ → ℝ, Regular (Three.node n) (Three.node (n+1))
    7 44 160 (small e) (large e) I' J' I'' J''

theorem checked {P : ℕ → H → ℝ} (a : Nodes P) (b : Bends) : (graph P).Checked := by
  intro n l u e
  have m := a n l u.le e
  have r := a (n+1) (by omega) (by omega) e
  dsimp only at m r ⊢
  by_cases h : matched e
  · rw [if_pos h] at m r
    exact Or.inl ⟨fun t _ => matched_zero e h t,m,r⟩
  rw [if_neg h] at m r
  refine Or.inr ⟨?_,m,r⟩
  obtain ⟨I',J',I'',J'',f⟩ := b n l u e h
  have ll : (2592:ℝ) ≤ n := by exact_mod_cast l
  have p : 3 ≤ exp (Three.node n) := by
    rw [Three.node,exp_log (by linarith)]
    linarith
  simp only [graph,score_eq]
  exact lift3 p f

end Route

theorem verification_target {P : ℕ → Bridge.H → ℝ} {Q : ℕ → Route.H → ℝ}
    (n2 : SecondPath.Nodes P) (b2 : SecondPath.Bends)
    (n3 : Route.Nodes Q) (b3 : Route.Bends)
    (tests : Middle.MeshTests) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ :=
  Middle.complete_of_mesh (SecondPath.checked n2 b2) (Route.checked n3 b3) tests hp hp1

end SharpT.Frontier.Nine.Ordering.Support
