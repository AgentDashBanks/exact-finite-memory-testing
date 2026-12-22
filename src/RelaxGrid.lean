import RelaxRays
import RelaxBends
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
open scoped Classical
lemma positiveSlope {x : ℝ} {k : ℕ} (xp : 0 < x) (kp : 0 < k) :
    0 ≤ Ordering.slope x k :=
  div_nonneg (sub_nonneg.mpr (log_le_log (lp (inv_pos.mpr xp) kp) (grow (inv_pos.mpr xp) kp).le))
    (sub_nonneg.mpr (log_le_log (lp xp kp) (grow xp kp).le))

namespace Pair

def gain (s : Bridge.Side) (q : Bridge.H) (j : ℕ) (z : ℝ) (v : Bridge.V) :=
  Bridge.reward s (SecondPath.start s q v) (Bridge.code q) j z

lemma gain_range (s : Bridge.Side) (q : Bridge.H) (j : ℕ) (z : ℝ) (v : Bridge.V) :
    (∃ i, gain s q j z v ≤ gain s q j z (ray i)) ∧
    (∃ i, gain s q j z (ray i) ≤ gain s q j z v) := by
  have a := blendStart s q v
  have y (u : Bridge.V) : 0 < Bridge.P s j (Bridge.move s j (SecondPath.start s q u)) := by
    apply lt_of_lt_of_le _ (Bridge.pa _ _ _)
    rw [Bridge.ma]
    exact (SecondPath.start_positive s q u).trans_le
      (le_add_of_nonneg_left (Bridge.move s j (SecondPath.start s q u)).ha)
  have x (u : Bridge.V) : 0 < Bridge.P s (Bridge.code q % 4) (SecondPath.start s q u) :=
    (SecondPath.start_positive _ _ _).trans_le (Bridge.pa _ _ _)
  exact extremes ((a.step s j).pay s j) (a.pay s (Bridge.code q % 4)) (weights_nn _)
    (y v) (x v) (fun i => y (ray i)) (fun i => x (ray i)) (log z)

def edge (q : Bridge.H) (j i l : Fin 4) : SecondPath.Edge := (q,j,ray i,ray l)

lemma worst (e : SecondPath.Edge) (t : ℝ) :
    ∃ i l, SecondPath.score e t ≤ SecondPath.score (edge e.1 e.2.1 i l) t := by
  by_cases h : 1 < exp t
  · obtain ⟨i,y⟩ := (gain_range (Bridge.Zside h) e.1 e.2.1.val (L (exp t)⁻¹ 2) e.2.2.1).1
    obtain ⟨l,x⟩ := (gain_range (Bridge.Xside h) e.1 e.2.1.val (L (exp t) 2) e.2.2.2).2
    refine ⟨i,l,?_⟩
    simp only [SecondPath.score,dif_pos h,edge]
    exact sub_le_sub y (mul_le_mul_of_nonneg_left x (positiveSlope (exp_pos _) (by decide)))
  exact ⟨0,0,by simp [SecondPath.score,h]⟩

def Grid (p : ℕ → Bridge.H → ℝ) := ∀ n : ℕ, 1280 ≤ n → n ≤ 1920 →
  ∀ q : Bridge.H, ∀ j i l : Fin 4,
    let e := edge q j i l
    let d := p n (Bridge.target q j.val j.isLt) - p n q
    if SecondPath.matched e then 0 ≤ d else SecondPath.score e (Two.node n) + 1/10000 ≤ d

theorem nodes_iff {p : ℕ → Bridge.H → ℝ} : SecondPath.Nodes p ↔ Grid p := by
  refine ⟨fun h n a b q j i l => h n a b (edge q j i l),?_⟩
  intro h n a b e
  obtain ⟨i,l,w⟩ := worst e (Two.node n)
  have f := h n a b e.1 e.2.1 i l
  dsimp only at f ⊢
  have same : SecondPath.matched (edge e.1 e.2.1 i l) = SecondPath.matched e := rfl
  by_cases z : SecondPath.matched e
  · rw [if_pos z]
    rw [if_pos (same.mpr z)] at f
    exact f
  rw [if_neg z]
  rw [if_neg (show ¬ SecondPath.matched (edge e.1 e.2.1 i l) from z)] at f
  exact (add_le_add w le_rfl).trans f

end Pair

namespace Triple

def gain (s : Fifth.Side) (q : Route.H) (j : ℕ) (z : ℝ) (v : Fifth.V) :=
  Route.reward s (Route.start s q v) (Route.code q) j z

lemma gain_range (s : Fifth.Side) (q : Route.H) (j : ℕ) (z : ℝ) (v : Fifth.V) :
    (∃ i, gain s q j z v ≤ gain s q j z (ray i)) ∧
    (∃ i, gain s q j z (ray i) ≤ gain s q j z v) := by
  have a := blendStart s q v
  have y (u : Fifth.V) : 0 < Route.P s j (Fifth.move s j (Route.start s q u)) := by
    apply lt_of_lt_of_le _ (Route.pa _ _ _)
    rw [Fifth.ma]
    exact (Route.start_positive s q u).trans_le
      (le_add_of_nonneg_left (Fifth.move s j (Route.start s q u)).ha)
  have x (u : Fifth.V) : 0 < Route.P s (Route.code q % 5) (Route.start s q u) :=
    (Route.start_positive _ _ _).trans_le (Route.pa _ _ _)
  exact extremes ((a.step s j).pay s j) (a.pay s (Route.code q % 5)) (weights_nn _)
    (y v) (x v) (fun i => y (ray i)) (fun i => x (ray i)) (log z)

def edge (q : Route.H) (j i l : Fin 5) : Route.Edge := (q,j,ray i,ray l)

lemma worst (e : Route.Edge) (t : ℝ) :
    ∃ i l, Route.score e t ≤ Route.score (edge e.1 e.2.1 i l) t := by
  by_cases h : 1 < exp t
  · obtain ⟨i,y⟩ := (gain_range (Fifth.Zside h) e.1 e.2.1.val (L (exp t)⁻¹ 3) e.2.2.1).1
    obtain ⟨l,x⟩ := (gain_range (Fifth.Xside h) e.1 e.2.1.val (L (exp t) 3) e.2.2.2).2
    refine ⟨i,l,?_⟩
    simp only [Route.score,dif_pos h,edge]
    exact sub_le_sub y (mul_le_mul_of_nonneg_left x (positiveSlope (exp_pos _) (by decide)))
  exact ⟨0,0,by simp [Route.score,h]⟩

def Grid (p : ℕ → Route.H → ℝ) := ∀ n : ℕ, 2592 ≤ n → n ≤ 3456 →
  ∀ q : Route.H, ∀ j i l : Fin 5,
    let e := edge q j i l
    let d := p n (Route.target q j.val j.isLt) - p n q
    if Route.matched e then 0 ≤ d else Route.score e (Three.node n) + 6/100000 ≤ d

theorem nodes_iff {p : ℕ → Route.H → ℝ} : Route.Nodes p ↔ Grid p := by
  refine ⟨fun h n a b q j i l => h n a b (edge q j i l),?_⟩
  intro h n a b e
  obtain ⟨i,l,w⟩ := worst e (Three.node n)
  have f := h n a b e.1 e.2.1 i l
  dsimp only at f ⊢
  have same : Route.matched (edge e.1 e.2.1 i l) = Route.matched e := rfl
  by_cases z : Route.matched e
  · rw [if_pos z]
    rw [if_pos (same.mpr z)] at f
    exact f
  rw [if_neg z]
  rw [if_neg (show ¬ Route.matched (edge e.1 e.2.1 i l) from z)] at f
  exact (add_le_add w le_rfl).trans f

end Triple

theorem grid_sufficient {P : ℕ → Bridge.H → ℝ} {Q : ℕ → Route.H → ℝ}
    (n2 : Pair.Grid P) (n3 : Triple.Grid Q)
    (tests : Middle.MeshTests) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ :=
  reduced (Pair.nodes_iff.mpr n2) (Triple.nodes_iff.mpr n3) tests hp hp1

end SharpT.Frontier.Nine.Ordering.Support.Relax
