import RelaxGrid
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair

def short (s : Bridge.Side) (q : Bridge.H) (j : ℕ) (z : ℝ) (d : ℕ) (i : Fin 4) :=
  Bridge.reward s (Bridge.applyWord s d (Bridge.code q) (ray i)) (Bridge.code q) j z

lemma shorten (s : Bridge.Side) (q : Bridge.H) (j : ℕ) (z : ℝ) (v : Bridge.V)
    {d : ℕ} (cut : d ≤ Bridge.depth q) :
    (∃ i, gain s q j z v ≤ short s q j z d i) ∧
    (∃ i, short s q j z d i ≤ gain s q j z v) := by
  obtain ⟨w,hw⟩ := Bridge.trim s (Bridge.code q) d (Bridge.depth q) cut (chosen v)
  have g : SecondPath.start s q v = Bridge.applyWord s d (Bridge.code q) w := (starting s q v).trans hw
  have wp := SecondPath.start_positive s q v
  rw [g,survives] at wp
  let f := Bridge.applyWord s d (Bridge.code q)
  have y (u : Bridge.V) (p : 0 < Bridge.A u) : 0 < Bridge.P s j (Bridge.move s j (f u)) := by
    apply lt_of_lt_of_le _ (Bridge.pa _ _ _)
    rw [Bridge.ma]
    exact ((survives s u d (Bridge.code q)).mpr p).trans_le
      (le_add_of_nonneg_left (Bridge.move s j (f u)).ha)
  have x (u : Bridge.V) (p : 0 < Bridge.A u) : 0 < Bridge.P s (Bridge.code q % 4) (f u) :=
    ((survives s u d (Bridge.code q)).mpr p).trans_le (Bridge.pa _ _ _)
  have a := blendWord s d (Bridge.code q) w
  simp only [gain,g]
  exact extremes ((a.step s j).pay s j) (a.pay s (Bridge.code q % 4)) (weights_nn _)
    (y w wp) (x w wp) (fun i => y (ray i) (ray_pos i))
    (fun i => x (ray i) (ray_pos i)) (log z)

lemma uncut (s : Bridge.Side) (q : Bridge.H) (j : ℕ) (z : ℝ) (i : Fin 4) :
    short s q j z (Bridge.depth q) i = gain s q j z (ray i) := by
  simp only [short,gain,starting,chosen,if_pos (ray_pos i)]

end Pair

namespace Triple

def short (s : Fifth.Side) (q : Route.H) (j : ℕ) (z : ℝ) (d : ℕ) (i : Fin 5) :=
  Route.reward s (Fifth.applyWord s d (Route.code q) (ray i)) (Route.code q) j z

lemma shorten (s : Fifth.Side) (q : Route.H) (j : ℕ) (z : ℝ) (v : Fifth.V)
    {d : ℕ} (cut : d ≤ Route.depth q) :
    (∃ i, gain s q j z v ≤ short s q j z d i) ∧
    (∃ i, short s q j z d i ≤ gain s q j z v) := by
  obtain ⟨w,hw⟩ := Route.trim s (Route.code q) d (Route.depth q) cut (chosen v)
  have g : Route.start s q v = Fifth.applyWord s d (Route.code q) w := (starting s q v).trans hw
  have wp := Route.start_positive s q v
  rw [g,survives] at wp
  let f := Fifth.applyWord s d (Route.code q)
  have y (u : Fifth.V) (p : 0 < Fifth.A u) : 0 < Route.P s j (Fifth.move s j (f u)) := by
    apply lt_of_lt_of_le _ (Route.pa _ _ _)
    rw [Fifth.ma]
    exact ((survives s u d (Route.code q)).mpr p).trans_le
      (le_add_of_nonneg_left (Fifth.move s j (f u)).ha)
  have x (u : Fifth.V) (p : 0 < Fifth.A u) : 0 < Route.P s (Route.code q % 5) (f u) :=
    ((survives s u d (Route.code q)).mpr p).trans_le (Route.pa _ _ _)
  have a := blendWord s d (Route.code q) w
  simp only [gain,g]
  exact extremes ((a.step s j).pay s j) (a.pay s (Route.code q % 5)) (weights_nn _)
    (y w wp) (x w wp) (fun i => y (ray i) (ray_pos i))
    (fun i => x (ray i) (ray_pos i)) (log z)

lemma uncut (s : Fifth.Side) (q : Route.H) (j : ℕ) (z : ℝ) (i : Fin 5) :
    short s q j z (Route.depth q) i = gain s q j z (ray i) := by
  simp only [short,gain,starting,chosen,if_pos (ray_pos i)]

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
