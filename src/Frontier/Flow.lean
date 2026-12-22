import Frontier.Reset
import Frontier.Law
noncomputable section
namespace SharpT.Graph
open Real Finset Frontier
variable {x b C p q : ℝ} {μ ν : ℕ → ℝ} {G : Graph} {R : Finset ℕ}
lemma edge_nn (G : Graph) (y t : ℕ) (hp : 0 < p) (hq : 0 < q) : 0 ≤ G.edge p q y t :=
  sum_nonneg fun _ _ => by unfold pc; split_ifs <;> positivity
lemma edge_le (G : Graph) (y t : ℕ) (hp : 0 < p) (hq : 0 < q) (s : p+q=1) :
    G.edge p q y t ≤ 1 := by
  simp only [edge,Fintype.sum_bool,pc,↓reduceIte,Bool.false_eq_true]
  split_ifs <;> linarith
lemma edge_change (G : Graph) (y t : ℕ) (hp : 0 < p) (hq : 0 < q)
    (e : x*q=p) (xl : 1 ≤ x) : G.edge p q y t ≤ x * G.edge q p y t := by
  unfold edge
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  split
  · cases c <;> simp [pc,e]
    exact (show q ≤ p by nlinarith).trans (le_mul_of_one_le_left hp.le xl)
  · simp
lemma flux_nn (hp : 0 < p) (hq : 0 < q) (hμ : ∀ y ∈ G.V, 0 < μ y) (R : Finset ℕ)
    (i : ℕ) : 0 ≤ G.flux p q μ R i := sum_nonneg fun y hy =>
  mul_nonneg (hμ y (mem_sdiff.mp hy).1).le (edge_nn _ _ _ hp hq)
lemma flux_le (hp : 0 < p) (hq : 0 < q) (s : p+q=1)
    (hμ : ∀ y ∈ G.V, 0 < μ y) (R : Finset ℕ) (i : ℕ) :
    G.flux p q μ R i ≤ ∑ y ∈ G.V \ R, μ y :=
  sum_le_sum fun y hy => mul_le_of_le_one_right (hμ y (mem_sdiff.mp hy).1).le (edge_le _ _ _ hp hq s)
lemma flux_change (hp : 0 < p) (hq : 0 < q) (e : x*q=p) (xl : 1 ≤ x)
    (hμ : ∀ y ∈ G.V, 0 < μ y) (out : ∀ y ∈ G.V \ R, μ y ≤ ν y) (i : ℕ) :
    G.flux p q μ R i ≤ x*G.flux q p ν R i := by
  unfold flux
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  rw [mul_left_comm]
  exact mul_le_mul (out y hy) (edge_change G y i hp hq e xl) (edge_nn _ _ _ hp hq)
    ((hμ y (mem_sdiff.mp hy).1).le.trans (out y hy))

lemma combine_flow {F G A B W ε : ℝ} (law : Law x b C) (f : 0 ≤ F) (a : 0 ≤ A) (d : 0 ≤ B)
    (w : 0 ≤ W) (ep : 0 < ε) (u : F ≤ ε) (v : F ≤ x*G) (k : G*B ≤ ε)
    (r : A ≤ W*B^b) : F*A ≤ W*x*ε := by
  have xl : 1 ≤ x := by linarith [law.x2]
  have xp : 0 < x := by linarith
  have bp := law.bp
  have bl := sub_pos.mpr law.bl
  have h : F*B ≤ x*ε := by
    apply (mul_le_mul_of_nonneg_right v d).trans
    rw [mul_assoc]
    gcongr
  have l : F ≤ x*ε := u.trans (le_mul_of_one_le_left ep.le xl)
  rcases f.eq_or_lt with z|pos
  · rw [← z,zero_mul]; positivity
  calc
    _ ≤ F*(W*B^b) := by gcongr
    _ = W*((F*B)^b*F^(1-b)) := by
      rw [mul_rpow f d,mul_right_comm (F^b),← rpow_add pos,show b+(1-b)=1 by ring,rpow_one]; ring
    _ ≤ W*((x*ε)^b*(x*ε)^(1-b)) := by gcongr
    _ = _ := by rw [← rpow_add (by positivity),show b+(1-b)=1 by ring,rpow_one,mul_assoc]
end SharpT.Graph
