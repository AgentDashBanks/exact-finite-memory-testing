import SupportHistory
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 2600000

/-- D is a finite horizon chosen once at fixed odds. No period or
    unknown periodic solution appears in these tests. -/
def LocalCost (x : ℝ) (k D : ℕ) : Prop :=
  let q := 1/(1+x)
  let a := (1-q)*q^k
  ∀ y : ℕ → ℝ, Strip x k D y →
    (∀ m, 0 < m → m < k → slope x k * log (older y 0 k / older y 0 m) ≤
      (1-q)*q^m-1.01*a) ∧
    1.03*(a*q) ≤ slope x k*log (1+q*y (k+2)/older y 0 (k+1))

def LocalWeights (x : ℝ) (k D : ℕ) (w : Fin (k+1) → ℝ) : Prop :=
  ∀ y : ℕ → ℝ, Strip x k D y → ∀ j : Fin (k+1), w j = 0 ∨
    ∀ m, m=k ∨ m=k+1 → w j ≤ coeff k x m j*
      (1-(log (y 0/y (j.val+1))+len j*(log x-g x m))/3)

def LocalTests (x : ℝ) (k : ℕ) : Prop :=
  ∃ (D : ℕ) (w : Fin (k+1) → ℝ), (∀ j, 0 ≤ w j) ∧ 0 < w 0 ∧
    LocalCost x k D ∧ LocalWeights x k D w ∧ Band x k w

variable {k n D : ℕ} {x t : ℝ}

lemma local_to_weight [NeZero n] (xp : 0 < x) (kp : 0 < k) (tp : 0 < t)
    (v : Fin n → ℝ) (vp : ∀ i, 0 < v i) (u : Fin n → ℝ)
    (bit : ∀ i, u i=0 ∨ u i=1)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i)
    (w : Fin (k+1) → ℝ) (loc : LocalWeights x k D w) :
    WeightBound k x t v u w := by
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  intro i j
  rw [history_log tp dp v vp u bit]
  rcases loc _ (reverse_strip tp v vp u law D i) j with h|h
  · exact Or.inl h
  exact Or.inr (h _ (by unfold sizes;split <;> simp))

/-- The same finite history controls the two cost tests. -/
lemma local_to_cost [NeZero n] (tp : 0 < t)
    (v : Fin n → ℝ) (vp : ∀ i, 0 < v i) (u : Fin n → ℝ)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i)
    (loc : LocalCost x k D) (i : Fin n) :
    let q := 1/(1+x)
    let a := (1-q)*q^k
    let Y := profileY (k+2) t v
    let l := k+2+(i.val+1)
    (∀ m, 0 < m → m < k →
      slope x k * log (window Y l k / window Y l m) ≤ (1-q)*q^m-1.01*a) ∧
    1.03*(a*q) ≤ slope x k*log (1+q*Y (l-(k+2))/window Y l (k+1)) := by
  obtain ⟨small,big⟩ := loc _ (reverse_strip tp v vp u law D i)
  have pos := factorY_pos (k+2) tp v vp i
  dsimp only
  constructor
  · intro m mp mk
    rw [history_window _ tp v i k (by omega),history_window _ tp v i m (by omega),
      mul_div_mul_left _ _ pos.ne']
    exact small m mp mk
  · rw [history_window _ tp v i (k+1) (by omega),history_entry _ tp v i (k+2) le_rfl,
      mul_left_comm (1/(1+x)),mul_div_mul_left _ _ pos.ne']
    exact big

theorem local_sufficient (xp : 0 < x) (kp : 0 < k) (tests : LocalTests x k) :
    Remaining x k := by
  obtain ⟨D,w,wp,w0,prices,weights,band⟩ := tests
  intro n inst u bit t tp v vp law
  have h := local_to_cost tp v vp u law prices
  exact ⟨fun j _ => (h j).1,fun j _ => (h j).2,
    band_spectrum xp kp t v u bit w wp w0 band (local_to_weight xp kp tp v vp u bit law w weights)⟩

theorem from_local {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (tests : LocalTests x k) : exponent p = prediction x k := by
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  exact from_spectrum hp hp1 odds hk lo hi
    (local_sufficient (by linarith) (by omega) tests)

#print axioms from_local
end SharpT.Frontier.Nine.Ordering.Support
