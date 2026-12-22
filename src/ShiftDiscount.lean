import ShiftResult
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
def scaled (k : ℕ) (x : ℝ) (h : Fin (k+1) → ℝ) (j : Fin (k+1)) :=
  if j.val < k then (1-h j/3)*coeff k x (k+1) j else 0

def allowance (x : ℝ) (k : ℕ) (j : Fin (k+1)) (h : ℝ) :=
  (1+h+h^2/2+h^3/6)/(x/L x (k+1))^(j.val+1)

lemma charge (xp : 0 < x) (j : Fin (k+1)) {h : ℝ} (hp : 0 ≤ h) :
    log (allowance x k j h)+len j*(log x-g x (k+1)) ≤ h := by
  have p := lp xp (Nat.succ_pos k)
  have u : 0 < 1+h+h^2/2+h^3/6 := by positivity
  have e := log_le_log u (Bridge.taylor h)
  rw [log_exp] at e
  rw [allowance,log_div u.ne' (pow_pos (div_pos xp p) _).ne',log_pow,log_div xp.ne' p.ne']
  unfold len g
  push_cast
  linarith only [e]

def Conditions (x : ℝ) (k d : ℕ) (h : Fin (k+1) → ℝ) : Prop :=
  ∀ j : Fin (k+1), j.val < k →
    0 ≤ h j ∧ h j < 3 ∧
    RowPass x k d (compareRow (allowance x k j (h j)) (pinRow (j.val+1)) 1 (pinRow 0)) ∧
    (1-h j/3)*coeff k x (k+1) j ≤ (1-h j/3 - len j * dg x k/3)*coeff k x k j

lemma variable_weights (xp : 0 < x) (kp : 0 < k) {h : Fin (k+1) → ℝ}
    (e : Conditions x k d h) : WeightRows x k d (scaled k x h) := by
  intro j
  by_cases t : j.val < k
  · obtain ⟨u,_,r,v⟩ := e j t
    refine Or.inr ⟨_,r,?_⟩
    intro m hm
    have c := charge xp j u
    have cp : 0 ≤ coeff k x m j := div_nonneg (raw_pos xp (by omega) j) (moment_pos xp (by omega) _).le
    rw [scaled,if_pos t]
    rcases hm with rfl|rfl
    · apply v.trans
      rw [mul_comm _ (coeff _ _ _ _)]
      apply mul_le_mul_of_nonneg_left _ cp
      unfold dg
      linarith only [c]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [c]) cp
  exact Or.inl (by simp [scaled,t])

theorem variable_test (xp : 0 < x) (kp : 0 < k) {h : Fin (k+1) → ℝ}
    (e : Conditions x k d h) (c : CostRows x k d)
    (f : PositiveOn 0 1 (marginPoly x k (scaled k x h))) : FiniteTests x k := by
  have mp := moment_pos xp (Nat.succ_pos k) k
  refine ⟨d,scaled k x h,?_,?_,c,variable_weights xp kp e,Or.inr f⟩
  · intro j
    unfold scaled
    split
    · rename_i jt
      have hi := (e j jt).2.1
      exact mul_nonneg (by linarith) (div_nonneg (raw_pos xp (by omega) _) mp.le)
    exact le_rfl
  have z : (0 : Fin (k+1)).val < k := by simpa using kp
  have hi := (e 0 z).2.1
  rw [scaled,if_pos z]
  exact mul_pos (by linarith) (div_pos (by simp [raw]) mp)

end SharpT.Frontier.Nine.Ordering.Support.Shift
