import SupportLocal
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 2800000
variable {x : ℝ} {k D : ℕ}

def rowValue (k : ℕ) (r y : ℕ → ℝ) (b : ℕ) := ∑ i ∈ range (k+2), r i*y (b+i)

def advance (x : ℝ) (k : ℕ) (r : ℕ → ℝ) (i : ℕ) :=
  if i < k+1 then r (i+1) + (if i < k then r 0 / x else min 0 (r 0 / x)) else 0

lemma row_step (xp : 0 < x) {y : ℕ → ℝ} (s : Strip x k D y)
    (r : ℕ → ℝ) (b : ℕ) (hb : b < D) :
    rowValue k (advance x k r) y (b+1) ≤ rowValue k r y b := by
  let t := r 0/x
  have e : t*(older y b k)+min 0 t * y (b+(k+1)) ≤ r 0*y b := by
    have a : t*(x*y b) = r 0*y b := by unfold t;field_simp;ring
    rw [←a]
    rcases s.2 b hb with h|h
    · rw [h]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (min_le_left _ _) (s.1 _).le)
    rw [h]
    unfold older
    rw [sum_range_succ,mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _) (s.1 _).le)
  have l : rowValue k (advance x k r) y (b+1) =
      (∑ i ∈ range (k+1), r (i+1)*y (b+(i+1))) +
      (t*older y b k+min 0 t * y (b+(k+1))) := by
    unfold rowValue
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [advance,lt_self_iff_false,if_false,zero_mul,add_zero,Nat.lt_succ_self,if_true]
    unfold older
    rw [mul_sum]
    have eq' : (∑ i ∈ range k, advance x k r i*y (b+1+i)) =
        ∑ i ∈ range k, (r (i+1)+t)*y (b+(i+1)) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp [advance,t,this,show i < k+1 by omega,show b+1+i = b+(i+1) by omega]
    unfold advance at eq'
    rw [eq',show b+1+k=b+(k+1) by omega]
    simp only [add_mul,sum_add_distrib,t]
    ring
  rw [l,rowValue]
  conv_rhs => rw [sum_range_succ',Nat.add_zero]
  exact add_le_add le_rfl e

def RowPass (x : ℝ) (k d : ℕ) (r : ℕ → ℝ) :=
  ∀ i, i < k+2 → 0 ≤ ((advance x k)^[d] r) i

theorem row_sound (xp : 0 < x) {y : ℕ → ℝ} (s : Strip x k D y)
    (d b : ℕ) (depth : b+d ≤ D) (r : ℕ → ℝ) (chk : RowPass x k d r) :
    0 ≤ rowValue k r y b := by
  induction d generalizing b r with
  | zero => exact sum_nonneg fun i hi => mul_nonneg (chk i (mem_range.mp hi)) (s.1 _).le
  | succ d ih =>
    refine le_trans (ih (b+1) (by omega) (advance x k r) ?_) (row_step xp s r b (by omega))
    unfold RowPass at *
    rw [Function.iterate_succ_apply] at chk
    exact chk

def headRow (m i : ℕ) : ℝ := if i < m then 1 else 0
def pinRow (j i : ℕ) : ℝ := if i = j then 1 else 0
def compareRow (R : ℝ) (r : ℕ → ℝ) (T : ℝ) (s : ℕ → ℝ) (i : ℕ) := R*r i - T*s i

lemma compare_sound (xp : 0 < x) {y : ℕ → ℝ} (s : Strip x k D y)
    {d b : ℕ} (depth : b+d ≤ D) {R T : ℝ} {r z : ℕ → ℝ}
    (chk : RowPass x k d (compareRow R r T z)) :
    T*rowValue k z y b ≤ R*rowValue k r y b := by
  have h := row_sound xp s d b depth _ chk
  simp only [rowValue,compareRow,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum] at h
  exact sub_nonneg.mp h

lemma head_value (y : ℕ → ℝ) {m : ℕ} (h : m ≤ k+2) :
    rowValue k (headRow m) y 1 = older y 0 m := by
  unfold rowValue headRow older
  simp only [ite_mul,one_mul,zero_mul,zero_add,← sum_filter]
  have a : (range (k+2)).filter (fun i => i < m) = range m := by
    ext i;simp;omega
  rw [a]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm]

lemma pin_value (y : ℕ → ℝ) {j : ℕ} (b : ℕ) (h : j < k+2) :
    rowValue k (pinRow j) y b = y (b+j) := by
  simp [rowValue,pinRow,ite_mul,h]

lemma older_pos {y : ℕ → ℝ} (yp : ∀ i, 0 < y i) {m : ℕ} (mp : 0 < m) :
    0 < older y 0 m :=
  sum_pos (fun _ _ => yp _) ⟨0,mem_range.mpr mp⟩

end SharpT.Frontier.Nine.Ordering.Support
