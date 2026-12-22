import ShiftStep
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
def factor (k : ℕ) := 1 + 4.2/(k:ℝ)
def weightRow (k j : ℕ) := compareRow (factor k) (pinRow j) 1 (pinRow 0)

lemma initial (hk : 0 < k) (hj : j ≤ k) (e : S v 0 = base) :
    Encloses k j v 0 (weightRow k j) := by
  have z : (Z k:ℝ) = (Q k:ℝ)*factor k := by
    unfold Z Q unit factor
    have kp : (0:ℝ) < k := by positivity
    push_cast
    field_simp
    ring
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [est,subtr,plus,e,zero_add,if_pos hi,Nat.cast_add,weightRow,compareRow,pinRow]
    split_ifs <;> push_cast <;> linarith only [z]
  simp [weightRow,compareRow,pinRow,show k+1 ≠ j by omega]

lemma sound (hk : 4 ≤ k) (kh : k ≤ 59) (hj : j ≤ k)
    (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (ok : good k j (5*k) v = true) :
    RowPass x k (5*k) (weightRow k j) := by
  have kp : 0 < k := by omega
  have xp : 0 < x := (Nat.cast_pos.mpr kp).trans_le l
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  have loop (n : ℕ) (hn : n ≤ 5*k) :
      Encloses k j v n ((advance x k)^[n] (weightRow k j)) := by
    induction n with
    | zero => exact initial kp hj ok.1.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply propagate l u xp hj _ (ih (by omega))
      have p := scan_sound (i:=0) (d:=9) ok.1.2 (Nat.zero_le n)
        (show n < 0+2^9 by omega)
      simpa only [if_pos (show n < 5*k by omega)] using p
  have s := loop (5*k) le_rfl
  intro i hi
  by_cases e : i ≤ k
  · have p := scan_sound (i:=0) (d:=6) ok.2 (Nat.zero_le i)
      (show i < 0+2^6 by omega)
    simp only [if_pos e,doneAt,decide_eq_true_eq] at p
    have q : 0 ≤ est k j v (5*k) i := sub_nonneg.mpr (Nat.cast_le.mpr p)
    have pos : (0:ℝ) < Q k := by unfold Q unit;positivity
    exact nonneg_of_mul_nonneg_right (q.trans (s.1 i e)) pos
  rw [show i=k+1 by omega]
  exact s.2

end SharpT.Frontier.Nine.Ordering.Support.Shift
