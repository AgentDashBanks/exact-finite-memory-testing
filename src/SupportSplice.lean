import SupportReduction
import SupportCrossing
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade
set_option maxHeartbeats 2000000

def window (A : ℕ → ℝ) (i w : ℕ) := ∑ j ∈ Ico (i-w) i, A j

/-- Splice the reference through m and thereafter use the capped original.
    The history uses h extra positions, so all indices are natural numbers. -/
structure Splice (s : Word) (x : ℝ) (Y A : ℕ → ℝ) (h m n : ℕ) : Prop where
  prefixEq : ∀ t, t ≤ h+m → A t = Y t
  positive : ∀ t, t ≤ h+n → 0 < A t
  law : ∀ t, h+m < t → t ≤ h+n →
    x*A t = window A t (min h (s (t-h)))

variable {x : ℝ} {Y A B : ℕ → ℝ} {s : Word} {m n h : ℕ}

theorem splice_exists (xp : 0 < x) (live : Live s n) (yp : ∀ t, 0 < Y t) (hp : 0 < h)
    (m : ℕ) : ∃ A, Splice s x Y A h m n := by
  induction n with
  | zero =>
    exact ⟨Y,fun _ _ => rfl,fun t _ => yp t,fun t ht ht' => by omega⟩
  | succ n ih =>
    by_cases late : n+1 ≤ m
    · exact ⟨Y,fun _ _ => rfl,fun t _ => yp t,fun t ht ht' => by omega⟩
    obtain ⟨C,hC⟩ := ih (fun j p q => live j p (by omega))
    let N := h+(n+1)
    let D := fun t => if t = N then window C N (min h (s (N-h))) / x else C t
    have org (t) (ht : t < N) : D t = C t := if_neg ht.ne
    have sumEq (t w) (ht : t ≤ N) : window D t w = window C t w :=
      sum_congr rfl fun j hj => org _ ((mem_Ico.mp hj).2.trans_le ht)
    refine ⟨D,?_,?_,?_⟩
    · intro t ht
      exact (org t (by unfold N;omega)).trans (hC.prefixEq t ht)
    · intro t ht
      rcases (show t ≤ N from ht).eq_or_lt with e|e
      · rw [e]
        dsimp only [D]
        rw [if_pos rfl]
        apply div_pos _ xp
        have width : 0 < min h (s (N-h)) := lt_min hp (live _ (by unfold N;omega) (by unfold N;omega))
        have np : 0 < N := by unfold N;omega
        apply sum_pos
        · intro j hj
          have l := (mem_Ico.mp hj).2
          exact hC.positive _ (by unfold N at l;omega)
        · exact ⟨N-1,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      · rw [org _ e]
        apply hC.positive
        unfold N at e
        omega
    · intro t l r
      rw [sumEq _ _ r]
      rcases (show t ≤ N from r).eq_or_lt with e|e
      · rw [e]
        dsimp only [D]
        rw [if_pos rfl,mul_div_cancel₀ _ xp.ne']
      · rw [org _ e]
        exact hC.law t l (by unfold N at e;omega)

lemma norm_step (xp : 0 < x) (t : ℕ) (tp : 0 < t) :
    x*(Z s x t / x^t) = window (fun j => Z s x j / x^j) t (s t) := by
  rw [recur _ tp]
  unfold part window
  rw [sum_div,mul_sum]
  have id : Ico (t-s t) t = (range t).filter (fun j => 0 ≤ j ∧ t ≤ j+s t) := by
    ext j
    simp only [mem_Ico,mem_filter,mem_range]; omega
  rw [id,sum_filter]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  split
  · have r : x^t = x*x^(t-1-j)*x^j := by
      rw [←pow_succ',←pow_add,show t-1-j+1+j=t by omega]
    rw [r]
    field_simp
    ring
  · simp

lemma shift_window (C : ℕ → ℝ) (h t w : ℕ) (hw : w ≤ t) :
    window C (h+t) w = window (fun j => C (h+j)) t w := by
  unfold window
  rw [sum_Ico_add C,show t-w+h=h+t-w by omega,add_comm t h]

lemma window_mono (A : ℕ → ℝ) (i u v : ℕ) (uv : u ≤ v)
    (pos : ∀ j, j < i → 0 ≤ A j) : window A i u ≤ window A i v :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (by omega))
    (fun j hj _ => pos j (mem_Ico.mp hj).2)

theorem Splice.initial (c : Splice s x Y A h 0 n) (xp : 0 < x) (hs : Lad s)
    (init : Y h = 1) : A (h+n) ≤ Z s x n / x^n := by
  suffices ∀ t, t ≤ n → A (h+t) ≤ Z s x t / x^t from this n le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro bound
    rcases Nat.eq_zero_or_pos t with z|tp
    · rw [z,c.prefixEq _ le_rfl,Nat.add_zero,init,Z0,pow_zero,div_one]
    apply le_of_mul_le_mul_left _ xp
    rw [c.law (h+t) (by omega) (by omega),Nat.add_sub_cancel_left,norm_step xp _ tp,
      shift_window A h t _ (le_trans (min_le_right _ _) (hs t))]
    apply le_trans (window_mono _ _ _ _ (min_le_right h (s t))
      (fun j hj => (c.positive _ (by omega)).le))
    unfold window
    apply sum_le_sum
    intro j hj
    have v := (mem_Ico.mp hj).2
    exact ih _ v (by omega)

end SharpT.Frontier.Nine.Ordering.Support
