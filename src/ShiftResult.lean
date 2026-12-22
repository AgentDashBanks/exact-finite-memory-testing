import ShiftWeight
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
def Ratios (k : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ k → ∃ v, good k j (5*k) v = true

lemma prolong {r : ℕ → ℝ} (p : 0 < x) (pass : RowPass x k b r) (h : b ≤ d) :
    RowPass x k d r := by
  induction d, h using Nat.le_induction with
  | base => exact pass
  | succ d _ ih =>
    intro i hi
    rw [Function.iterate_succ_apply',advance]
    split
    · rename_i u
      apply add_nonneg (ih (i+1) (by omega))
      have z := div_nonneg (ih 0 (by omega)) p.le
      split
      · exact z
      exact le_min le_rfl z
    exact le_rfl

theorem weights (hk : 4 ≤ k) (kh : k ≤ 59) (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (r : Ratios k) (hd : 5*k ≤ d) : WeightRows x k d (safeWeight k x) := by
  have xp := (Nat.cast_pos.mpr (by omega : 0 < k) : (0:ℝ)<k).trans_le l
  intro i
  by_cases h : i.val < k
  · obtain ⟨w,a⟩ := r (i.val+1) (by omega) h
    exact Or.inr ⟨factor k,prolong xp (sound hk kh h l u a) hd,
      fun m hm => safe_local hk l u i h m hm⟩
  exact Or.inl (by simp [safeWeight,h])

def Remaining (x : ℝ) (k : ℕ) : Prop :=
  (∃ d, CostRows x k d) ∧
  ((11 ≤ k ∧ coeffTest x k (safeWeight k x)) ∨
    PositiveOn 0 1 (marginPoly x k (safeWeight k x)))

lemma cost_deeper {m n : ℕ} (p : 0 < x) (a : CostRows x k m) (h : m ≤ n) :
    CostRows x k n := by
  obtain ⟨s,f,T,t,w,q⟩ := a
  refine ⟨s,?_,T,t,prolong p w h,q⟩
  intro j jp jh
  obtain ⟨u,r,z⟩ := f j jp jh
  exact ⟨u,prolong p r h,z⟩

theorem sufficient (hk : 4 ≤ k) (kh : k ≤ 59) (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (r : Ratios k) (rest : Remaining x k) : FiniteTests x k := by
  have xp := (Nat.cast_pos.mpr (by omega : 0 < k) : (0:ℝ)<k).trans_le l
  obtain ⟨⟨m,c⟩,f⟩ := rest
  exact ⟨max (5*k) m,safeWeight k x,(signs hk xp).1,(signs hk xp).2,
    cost_deeper xp c (le_max_right _ _), weights hk kh l u r (le_max_left _ _), f⟩

end SharpT.Frontier.Nine.Ordering.Support.Shift
