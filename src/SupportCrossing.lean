import SupportProjection
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real
set_option maxHeartbeats 1800000

/-- A common tail of x-normalized window sums. Index 0 may be the
    beginning of the supplied history, before the first active letter. -/
structure Suffix (A B : ℕ → ℝ) (x : ℝ) (i L n : ℕ) where
  xp : 0 < x
  ap : ∀ t, t ≤ n → 0 < A t
  bp : ∀ t, t ≤ n → 0 < B t
  before : ∀ t, i-L ≤ t → t < i → A t = B t
  left : ℕ → ℕ
  cap : ∀ t, i < t → t ≤ n → i-L ≤ left t
  a : ∀ t, i < t → t ≤ n → x*A t = ∑ j ∈ Ico (left t) t, A j
  b : ∀ t, i < t → t ≤ n → x*B t = ∑ j ∈ Ico (left t) t, B j

variable {A B : ℕ → ℝ} {x : ℝ} {i L n : ℕ}

theorem Suffix.propagate (s : Suffix A B x i L n) (r : ℝ)
    (start : r*B i ≤ A i)
    (crossing : ∀ m, i-L ≤ m → m ≤ i →
      (∑ j ∈ Ico m i, (r*B j - A j)) ≤ A i-r*B i) :
    ∀ t, i ≤ t → t ≤ n → r*B t ≤ A t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro lo hi
    rcases lo.eq_or_lt with e|e
    · rwa [←e]
    apply le_of_mul_le_mul_left _ s.xp
    rw [mul_left_comm x r, s.b t e hi,s.a t e hi,mul_sum]
    apply sub_nonpos.mp
    rw [←sum_sub_distrib]
    by_cases h : s.left t ≤ i
    · rw [←sum_Ico_consecutive _ h e.le]
      have split : (∑ j ∈ Ico i t, (r*B j-A j)) ≤ r*B i-A i := by
        rw [←sum_Ico_consecutive _ (Nat.le_succ i) e, sum_Ico_succ_top (le_refl i)]
        simp only [Ico_self,sum_empty,zero_add]
        apply add_le_of_nonpos_right
        apply sum_nonpos
        intro j hj
        obtain ⟨a,b⟩ := mem_Ico.mp hj
        exact sub_nonpos.mpr (ih j b (by omega) (by omega))
      linarith only [split,crossing (s.left t) (s.cap t e hi) h]
    · apply sum_nonpos
      intro j hj
      obtain ⟨a,b⟩ := mem_Ico.mp hj
      exact sub_nonpos.mpr (ih j b (by omega) (by omega))

/-- Shortening has its worst possible relative cost at the changed site. -/
theorem Suffix.short (s : Suffix A B x i L n) (hn : i ≤ n)
    (small : A i ≤ B i) :
    -log (B i/A i) ≤ log (A n) - log (B n) := by
  have p := s.ap i hn
  have q := s.bp i hn
  have first : A i/B i*B i = A i := div_mul_cancel₀ _ q.ne'
  have g : A i/B i*B n ≤ A n := by
    apply s.propagate _ first.le _ n hn le_rfl
    intro m ml mi
    rw [first,sub_self]
    apply sum_nonpos
    intro j hj
    obtain ⟨l,h⟩ := mem_Ico.mp hj
    rw [s.before _ (ml.trans l) h]
    exact sub_nonpos.mpr (mul_le_of_le_one_left (s.bp j (by omega)).le
      ((div_le_one q).mpr small))
  rw [←log_inv,inv_div,←log_div (s.ap n le_rfl).ne' (s.bp n le_rfl).ne']
  exact log_le_log (div_pos p q) ((le_div_iff₀ (s.bp n le_rfl)).mpr g)

/-- Lengthening retains a guaranteed gain, even if later windows skip
    the changed letter. Only the last L common values can be skipped to. -/
theorem Suffix.long (s : Suffix A B x i L n) (hn : i ≤ n)
    {X Y : ℝ} (hp : 0 < X) (yp : 0 ≤ Y)
    (atA : A i = (X+Y)/x) (atB : B i = X/x)
    (total : ∑ j ∈ Ico (i-L) i, B j = X) :
    log (1+(1/(1+x))*Y/X) ≤ log (A n)-log (B n) := by
  let r := 1+(1/(1+x))*Y/X
  have xp := s.xp
  have h : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have first : (r-1)*X = A i - r*B i := by
    rw [atA,atB]; unfold r
    field_simp
    ring
  have start : r*B i ≤ A i :=
    sub_nonneg.mp (first ▸ mul_nonneg (sub_nonneg.mpr h) hp.le : 0 ≤ A i-r*B i)
  have g : r*B n ≤ A n := by
    apply s.propagate _ start _ n hn le_rfl
    intro m ml mi
    have l : (∑ j ∈ Ico m i, B j) ≤ X := by
      rw [←total]
      apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left ml)
      intro j hj _
      exact (s.bp j ((mem_Ico.mp hj).2.le.trans hn)).le
    apply le_trans _ ((mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h)).trans first.le)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨a,b⟩ := mem_Ico.mp hj
    rw [s.before j (ml.trans a) b,sub_mul,one_mul]
  rw [←log_div (s.ap n le_rfl).ne' (s.bp n le_rfl).ne']
  exact log_le_log (zero_lt_one.trans_le h) ((le_div_iff₀ (s.bp n le_rfl)).mpr g)
end SharpT.Frontier.Nine.Ordering.Support
