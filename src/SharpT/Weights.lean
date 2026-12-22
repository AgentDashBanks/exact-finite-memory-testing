import SharpT.Entropy
/-! Transfer from uniform counting to arbitrary common tilt, with no
    independence assumption on which sets of B sites are admissible. -/
noncomputable section
namespace SharpT
open Real Finset

lemma support {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    x * log z + x - z ≤ x * log x := by
  have h := tangent hx hz
  unfold ent at h
  linarith

lemma mix {x y a b t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x * log x ≤ a) (hb : y * log y ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (t*x+(1-t)*y) * log (t*x+(1-t)*y) ≤ t*a+(1-t)*b := by
  have ht0 := sub_nonneg.mpr ht'
  let z := t*x+(1-t)*y
  have hn : 0 ≤ z := add_nonneg (mul_nonneg ht hx) (mul_nonneg ht0 hy)
  rcases hn.eq_or_lt with e | hp
  · have A : 0 ≤ t*a := by
      have q : t*x = 0 := by unfold z at e; linarith [mul_nonneg ht0 hy, mul_nonneg ht hx]
      have hh := mul_le_mul_of_nonneg_left ha ht
      rwa [← mul_assoc, q, zero_mul] at hh
    have B : 0 ≤ (1-t)*b := by
      have q : (1-t)*y = 0 := by unfold z at e; linarith [mul_nonneg ht0 hy, mul_nonneg ht hx]
      have hh := mul_le_mul_of_nonneg_left hb ht0
      rwa [← mul_assoc, q, zero_mul] at hh
    change z * log z ≤ _
    rw [← e,zero_mul]
    exact add_nonneg A B
  · have A := mul_le_mul_of_nonneg_left ((support hx hp).trans ha) ht
    have B := mul_le_mul_of_nonneg_left ((support hy hp).trans hb) ht0
    unfold z at A B
    linarith

variable {α : Type} [DecidableEq α]
/-- The paths are represented by their B positions. Positions in R are
    pinned to A. Only the sites in S have been tilted so far. -/
def total (F : Finset (Finset α)) (S R : Finset α) (w : ℝ) (f : Finset α → ℝ) :=
  ∑ b ∈ F, if Disjoint R b then (∏ i ∈ S, if i ∈ b then w else 1) * f b else 0

lemma total_nonneg (F : Finset (Finset α)) (S R : Finset α) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ total F S R w (fun _ => 1) := by
  apply sum_nonneg
  intro b _
  split
  · rw [mul_one]
    exact prod_nonneg fun i _ => by split <;> linarith
  · exact le_rfl

lemma total_insert (F : Finset (Finset α)) (S R : Finset α) (w : ℝ)
    (f : Finset α → ℝ) (i : α) (hi : i ∉ S) :
    total F (insert i S) R w f =
      w * total F S R w f + (1-w) * total F S (insert i R) w f := by
  unfold total
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hd : Disjoint (insert i R) b ↔ i ∉ b ∧ Disjoint R b := disjoint_insert_left
  by_cases h : Disjoint R b <;> by_cases e : i ∈ b <;>
    simp only [hd, h, e, prod_insert hi, if_true, if_false, not_true_eq_false,
      not_false_eq_true, and_true, and_false, true_and, false_and] <;> ring

def Uniform (F : Finset (Finset α)) :=
  ∀ R : Finset α, let A := F.filter (fun b => Disjoint R b)
    (A.card : ℝ) * log A.card ≤ C * ∑ b ∈ A, (b.card : ℝ)

lemma interpolate {F : Finset (Finset α)} (hf : Uniform F)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (S R : Finset α) :
    let z := total F S R w (fun _ => 1)
    z * log z ≤ C * total F S R w (fun b => b.card) := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    have h := hf R
    dsimp only at h ⊢
    have q : total F ∅ R w (fun _ => 1) =
        ((F.filter (fun b => Disjoint R b)).card : ℝ) := by
      unfold total
      simp only [prod_empty, mul_one, ← sum_filter, sum_const, nsmul_eq_mul]
    have e : total F ∅ R w (fun b => b.card) =
        ∑ b ∈ F.filter (fun b => Disjoint R b), (b.card : ℝ) := by
      simp [total,sum_filter]
    rw [q,e]
    exact h
  | @insert i S hi ih =>
    dsimp only
    rw [total_insert F S R w _ i hi, total_insert F S R w _ i hi]
    have hh := mix (total_nonneg F S R hw) (total_nonneg F S (insert i R) hw)
      (ih R) (ih (insert i R)) hw hw'
    linarith

lemma total_all (F : Finset (Finset α)) (S : Finset α)
    (hs : ∀ b ∈ F, b ⊆ S) (w : ℝ) (f : Finset α → ℝ) :
    total F S ∅ w f = ∑ b ∈ F, w^b.card * f b := by
  apply sum_congr rfl
  intro b hb
  have h : S.filter (fun i => i ∈ b) = b := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs b hb h,h⟩⟩
  simp only [disjoint_empty_left, if_true, ← prod_filter, h, prod_const]

/-- The full finite-family weighting theorem. -/
theorem weight {F : Finset (Finset α)} (hf : Uniform F)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    let P := ∑ b ∈ F, w^b.card
    P * log P ≤ C * ∑ b ∈ F, w^b.card * b.card := by
  let S := F.biUnion id
  have h : ∀ b ∈ F, b ⊆ S := fun b hb i hi => mem_biUnion.mpr ⟨b,hb,hi⟩
  have k := interpolate hf hw hw' S ∅
  dsimp only at k ⊢
  simpa only [total_all F S h, mul_one] using k

end SharpT
