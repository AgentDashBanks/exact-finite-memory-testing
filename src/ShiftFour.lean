import ShiftCost
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}
lemma pass_mono {r s : ℕ → ℝ} (xp : 0 < x) (a : RowPass x k d r) (h : ∀ i, r i ≤ s i) :
    RowPass x k d s := by
  have u : ∀ i, ((advance x k)^[d] r) i ≤ ((advance x k)^[d] s) i := by
    clear a
    induction d with
    | zero => exact h
    | succ d ih =>
      intro i
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',advance,advance]
      split
      · apply add_le_add (ih _)
        have z := div_le_div_of_nonneg_right (ih 0) xp.le
        split
        · exact z
        exact min_le_min le_rfl z
      exact le_rfl
  exact fun i hi => (a i hi).trans (u i)

def Short (x : ℝ) (k d m j : ℕ) : Prop :=
  ∃ R h : ℝ, 0 < R ∧ 0 ≤ h ∧ R ≤ 1+h+h^2/2+h^3/6 ∧
    chargeHi k x*h ≤ (1+x)^j-1.01 ∧ RowPass x k d (compareRow R (headRow m) 1 (headRow k))

lemma enlarge {m n i j : ℕ} (xp : 0 < x) (a : Short x k d m i) (mn : m ≤ n) (ij : i ≤ j) :
    Short x k d n j := by
  obtain ⟨R,h,rp,hn,z,t,w⟩ := a
  refine ⟨R,h,rp,hn,z,t.trans (sub_le_sub (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) ij) le_rfl),pass_mono xp w ?_⟩
  intro l
  unfold compareRow
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_left _ rp.le
  unfold headRow
  split_ifs <;> first | exact le_rfl | norm_num <;> omega

def Four (x : ℝ) (k d : ℕ) : Prop :=
  Short x k d (k-1) 1 ∧ Short x k d (k-2) 2 ∧ Short x k d 1 3 ∧
  ∃ T : ℝ, 0 ≤ T ∧ 1.03*(1+1/(1+x)*T) ≤ chargeLo k x*T ∧
    RowPass x k d (compareRow 1 (pinRow (k+1)) T (headRow (k+1)))

theorem four_costs (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (test : Four x k d) : CostRows x k d := by
  have xp : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) lo
  obtain ⟨a,b,c,w⟩ := test
  apply fees hk lo
  refine ⟨?_,w⟩
  intro m mp mk
  change Short x k d m (k-m)
  by_cases h : m = k-1
  · exact enlarge xp a (by omega) (by omega)
  by_cases h' : m = k-2
  · exact enlarge xp b (by omega) (by omega)
  exact enlarge xp c (by omega) (by omega)

end SharpT.Frontier.Nine.Ordering.Support.Shift
