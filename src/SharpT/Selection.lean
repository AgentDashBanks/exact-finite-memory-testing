import SharpT.Entropy
/-! Local selection for arbitrary normalized path counts. Remove the forced
    initial segment, so the top n+2 is the first genuine choice. -/
noncomputable section
namespace SharpT
open Finset
structure Counts (n : ℕ) where
  s : ℕ → ℕ
  Z : ℕ → ℝ
  V : ℕ → ℝ
  steps : ∀ j, 0 < j → j ≤ n+2 → 1 ≤ s j ∧ s j ≤ j
  top : 2 ≤ s (n+2)
  zn : ∀ j, 0 ≤ Z j
  vn : ∀ j, 0 ≤ V j
  down : ∀ j, j ≤ n+1 →
    Z (j+1) = ∑ k ∈ range (j+1), if j+1 ≤ k + s (j+1) then Z k else 0
  up : ∀ i, i < n+2 →
    V i = ∑ j ∈ range (n+3), if i < j ∧ j ≤ i+s j then V j else 0
  base : V 0 * Z 0 = 1
  norm : V (n+2) * Z (n+2) = 1
  prob : ∀ i, i ≤ n+2 → V i * Z i ≤ 1

namespace Counts
variable {n : ℕ} (d : Counts n)
def p (i : ℕ) := d.V i * d.Z i
lemma pn (i : ℕ) : 0 ≤ d.p i := mul_nonneg (d.vn i) (d.zn i)

/-- The prefix injection inequality, from the actual incoming sums. -/
lemma prefix_bound (i : ℕ) (hi : i ≤ n) : d.V i ≤ 2*d.V (i+1) := by
  have h : d.V (i+1) = ∑ j ∈ range (n+3), if j=i+1 then d.V j else 0 := by
    rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  calc
    d.V i ≤ d.V (i+1) + d.V (i+1) := by
      conv => lhs; rw [d.up i (by omega)]
      conv => rhs; lhs; rw [h]
      conv => rhs; rhs; rw [d.up (i+1) (by omega)]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have := d.vn j
      split_ifs <;> first | omega | linarith
    _ = _ := by ring

lemma one (i : ℕ) (hi : i ≤ n+1) (h : d.s (i+1) = 1) :
    d.Z (i+1) = d.Z i := by
  rw [d.down i hi, sum_eq_single i, if_pos (by omega)]
  · intro b hb hne
    have := mem_range.mp hb
    exact if_neg (by omega)
  · simp

lemma two (i : ℕ) (hi : i ≤ n) (h : 2 ≤ d.s (i+2)) :
    d.Z (i+1) + d.Z i ≤ d.Z (i+2) := by
  rw [d.down (i+1) (by omega), sum_range_succ, sum_range_succ,
      if_pos (show i+2 ≤ i+d.s (i+2) by omega),
      if_pos (show i+2 ≤ i+1+d.s (i+2) by omega)]
  have h0 : 0 ≤ ∑ k ∈ range i, if i+2 ≤ k + d.s (i+2) then d.Z k else 0 := by
    exact sum_nonneg fun j _ => by split <;> simp [d.zn]
  linarith

lemma two_exact (i : ℕ) (hi : i ≤ n) (h : d.s (i+2) = 2) :
    d.Z (i+2) = d.Z (i+1) + d.Z i := by
  rw [d.down (i+1) (by omega), sum_range_succ, sum_range_succ,
      if_pos (show i+2 ≤ i+d.s (i+2) by omega),
      if_pos (show i+2 ≤ i+1+d.s (i+2) by omega)]
  have h0 : (∑ k ∈ range i, if i+2 ≤ k + d.s (i+2) then d.Z k else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    exact if_neg (by omega)
  linarith

lemma three (i : ℕ) (hi : i+1 = n) (h : 3 ≤ d.s (i+3)) :
    d.Z (i+2) + d.Z (i+1) + d.Z i ≤ d.Z (i+3) := by
  rw [d.down (i+2) (by omega), sum_range_succ, sum_range_succ, sum_range_succ,
      if_pos (show i+3 ≤ i+d.s (i+3) by omega),
      if_pos (show i+3 ≤ i+1+d.s (i+3) by omega),
      if_pos (show i+3 ≤ i+2+d.s (i+3) by omega)]
  have h0 : 0 ≤ ∑ k ∈ range i, if i+3 ≤ k + d.s (i+3) then d.Z k else 0 := by
    exact sum_nonneg fun j _ => by split <;> simp [d.zn]
  linarith

lemma top_prefix :
    d.V (n+1) = d.V (n+2) ∧ d.V n = 2*d.V (n+2) := by
  have ht := d.top
  have a : d.V (n+1) = d.V (n+2) := by
    rw [d.up (n+1) (by omega), sum_eq_single (n+2), if_pos (by omega)]
    · intro j hj hne
      have := mem_range.mp hj
      exact if_neg (by omega)
    · simp
  refine ⟨a, ?_⟩
  have hh := (d.steps (n+1) (by omega) (by omega)).1
  rw [d.up n (by omega), sum_range_succ, sum_range_succ,
      if_pos (by omega), if_pos (by omega)]
  have h0 : (∑ j ∈ range (n+1), if n < j ∧ j ≤ n + d.s j then d.V j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    exact if_neg (by omega)
  linarith

/-- A two-step option puts at least 1/2 and 1/4 of the preceding
    visit probabilities into the current one. -/
lemma double_mass (i : ℕ) (hi : i+2 < n+2) (h : 2 ≤ d.s (i+2)) :
    2*d.p (i+1) + d.p i ≤ 4*d.p (i+2) := by
  have a := d.prefix_bound i (by omega)
  have b := d.prefix_bound (i+1) (by omega)
  have ab : d.V i ≤ 4*d.V (i+2) := by linarith
  unfold p
  linarith [mul_le_mul_of_nonneg_right b (d.zn (i+1)),
    mul_le_mul_of_nonneg_right ab (d.zn i),
    mul_le_mul_of_nonneg_left (d.two i (by omega) h) (d.vn (i+2))]

lemma triple_mass (i : ℕ) (hi : i+1 = n) (h : 3 ≤ d.s (i+3)) :
    2*d.p (i+1) + d.p i ≤ 4*(1-d.p (i+2)) := by
  have a := d.prefix_bound i (by omega)
  have b := d.top_prefix
  have t := d.norm
  subst n
  have ab : d.V i ≤ 4*d.V (i+3) := by linarith [b.2]
  unfold p
  rw [b.1,b.2]
  linarith [mul_le_mul_of_nonneg_right ab (d.zn i),
    mul_le_mul_of_nonneg_left (d.three i rfl h) (d.vn (i+3))]

def Paid (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ u ∧ 0 ≤ b ∧ b ≤ u ∧ a+b ≤ 1 ∧
  ent a + ent b + ent (1-a-b) ≤ C*(a+b)

lemma pay {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ u) (hb : 0 ≤ b) (hb' : b ≤ u)
    (h : 1-2*a ≤ b) : Paid a b := by
  have hs : a+b ≤ 1 := by unfold u at *; linarith [r_bounds.1]
  exact ⟨ha,ha',hb,hb',hs,ternary ha hb hs ha' h⟩

/-- The step constraints in the last two alternatives certify disjointness:
    unit step forces a visit just below, or a binary top forbids both skips. -/
theorem select :
    (∃ i, 0 < i ∧ i < n+2 ∧
      ent (d.p i) + ent (1-d.p i) ≤ C * min (d.p i) (1-d.p i)) ∨
    (∃ i, i+2 < n+2 ∧ d.s (i+2) = 1 ∧ Paid (d.p (i+2)) (1-d.p (i+1))) ∨
    (0 < n ∧ d.s (n+2) = 2 ∧ Paid (1-d.p (n+1)) (1-d.p n)) := by
  classical
  have base : d.p 0 = 1 := d.base
  have top : d.p (n+2) = 1 := d.norm
  by_cases bal : ∃ i, i ≤ n+2 ∧ u ≤ d.p i ∧ d.p i ≤ r
  · obtain ⟨i, hi, x, y⟩ := bal
    have hz : i ≠ 0 := by intro e; rw [e,base] at y; linarith [r_bounds.2]
    have ht : i ≠ n+2 := by intro e; rw [e,top] at y; linarith [r_bounds.2]
    exact Or.inl ⟨i,by omega,by omega,binary_min x y⟩
  right
  have high (i : ℕ) (hi : i ≤ n+2) (h : ¬ d.p i < u) : r < d.p i :=
    lt_of_not_ge fun y => bal ⟨i,hi,le_of_not_gt h,y⟩
  by_cases low : ∃ i, i < n+2 ∧ d.p i < u
  · left
    have h := Nat.find_spec low
    have prev (j : ℕ) (hj : j < Nat.find low) : r < d.p j :=
      high j (by omega) fun h' => Nat.find_min low hj ⟨by omega,h'⟩
    generalize Nat.find low = k at h prev
    obtain ⟨hk,hk'⟩ := h
    unfold u at hk'
    match k with
    | 0 => linarith [r_bounds.1]
    | 1 =>
      have step : d.s 1 = 1 := by have := d.steps 1 (by omega) (by omega); omega
      have z := d.one 0 (by omega) step
      unfold p at hk' base
      rw [z] at hk'
      linarith [mul_le_mul_of_nonneg_right (d.prefix_bound 0 (by omega)) (d.zn 0), r_bounds.1]
    | i+2 =>
      have a := prev i (by omega)
      have b := prev (i+1) (by omega)
      have bound : 4*(1-r) < 3*r := by nlinarith [r_sq, r_bounds.1]
      have step : d.s (i+2) = 1 := by
        have := d.steps (i+2) (by omega) (by omega)
        by_contra hne
        linarith [d.double_mass i hk (by omega)]
      refine ⟨i,hk,step,pay (d.pn _) hk'.le (sub_nonneg.mpr (d.prob _ (by omega)))
        (by unfold u; linarith) ?_⟩
      unfold p
      rw [d.one (i+1) (by omega) step]
      linarith [mul_le_mul_of_nonneg_right (d.prefix_bound (i+1) (by omega)) (d.zn (i+1))]
  right
  have allhigh (i : ℕ) (hi : i < n+2) := high i hi.le fun h => low ⟨i,hi,h⟩
  have a := allhigh (n+1) (by omega)
  have b := allhigh n (by omega)
  have t : d.s (n+2) = 2 := by
    have ht := d.top
    have hs := (d.steps (n+2) (by omega) (by omega)).2
    by_contra hne
    obtain ⟨i,hi⟩ : ∃ i, i+1 = n := ⟨n-1,by omega⟩
    have hm := d.triple_mass i hi (by rw [show i+3=n+2 by omega]; omega)
    rw [show i+2=n+1 by omega, hi] at hm
    have bound : 4*(1-r) < 3*r := by nlinarith [r_sq,r_bounds.1]
    linarith [allhigh i (by omega)]
  have eq : d.p n = 2*(1-d.p (n+1)) := by
    unfold p
    rw [d.top_prefix.1,d.top_prefix.2]
    have e := d.norm
    rw [d.two_exact n le_rfl t] at e
    linarith
  have nz : 0 < n := by
    by_contra h
    have e : n = 0 := by omega
    have f : d.p n = 1 := (congrArg d.p e).trans base
    linarith [r_bounds.1]
  exact ⟨nz,t,pay (sub_nonneg.mpr (d.prob _ (by omega))) (by unfold u; linarith)
    (sub_nonneg.mpr (d.prob _ (by omega))) (by unfold u; linarith) (by linarith)⟩
end Counts
end SharpT
