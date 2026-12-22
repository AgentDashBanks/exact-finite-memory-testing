import SharpT.Ergodic
/-! A sufficient condition on each state for an upper bound on the actual
worst-start Cesàro error. No assumption on communicating classes. -/
noncomputable section
namespace SharpT.Graph
open Real Finset Filter Topology
variable {G : Graph} {p : ℝ}

theorem drift_bound (hp : 0 < p) (hp1 : p < 1) (hn : G.V.Nonempty)
    (g : ℕ → Bool) (v : Bool → ℕ → ℝ) (K : ℝ)
    (dr : ∀ θ y, y ∈ G.V →
      (if g y = θ then (0:ℝ) else 1) +
        (∑ c : Bool, Pin p θ c * v θ (G.lbl c y)) - v θ y ≤ K) :
    G.ED p g ≤ K := by
  apply csSup_le
  · obtain ⟨x,hx⟩ := hn
    exact ⟨_,true,x,hx,rfl⟩
  rintro e ⟨θ,s,hs,rfl⟩
  let defect := fun (T x : ℕ) =>
    (G.dist p θ s (T+1) x - G.dist p θ s 1 x) / (T:ℝ)
  have lim (x : ℕ) : Tendsto (fun T => defect T x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_div_atTop_nhds_zero_nat (-2))
      (tendsto_const_div_atTop_nhds_zero_nat 2)
    · intro T
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
      linarith [dist_nonneg hp hp1 (θ := θ) (s0 := s) (G := G) (T+1) x,
        dist_le_one hp hp1 hs (θ := θ) 1 x]
    · intro T
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
      linarith [dist_nonneg hp hp1 (θ := θ) (s0 := s) (G := G) 1 x,
        dist_le_one hp hp1 hs (θ := θ) (T+1) x]
  have lim' : Tendsto (fun T => ∑ x ∈ G.V, defect T x * v θ x) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum (f := fun x T => defect T x * v θ x)
      G.V (fun x _ => (lim x).mul_const (v θ x)))
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le
  · exact (isBoundedUnder_of ⟨0, fun T => (errT_bounds hp hp1 hs g T).1⟩).isCoboundedUnder_le
  filter_upwards [eventually_gt_atTop 0, lim'.eventually (lt_mem_nhds (neg_neg_of_pos hε))] with T ht he
  let m := G.mu p θ s T
  have rearr :
      (∑ x ∈ G.V, defect T x * v θ x) =
        (∑ y ∈ G.V, m y * (∑ c : Bool, Pin p θ c * v θ (G.lbl c y))) -
         ∑ x ∈ G.V, m x * v θ x := by
    unfold defect
    simp_rw [← mu_defect hp hp1 hs, sub_mul, sum_sub_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [sum_comm, Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    rw [sum_eq_single_of_mem (G.lbl c y) (lbl_mem hy)]
    · simp [m, mul_assoc]
    intro x _ hne
    simp [Ne.symm hne]
  have h : G.errT p g θ s T + ∑ x ∈ G.V, defect T x * v θ x ≤ K := by
    rw [errT_eq hp hp1 hs,rearr, ← add_sub_assoc, ← sum_add_distrib, ← sum_sub_distrib]
    calc
      _ ≤ ∑ y ∈ G.V, m y * K := by
        apply sum_le_sum
        intro y hy
        have hh := mul_le_mul_of_nonneg_left (dr θ y hy)
          (show 0 ≤ m y from mu_nonneg hp hp1 T y)
        change (if g y = θ then (0:ℝ) else m y) + _ - _ ≤ _
        split_ifs at * <;> linarith
      _ = K := by rw [← sum_mul,show ∑ y ∈ G.V, m y = 1 from mu_sum hp hp1 hs ht, one_mul]
  change -ε < ∑ x ∈ G.V, defect T x * v θ x at he
  linarith

end SharpT.Graph
