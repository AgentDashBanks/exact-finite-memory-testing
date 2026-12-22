import Frontier.Quarter
noncomputable section
namespace SharpT.Frontier.Nine.AnyWindow
open Real Grade Filter Topology Finset
variable {x v p t : ℝ} {k : ℕ}

def total (v t : ℝ) (k : ℕ) := ∑ i ∈ range k, (v/t)^i
lemma inc (hv : 0 < v) (ht : 0 < t) {j : ℕ} (h : j ≤ k) :
    total v t j ≤ total v t k :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intro i _ _; positivity)
lemma dec (hv : 0 < v) {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (k : ℕ) :
    total v b k ≤ total v a k :=
  sum_le_sum (fun _ _ => pow_le_pow_left₀ (div_nonneg hv.le (ha.le.trans h))
    (div_le_div_of_nonneg_left hv.le ha h) _)
lemma existsRoot (hv : 0 < v) (hk : 0 < k) : ∃ t, 1 ≤ t ∧ total v t k = t := by
  have h : 1 ≤ total v 1 k := by simpa [total] using inc hv one_pos (show 1 ≤ k from hk)
  have c : ContinuousOn (fun t => total v t k - t) (Set.Icc 1 (total v 1 k)) := by
    intro t ht
    have p := one_pos.trans_le ht.1
    unfold total
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  obtain ⟨t,u,e⟩ := intermediate_value_Icc' h c
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨sub_nonpos.mpr (dec hv one_pos h k),sub_nonneg.mpr h⟩)
  exact ⟨t,u.1,sub_eq_zero.mp e⟩
def L (v : ℝ) (k : ℕ) := if h : 0 < v ∧ 0 < k then (existsRoot h.1 h.2).choose else 1
lemma specL (hv : 0 < v) (hk : 0 < k) : 1 ≤ L v k ∧ total v (L v k) k = L v k := by
  rw [L,dif_pos (And.intro hv hk)]
  exact (existsRoot hv hk).choose_spec
lemma lp (hv : 0 < v) (hk : 0 < k) : 0 < L v k := one_pos.trans_le (specL hv hk).1
lemma grow (hv : 0 < v) (hk : 0 < k) : L v k < L v (k+1) := by
  by_contra! h
  have e := dec hv (lp hv (Nat.succ_pos k)) h k
  rw [(specL hv hk).2] at e
  have u := (specL hv (Nat.succ_pos k)).2
  unfold total at u e
  rw [sum_range_succ] at u
  have := lp hv (Nat.succ_pos k)
  linarith [show 0 < (v/L v (k+1))^k by positivity]
lemma bracketL (hx : 0 < x) (hk : 0 < k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    L x k ≤ x ∧ x ≤ L x (k+1) := by
  have d (n : ℕ) : total x x n = n := by simp [total,div_self hx.ne']
  constructor
  · by_contra! h
    linarith [(specL hx hk).2,dec hx hx h.le k,d k]
  by_contra! h
  have e := dec hx (lp hx (Nat.succ_pos k)) h.le (k+1)
  rw [d,(specL hx (Nat.succ_pos k)).2] at e
  push_cast at e; linarith

lemma split_total (v t : ℝ) (j : ℕ) : total v t (j+1) = 1+v/t*total v t j := by
  unfold total
  rw [sum_range_succ',mul_sum]
  simp [pow_succ',add_comm]

lemma bounds (hk : 0 < k) (hv : 0 < v) (n : ℕ) :
    L v k ^ n ≤ L v k ^ k * Z (steps k) v n ∧ Z (steps k) v n ≤ L v k ^ n := by
  have ht := lp hv hk
  have ht1 := (specL hv hk).1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp only [pow_zero,Z0,mul_one]
      exact ⟨one_le_pow₀ ht1,le_rfl⟩
    | succ n =>
      have parts (j m : ℕ) (h : j ≤ m+1) (h' : m ≤ n) :
          L v k ^ m * total v (L v k) j ≤ L v k ^ k * part (steps k) v (m+1) j ∧
          part (steps k) v (m+1) j ≤ L v k ^ m * total v (L v k) j := by
        induction j generalizing m with
        | zero => simp [total]
        | succ j step =>
          have g := ih m (by omega)
          rw [next,split_total,mul_add,mul_one]
          cases m with
          | zero =>
            have z : j=0 := by omega
            simpa [z,total] using g
          | succ m =>
            have t := step m (by omega) (by omega)
            rw [show L v k ^ (m+1)*(v/L v k*total v (L v k) j) =
              v*(L v k ^ m * total v (L v k) j) by rw [pow_succ]; field_simp; ring]
            constructor
            · linarith only [g.1,mul_le_mul_of_nonneg_left t.1 hv.le]
            exact add_le_add g.2 (mul_le_mul_of_nonneg_left t.2 hv.le)
      have r := parts (steps k (n+1)) n (min_le_left _ _) le_rfl
      rw [recur v (by omega : 0<n+1),pow_succ]
      constructor
      · by_cases h : k ≤ n+1
        · simpa only [steps,min_eq_right h,(specL hv hk).2] using r.1
        rw [← pow_succ,← recur v (by omega : 0<n+1)]
        exact (pow_le_pow_right₀ ht1 (by omega : n+1 ≤ k)).trans
          (le_mul_of_one_le_right (by positivity) (Nine.mono hk hv _))
      apply r.2.trans
      exact mul_le_mul_of_nonneg_left ((inc hv ht (min_le_right (n+1) k)).trans
        (specL hv hk).2.le) (by positivity)
lemma rateZ {k : ℕ} (hk : 0 < k) (hv : 0 < v) :
    Tendsto (fun n : ℕ => log (Z (steps k) v n)/n) atTop (𝓝 (log (L v k))) := by
  have rp : 0 < L v k := lp hv hk
  have low : Tendsto (fun n : ℕ => log (L v k) - (k:ℝ)*log (L v k)/n) atTop
      (𝓝 (log (L v k))) := by
    simpa using (tendsto_const_nhds (x:=log (L v k))).sub
      ((tendsto_const_nhds (x:=(k:ℝ)*log (L v k))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have zp := Z_pos (valid (show 0<k by omega) n) hv.le
    have h := log_le_log (pow_pos rp _) (bounds hk hv n).1
    rw [log_mul (pow_pos rp _).ne' zp.ne', log_pow,log_pow] at h
    field_simp
    push_cast at h
    apply (div_le_div_iff_of_pos_right np).mpr
    linarith
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have h := log_le_log (Z_pos (valid (show 0<k by omega) n) hv.le) (bounds hk hv n).2
  rw [log_pow] at h
  exact (div_le_iff₀ np).mpr (by linarith)

lemma limitPoint {k : ℕ} (hk : 0 < k) (hx : 0 < x) :
    (log (L x k)-log x,log x+log (L x⁻¹ k)) ∈ whole x := by
  have a := (rateZ hk hx).sub (tendsto_const_nhds (x:=log x))
  have b := (tendsto_const_nhds (x:=log x)).add (rateZ hk (inv_pos.mpr hx))
  apply isClosed_closure.mem_of_tendsto (a.prodMk_nhds b)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have l := valid (show 0<k by omega) n
  apply subset_closure
  apply Set.mem_iUnion.mpr
  refine ⟨n,subset_convexHull ℝ _ (show _ ∈ cloud x n from
    ⟨n,hn,le_rfl,steps k,fun i => min_le_left i k,l,?_⟩)⟩
  simp only [blockPoint,gain,inv_inv,log_mul (pow_pos (inv_pos.mpr hx) n).ne' (Z_pos l hx.le).ne',
    log_mul (pow_pos hx n).ne' (Z_pos l (inv_pos.mpr hx).le).ne',log_pow,log_inv]
  ext <;> dsimp <;> field_simp <;> ring

end SharpT.Frontier.Nine.AnyWindow
