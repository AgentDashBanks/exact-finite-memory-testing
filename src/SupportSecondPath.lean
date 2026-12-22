import SupportCombined
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.SecondPath
open Real Grade Bridge
variable {z x : Side} {a b t : ℝ}
def Local (z x : Side) (a b t : ℝ) (F : H → ℝ) : Prop :=
  ∀ (q : H) {j : ℕ} (hj : j < 4) (zq xq : V),
    0 < A (applyWord z (depth q) (code q) zq) →
    0 < A (applyWord x (depth q) (code q) xq) →
    reward z (applyWord z (depth q) (code q) zq) (code q) j a -
    t*reward x (applyWord x (depth q) (code q) xq) (code q) j b ≤
      F (target q j hj)-F q

lemma walkRoute (F : H → ℝ) (u : Local z x a b t F)
    (s : Word) {i : ℕ} (age : 10 ≤ i) :
    expense s z x a b t (i+1) - F (vertex s (i+1)) ≤
    expense s z x a b t i - F (vertex s i) := by
  obtain ⟨r,e⟩ := history s z age
  obtain ⟨w,d⟩ := history s x age
  have m := u (vertex s i) (lett s i) r w
    (by rw [← e]; exact state_pos _ _ _) (by rw [← d]; exact state_pos _ _ _)
  rw [← e,← d,← inc,← inc] at m
  unfold expense
  rw [vertex]
  linarith only [m]

theorem boundedRoute (F : H → ℝ) (u : Local z x a b t F)
    (tp : 0 ≤ t) (zw : z.w=z.v) (xw : x.w=0) :
    ∃ K : ℝ, ∀ (s : Word) (n : ℕ), Live s n →
    log (Z s z.v n)-n*log a - t*(log (Z s x.v n)-n*log b) ≤ K := by
  obtain ⟨M,m⟩ := (Set.finite_range (fun q => |F q|)).bddAbove
  have k (q : H) : -M ≤ F q ∧ F q ≤ M := abs_le.mp (m (Set.mem_range_self q))
  let initial := fun n : ℕ => log (cap z*limitA z^n)-n*log a+t*(n*log b)
  obtain ⟨L,l⟩ := ((Set.finite_Iic (10:ℕ)).image initial).bddAbove
  refine ⟨L+M+M+t*log (cap x),?_⟩
  intro s n live
  have bound (i : ℕ) : expense s z x a b t i - F (vertex s i) ≤ L+M := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i ≤ 10
      · have d : initial i ≤ L := l (Set.mem_image_of_mem initial hi)
        have sm := log_le_log (pp z (code (vertex s i)%4) (state_pos s z i))
          ((pay_cap _ _ _).trans (mul_le_mul_of_nonneg_left (state_le s z i) (zero_le_one.trans (cap_ge z))))
        have bg := log_nonneg ((state_ge s x i).trans (pa x (code (vertex s i)%4) _))
        dsimp only [initial] at d
        unfold expense costA
        linarith only [d,sm,mul_nonneg tp bg,(k (vertex s i)).1]
      cases i with
      | zero => omega
      | succ i => exact (walkRoute F u s (i:=i) (by omega)).trans (ih i (by omega))
  have sm := log_le_log (Z_pos live z.vp.le) ((high live zw).1.trans (pa z (code (vertex s n)%4) _))
  have cp := zero_lt_one.trans_le (cap_ge x)
  have bg := log_le_log (pp x (code (vertex s n)%4) (state_pos s x n))
    ((pay_cap _ _ _).trans (mul_le_mul_of_nonneg_left (low live xw).1 cp.le))
  rw [log_mul cp.ne' (Z_pos live x.vp.le).ne'] at bg
  have j := bound n
  unfold expense costA at j
  linarith only [j,sm,mul_le_mul_of_nonneg_left bg tp,(k (vertex s n)).2]

theorem fixedRoute {v : ℝ} (vp : 1 < v) (F : H → ℝ)
    (h : Local (Zside vp) (Xside vp) (AnyWindow.L v⁻¹ 2) (AnyWindow.L v 2)
      (Ordering.slope v 2) F) :
    Bridge.Fixed v (log (AnyWindow.L v⁻¹ 2)) (log (AnyWindow.L v 2)) (Ordering.slope v 2) := by
  have xp := zero_lt_one.trans vp
  have tp : 0 ≤ Ordering.slope v 2 := (div_pos
    (sub_pos.mpr (log_lt_log (AnyWindow.lp (inv_pos.mpr xp) (by decide : 0<2))
      (AnyWindow.grow (inv_pos.mpr xp) (by decide : 0<2))))
    (sub_pos.mpr (log_lt_log (AnyWindow.lp xp (by decide : 0<2))
      (AnyWindow.grow xp (by decide : 0<2))))).le
  obtain ⟨K,bound⟩ := boundedRoute F h tp rfl rfl
  exact Bridge.fromBound xp (K:=K) bound

end SharpT.Frontier.Nine.Ordering.Support.SecondPath
