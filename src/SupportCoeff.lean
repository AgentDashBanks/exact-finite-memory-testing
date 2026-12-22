import SupportResidual
import SupportRho
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k : ℕ} {x : ℝ}

lemma adjust_sum (r : ℕ → ℝ) (θ : ℝ)
    (mom : ∑ i ∈ range (k+1), r i*(↑(i+1:ℕ):ℝ)^2 = 0) :
    (∑ i ∈ range k, r i*adjLag θ k i) =
    ∑ i ∈ range (k+1), r i*trigLoss θ (↑(i+1:ℕ)) := by
  have z : adjLag θ k k = 0 := by simp [adjLag,residual,Nat.cast_succ]
  have a : (∑ i ∈ range (k+1), r i*adjLag θ k i) =
      ∑ i ∈ range k, r i*adjLag θ k i := by rw [sum_range_succ,z,mul_zero,add_zero]
  rw [←a]
  have e : ∀ i, r i*adjLag θ k i = r i*trigLoss θ (↑(i+1:ℕ)) -
      r i*(↑(i+1:ℕ):ℝ)^2*(trigLoss θ (k+1)/((k:ℝ)+1)^2) := by
    intro i
    unfold adjLag residual
    have v : 0 < (k:ℝ)+1 := by positivity
    field_simp
    ring
  simp_rw [e]
  rw [sum_sub_distrib,←sum_mul,mom,zero_mul,sub_zero]

def coeffTest (x : ℝ) (k : ℕ) (w : Fin (k+1) → ℝ) : Prop :=
  let r := rho w (mixed w (tiltE k x) len)
  1 ≤ dg x k*(k:ℝ)^2 ∧ w (Fin.last k) = 0 ∧
    (∀ j, w j*(k:ℝ)^2 ≤ 3) ∧
    (∀ i, i+1 < k → r (i+1) ≤ r i) ∧ 1/(20*(k:ℝ)) ≤ r (k-1)

lemma weight_cap (w : Fin (k+1) → ℝ) (z : w (Fin.last k) = 0)
    (cap : ∀ j, w j*(k:ℝ)^2 ≤ 3) (θ : ℝ) :
    dot w (realLag θ)*(k:ℝ)^2 ≤ 3*totalLag k θ := by
  unfold dot
  rw [Fin.sum_univ_castSucc,z,zero_mul,add_zero,sum_mul]
  have eq : totalLag k θ = ∑ j : Fin k, realLag θ j.castSucc := by
    unfold totalLag
    rw [←Fin.sum_univ_eq_sum_range]
    simp [realLag,len]
  rw [eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (cap _) (sub_nonneg.mpr (cos_le_one _))

theorem band_of_coefficients (hk : 11 ≤ k) (lo : (k:ℝ) ≤ x)
    (w : Fin (k+1) → ℝ) (wp : ∀ j, 0 ≤ w j) (test : coeffTest x k w) : Band x k w := by
  obtain ⟨db,z,cap,dec,tail⟩ := test
  refine band_of_margin hk lo w wp db (fun θ _ _ => weight_cap w z cap θ) ?_
  intro θ tp hi
  let c := mixed w (tiltE k x) len
  let r := rho w c
  let s := fun i => r (min i (k-1))
  have ds : ∀ i, i < k → s (i+1) ≤ s i := by
    intro i ik
    unfold s
    by_cases h : i+1 < k
    · rw [min_eq_left (by omega),min_eq_left (by omega)]
      exact dec i h
    rw [min_eq_right (by omega),min_eq_right (by omega)]
  have ts : 1/(20*(k:ℝ)) ≤ s k := by unfold s;rw [min_eq_right (by omega)];exact tail
  have u := uniform_margin hk tp hi s ds ts
  have xp : 0 < x := lt_of_lt_of_le (by exact_mod_cast (show 0 < k by omega)) lo
  have mom : ∑ i ∈ range (k+1), r i*(↑(i+1:ℕ):ℝ)^2 = 0 :=
    rho_zero w _ (tilt_first xp (by omega))
  dsimp only
  rw [←rho_angle,←adjust_sum r θ mom]
  apply u.trans
  exact le_of_eq (sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    unfold s
    rw [min_eq_left (by omega)])

theorem from_coefficients {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 11 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (D : ℕ) (w : Fin (k+1) → ℝ) (wp : ∀ j, 0 ≤ w j) (w0 : 0 < w 0)
    (cost : LocalCost x k D) (weights : LocalWeights x k D w)
    (test : coeffTest x k w) : exponent p = prediction x k :=
  from_local hp hp1 odds (by omega) lo hi
    ⟨D,w,wp,w0,cost,weights,band_of_coefficients hk lo w wp test⟩

end SharpT.Frontier.Nine.Ordering.Support
