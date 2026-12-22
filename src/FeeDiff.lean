import ShiftCap
import SupportMidExact
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
open Real Finset Grade AnyWindow Shift Middle
set_option maxHeartbeats 4800000
variable {k r : ℕ} {x : ℝ}

lemma representation (w c : Fin (k+1) → ℝ) (rk : r < k) :
    rho w c r = lineScore (second w len) (∑ i, c i) (c (Fin.last k)) k
      (entry w) (fun i => -entry c i) r := by
  unfold rho lineScore
  rw [half_sum _ _ rk,show k-r = k-1-r+1 by omega,sum_range_succ,
    show k-1-r+(r+1)=k by omega]
  have e : entry c k = c (Fin.last k) := entry_at _ (Fin.last k)
  rw [e,dif_pos (by omega)]
  simp only [neg_mul_neg]
  have z (f : Fin (k+1) → ℝ) : entry f r = f ⟨r,by omega⟩ := dif_pos (by omega)
  rw [z,z]
  ring

def Edge (C s L : ℝ) (k : ℕ) (W P : ℕ → ℝ) (r : ℕ) :=
  let m := k-1-(r+1)
  ∃ B : ℝ, (∀ i, i < m → P (i+(r+1)+1) - P (i+(r+1)) ≤ B) ∧
    0 ≤ C*(W r-W (r+1)) - s*(P (r+1)-P r) - L*(P (m+1)-P m)
      + P m*P (k-1) - (∑ i ∈ range m, P i)*B

lemma decrease {W P : ℕ → ℝ} {C s L : ℝ} (rk : r+1 < k) (pos : ∀ i, i < k → 0 ≤ P i)
    (h : Edge C s L k W P r) :
    lineScore C s L k W P (r+1) ≤ lineScore C s L k W P r := by
  let m := k-1-(r+1)
  obtain ⟨B,b,h⟩ := h
  have sm : (∑ i ∈ range m, P i*P (i+(r+1+1))) -
      (∑ i ∈ range m, P i*P (i+(r+1))) ≤ (∑ i ∈ range m, P i)*B := by
    rw [←sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro i hi
    have a := mem_range.mp hi
    rw [←mul_sub,←Nat.add_assoc i (r+1) 1]
    exact mul_le_mul_of_nonneg_left (b i a) (pos i (by unfold m at a;omega))
  unfold lineScore
  rw [show k-1-r=m+1 by unfold m;omega,sum_range_succ,
      show m+(r+1)=k-1 by unfold m;omega]
  unfold m at *
  linarith only [h,sm]

def Differences (k : ℕ) (w c : Fin (k+1) → ℝ) :=
  let P := fun i => -entry c i
  let C := second w len
  let s := ∑ i, c i
  let L := c (Fin.last k)
  (∀ i, i < k → 0 ≤ P i) ∧
    (∀ r, r+1 < k → Edge C s L k (entry w) P r) ∧
    1/(20*(k:ℝ)) ≤ C*entry w (k-1)+s*P (k-1)-L*P 0

theorem ordered (hk : 11 ≤ k)
    (d : Differences k (safeWeight k x) (mixed (safeWeight k x) (tiltE k x) len)) :
    Order x k := by
  obtain ⟨p,h,t⟩ := d
  unfold Order
  dsimp only
  constructor
  · intro r a
    rw [representation _ _ a,representation _ _ (by omega)]
    exact decrease a p (h r a)
  rw [representation _ _ (by omega),lineScore,Nat.sub_self,range_zero,sum_empty,add_zero]
  exact t

end SharpT.Frontier.Nine.Ordering.Support.Fee
