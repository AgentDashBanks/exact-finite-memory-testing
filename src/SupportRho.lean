import SupportSine
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 3000000
variable {k : ℕ}

def separation (i j : Fin (k+1)) : ℕ := (i.val-j.val)+(j.val-i.val)

def rho (w c : Fin (k+1) → ℝ) (r : ℕ) : ℝ :=
  (if h : r < k+1 then second w len * w ⟨r,h⟩ - (∑ i, c i)*c ⟨r,h⟩ else 0) +
    (∑ i, ∑ j, if separation i j = r+1 then c i*c j else 0)/2

lemma sum_by_lag (c : Fin (k+1) → ℝ) (f : ℕ → ℝ) (f0 : f 0 = 0) :
    (∑ r ∈ range (k+1), (∑ i, ∑ j, if separation i j = r+1 then c i*c j else 0)*f (r+1)) =
      corr c (fun i j => f (separation i j)) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases e : separation i j with
  | zero => simp [e,f0]
  | succ r =>
    have h : r < k+1 := by unfold separation at e;omega
    simp [e,ite_mul, h]

lemma rho_sum (w c : Fin (k+1) → ℝ) (f : ℕ → ℝ) (f0 : f 0 = 0) :
    (∑ r ∈ range (k+1), rho w c r*f (r+1)) =
    second w len * dot w (fun i => f (i.val+1)) -
    (∑ j, c j)*dot c (fun i => f (i.val+1)) +
    corr c (fun i j => f (separation i j))/2 := by
  unfold rho
  simp only [add_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div]
  rw [sum_by_lag c f f0]
  congr 1
  rw [←Fin.sum_univ_eq_sum_range]
  unfold dot
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [dif_pos i.isLt]
  ring

lemma rho_angle (w c : Fin (k+1) → ℝ) (θ : ℝ) :
    (∑ r ∈ range (k+1), rho w c r*trigLoss θ (↑(r+1:ℕ))) =
    second w len * dot w (realLag θ) -
      ((dot c (realLag θ))^2+(dot c (imagLag θ))^2)/2 := by
  have h := rho_sum w c (fun i => trigLoss θ i) (by simp [trigLoss])
  have eq : (fun i : Fin (k+1) => trigLoss θ (↑(i.val+1:ℕ))) = realLag θ := by
    ext;simp [trigLoss,realLag,len]
  rw [eq] at h
  have a := corr_formula c (realLag θ) (imagLag θ)
    (fun i j => trigLoss θ (separation i j)) (by
      intro i j
      dsimp only
      unfold realLag imagLag trigLoss separation len
      rw [neg_mul_neg,←cosine_pair]
      rcases le_total i.val j.val with l|l
      · rw [Nat.sub_eq_zero_of_le l,zero_add,Nat.cast_sub l,
          show ((j.val:ℝ)-i.val)*θ = -(((i.val:ℝ)+1)*θ-(j.val+1)*θ) by ring,cos_neg]
      · rw [Nat.sub_eq_zero_of_le l,add_zero,Nat.cast_sub l,
          show ((i.val:ℝ)-j.val)*θ = ((i.val:ℝ)+1)*θ-(j.val+1)*θ by ring])
  rw [a] at h
  linarith only [h]

lemma rho_zero (w E : Fin (k+1) → ℝ) (e : dot E len = 0) :
    let c := mixed w E len
    ∑ r ∈ range (k+1), rho w c r*(↑(r+1:ℕ):ℝ)^2 = 0 := by
  let c := mixed w E len
  have h := rho_sum w c (fun i => (i:ℝ)^2) (by simp)
  have eq : (fun i j : Fin (k+1) => (separation i j:ℝ)^2) =
      fun i j => (len i-len j)^2 := by
    ext i j
    unfold separation len
    rcases le_total i.val j.val with l|l
    · rw [Nat.sub_eq_zero_of_le l,zero_add,Nat.cast_sub l];ring
    · rw [Nat.sub_eq_zero_of_le l,add_zero,Nat.cast_sub l];ring
  rw [eq] at h
  have b := moment_cancel w E len e
  dsimp only at b ⊢
  simp only [dot,Nat.cast_succ] at h
  unfold c at h
  simp only [Nat.cast_succ] 
  unfold second at h b
  unfold len at h b ⊢
  linarith only [b,h]
end SharpT.Frontier.Nine.Ordering.Support
