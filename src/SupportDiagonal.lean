import SupportMagnitude
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma half_sum (c : Fin (k+1) → ℝ) (r : ℕ) (rk : r < k) :
    (∑ i, ∑ j, if separation i j = r+1 then c i*c j else 0)/2 =
    ∑ i ∈ range (k-r), entry c i*entry c (i+(r+1)) := by
  let F (i j : Fin (k+1)) := if i.val+(r+1)=j.val then c i*c j else 0
  have point (i j : Fin (k+1)) :
      (if separation i j = r+1 then c i*c j else 0) = F i j+F j i := by
    unfold F separation
    split_ifs <;> first | omega | ring
  simp_rw [point,sum_add_distrib]
  rw [show (∑ i, ∑ j, F j i) = ∑ j, ∑ i, F j i from sum_comm]
  rw [show ((∑ i, ∑ j, F i j)+(∑ i, ∑ j, F i j))/2 = ∑ i, ∑ j, F i j by ring]
  rw [←cut_sum (k:=k) (fun i => entry c i*entry c (i+(r+1))) (by omega : k-r ≤ k+1)]
  apply sum_congr rfl
  intro i _
  split
  · rename_i h
    let j : Fin (k+1) := ⟨i.val+(r+1),by omega⟩
    rw [sum_eq_single j]
    · simp [F,j,entry,show i.val+(r+1)<k+1 by omega,i.isLt]
    · intro l _ ne
      exact if_neg (fun a => ne (Fin.ext a.symm))
    · simp
  rename_i h
  exact sum_eq_zero fun j _ => if_neg (by omega)

lemma tail_rho (k : ℕ) (x : ℝ) (r : ℕ) (rk : r < k) :
    rho (tailW k x) (tailC k x) r =
    second (tailW k x) len * entry (tailW k x) r +
    (∑ i, tailC k x i)*negC k x r - endC k x * negC k x (k-1-r) +
    ∑ i ∈ range (k-1-r), negC k x i*negC k x (i+(r+1)) := by
  unfold rho
  rw [half_sum _ _ rk,show k-r = k-1-r+1 by omega,sum_range_succ,
    show k-1-r+(r+1)=k by omega]
  have e : entry (tailC k x) k = endC k x := entry_at _ (Fin.last k)
  rw [e,dif_pos (by omega)]
  simp only [negC,neg_mul_neg]
  have z (f : Fin (k+1) → ℝ) : entry f r = f ⟨r,by omega⟩ := dif_pos (by omega)
  rw [z,z]
  ring

end SharpT.Frontier.Nine.Ordering.Support
