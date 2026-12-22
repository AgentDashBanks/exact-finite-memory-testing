import SupportOverlap
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

lemma ratio_from_drop (hk : 200 ≤ k) {A B : ℝ} (bp : 0 < B)
    (e : A = R*B) (drop : (k:ℝ)*(A-B) ≤ 14*A) : R ≤ 1+16/(k:ℝ) := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have v : (k:ℝ)*(R-1) ≤ 14*R := by
    apply le_of_mul_le_mul_right _ bp
    rw [e] at drop
    linarith only [drop]
  rw [←sub_le_iff_le_add',le_div_iff₀ kp]
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)-14 by linarith)
  linarith only [lb,mul_le_mul_of_nonneg_left v kp.le]

variable {n : ℕ} [NeZero n] {t : ℝ}

lemma history_shift (t : ℝ) (v : Fin n → ℝ) (a : Fin n) (i j : ℕ) :
    reverseHistory t v a (i+j) = t^i*reverseHistory t v (a-i) j := by
  unfold reverseHistory
  rw [pow_add,Nat.cast_add,←sub_sub,mul_assoc]

theorem periodic_variation (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (tp : 0 < t) (v : Fin n → ℝ) (vp : ∀ j, 0 < v j) (u : Fin n → ℝ)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i) (a : Fin n) :
    CloseRatio k (1+16/(k:ℝ)) (reverseHistory t v a) := by
  let Y := reverseHistory t v
  have rows (b : Fin n) : RecRows x k (Y b) :=
    rec_rows (fun D => reverse_strip tp v vp u law D b)
  let F := fun z : Fin n × Fin (k+2) => max (Y z.1 0 / Y z.1 z.2.val) (Y z.1 z.2.val / Y z.1 0)
  obtain ⟨⟨b,j⟩,_,best⟩ := exists_max_image univ F univ_nonempty
  let r := F (b,j)
  have pair (c : Fin n) (m : ℕ) (hm : m ≤ k+1) :
      Y c 0 ≤ r*Y c m ∧ Y c m ≤ r*Y c 0 := by
    have e : max (Y c 0 / Y c m) (Y c m / Y c 0) ≤ r :=
      best (c,⟨m,by omega⟩) (mem_univ _)
    exact ⟨(div_le_iff₀ ((rows c).1 m)).mp (max_le_iff.mp e).1,
      (div_le_iff₀ ((rows c).1 0)).mp (max_le_iff.mp e).2⟩
  have all (c : Fin n) : CloseRatio k r (Y c) := by
    have sh (i m : ℕ) (hm : m ≤ k+1) :
        Y c i ≤ r*Y c (i+m) ∧ Y c (i+m) ≤ r*Y c i := by
      have e : Y c i = t^i*Y (c-i) 0 := by simpa using history_shift t v c i 0
      rw [e,show Y c (i+m) = _ from history_shift t v c i m,mul_left_comm r,mul_left_comm r]
      have p := (pow_pos tp i).le
      exact ⟨mul_le_mul_of_nonneg_left (pair (c-i) m hm).1 p,
        mul_le_mul_of_nonneg_left (pair (c-i) m hm).2 p⟩
    intro i l il li
    rcases le_total i l with h|h
    · simpa only [Nat.add_sub_of_le h] using (sh i (l-i) (by omega)).1
    simpa only [Nat.add_sub_of_le h] using (sh l (i-l) (by omega)).2
  have rp : 1 ≤ r := by
    apply le_of_mul_le_mul_right _ ((rows b).1 0)
    rw [one_mul];exact (pair b 0 (by omega)).1
  have hj : j.val ≤ k+1 := by omega
  have cap : r ≤ 1+16/(k:ℝ) := by
    rcases le_total (Y b 0/Y b j.val) (Y b j.val/Y b 0) with l|l
    · have e : Y b j.val = r*Y b 0 :=
        (div_eq_iff ((rows b).1 0).ne').mp (max_eq_right l).symm
      exact ratio_from_drop hk ((rows b).1 0) e (lower_ratio hk lo hi hj (rows b) (all b) rp e)
    have e : Y b 0 = r*Y b j.val :=
      (div_eq_iff ((rows b).1 _).ne').mp (max_eq_left l).symm
    exact ratio_from_drop hk ((rows b).1 _) e (upper_ratio hk lo hi hj (rows b) (all b) rp e)
  intro i l il li
  exact (all a i l il li).trans (mul_le_mul_of_nonneg_right cap ((rows a).1 l).le)

end SharpT.Frontier.Nine.Ordering.Support
