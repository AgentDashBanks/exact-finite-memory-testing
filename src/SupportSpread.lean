import SupportRange
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma near_index (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (f : ℕ → ℝ) (f0 : f 0 = 0) (fp : ∀ i, 0 ≤ f i)
    {A : ℝ} (ap : 0 < A) (tot : ∑ i ∈ range k, f (i+1) ≤ A) :
    ∃ i, i ≤ h ∧ 2*(h-i) ≤ k ∧ x*f i ≤ 2.1*A := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  by_cases v : 2*h ≤ k
  · exact ⟨0,by omega,by omega,by rw [f0];linarith⟩
  let m := k/2
  have ml : (k:ℝ) ≤ 2*m+1 := by exact_mod_cast (show k ≤ 2*m+1 by unfold m;omega)
  have s : ∑ i ∈ Ico (h-m) h, f i ≤ A := by
    have u : ∑ i ∈ range (k+1), f i ≤ A := by rw [sum_range_succ',f0,add_zero];exact tot
    exact le_trans (sum_le_sum_of_subset_of_nonneg (fun i t => mem_range.mpr
      (by have := mem_Ico.mp t;omega)) (fun i _ _ => fp i)) u
  have u : A ≤ (↑(h-(h-m):ℕ):ℝ)*(2.1*A/x) := by
    rw [show h-(h-m)=m by unfold m;omega,←mul_div_assoc,le_div_iff₀ xp]
    linarith only [mul_le_mul_of_nonneg_right (show x ≤ 2.1*m by linarith) ap.le]
  obtain ⟨i,im,g⟩ := min_entry f (h-m) h (by unfold m;omega) _ (s.trans u)
  have := mem_Ico.mp im
  exact ⟨i,by omega,by unfold m at *;omega,by rw [mul_comm];exact (le_div_iff₀ xp).mp g⟩


lemma upper_ratio (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (a : RecRows x k y) (rat : CloseRatio k R y)
    (r : 1 ≤ R) (eq : y 0 = R*y h) :
    (k:ℝ)*(y 0-y h) ≤ 7.2*y 0 := by
  have p := a.1 0
  have q := a.1 h
  have rp : 0 < R := by linarith
  have yl : y h ≤ y 0 := by rw [eq];exact le_mul_of_one_le_left q.le r
  have bound (j : ℕ) (hj : j ≤ k+1) : y j ≤ y 0 := by
    rw [eq];exact rat j h (by omega) (by omega)
  let f := fun i => max (y 0-y i) 0
  have tot : ∑ i ∈ range k, f (i+1) ≤ y 0 := by
    have e : ∑ i ∈ range k, f (i+1) = k*y 0 - older y 0 k := by
      unfold older
      simp only [zero_add]
      rw [show (k:ℝ)*y 0 = ∑ _i ∈ range k, y 0 by simp,←sum_sub_distrib]
      exact sum_congr rfl fun i t => max_eq_left (sub_nonneg.mpr (bound _ (by have := mem_range.mp t;omega)))
    rw [e]
    have u := (a.2 0).2
    rw [zero_add] at u
    linarith only [u,bound (k+1) le_rfl,mul_le_mul_of_nonneg_right lo p.le]
  obtain ⟨i,ih,dist,small⟩ := near_index hk lo hi hh f (by simp [f])
    (fun j => le_max_right _ _) p tot
  rw [show f i=y 0-y i from max_eq_left (sub_nonneg.mpr (bound i (by omega)))] at small
  have e : older y i k - older y h k ≤ (h-i:ℕ)*(y 0-y h) := by
    rw [gap_sum y k ih]
    apply le_trans (b := ∑ _j ∈ Ico i h, (y 0-y h)) _ (by rw [sum_const,Nat.card_Ico,nsmul_eq_mul])
    refine sum_le_sum fun j hj => ?_
    have := mem_Ico.mp hj
    unfold gap
    apply le_of_mul_le_mul_left _ rp
    linarith only [rat (j+1) (j+1+k) (by omega) (by omega),eq,
      mul_le_mul_of_nonneg_left (bound (j+1) (by omega)) (sub_nonneg.mpr r)]
  have d : 2*(↑(h-i:ℕ):ℝ) ≤ k := by exact_mod_cast dist
  have u := (a.2 i).2
  have b : y (i+k+1) ≤ y 0 := by rw [eq];exact rat _ h (by omega) (by omega)
  linarith only [small,u,(a.2 h).1,e,b,p,
    mul_le_mul_of_nonneg_right d (sub_nonneg.mpr yl),
    mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr yl)]


lemma lower_ratio (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (a : RecRows x k y) (rat : CloseRatio k R y)
    (r : 1 ≤ R) (eq : y h = R*y 0) :
    (k:ℝ)*(y h-y 0) ≤ 7.2*y h := by
  have p := a.1 0
  have q := a.1 h
  have rp : 0 < R := by linarith
  have yl : y 0 ≤ y h := by rw [eq];exact le_mul_of_one_le_left p.le r
  have bound (j : ℕ) (hj : j ≤ k+1) : y 0 ≤ y j := by
    apply le_of_mul_le_mul_left _ rp
    rw [←eq];exact rat h j (by omega) (by omega)
  let f := fun i => max (y i-y 0) 0
  have fp : ∀ j, 0 ≤ f j := fun _ => le_max_right _ _
  have tot : ∑ i ∈ range k, f (i+1) ≤ y 0 := by
    have e : ∑ i ∈ range k, f (i+1) = older y 0 k - k*y 0 := by
      unfold older
      simp only [zero_add]
      rw [show (k:ℝ)*y 0 = ∑ _i ∈ range k, y 0 by simp,←sum_sub_distrib]
      exact sum_congr rfl fun i t => max_eq_left (sub_nonneg.mpr (bound _ (by have := mem_range.mp t;omega)))
    rw [e]
    linarith only [(a.2 0).1,mul_le_mul_of_nonneg_right hi p.le]
  have yk : y k ≤ 2*y 0 := by
    have t := single_le_sum (f:=fun j => f (j+1)) (fun j _ => fp _) (mem_range.mpr
      (show k-1 < k by omega))
    dsimp only at t
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at t
    linarith only [t,tot,show y k-y 0 ≤ f k from le_max_left _ _]
  have extra : y (h+k+1) ≤ 2.1*y h := by
    have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
    have t : ∑ j ∈ Ico 0 k, y (k+(j+1)) ≤ (↑(k-0:ℕ):ℝ)*(2.1*y 0) := by
      rw [Nat.Ico_zero_eq_range,Nat.sub_zero]
      apply (a.2 k).1.trans
      apply (mul_le_mul_of_nonneg_left yk (by linarith : 0 ≤ x)).trans
      linarith only [mul_le_mul_of_nonneg_right (show 2*x ≤ 2.1*k by linarith) p.le]
    obtain ⟨j,hj,e⟩ := min_entry (fun j => y (k+(j+1))) 0 k (by omega) _ t
    have := mem_Ico.mp hj
    linarith only [rat (h+k+1) (k+(j+1)) (by omega) (by omega),eq,mul_le_mul_of_nonneg_left e rp.le]
  obtain ⟨i,ih,dist,small⟩ := near_index hk lo hi hh f (by simp [f]) fp p tot
  rw [show f i=y i-y 0 from max_eq_left (sub_nonneg.mpr (bound i (by omega)))] at small
  have e : older y h k - older y i k ≤ (h-i:ℕ)*(y h-y 0)+ (y h-y 0)+min (y h) ((R-1)*y h) := by
    rw [←neg_sub, gap_sum y k ih, ←sum_neg_distrib]
    let g := fun j => if j = k then min (y h) ((R-1)*y h) else (R-1)*f (j+1)
    have u : ∑ j ∈ Ico i h, g j ≤ (y h-y 0)+min (y h) ((R-1)*y h) := by
      have v : ∑ j ∈ range (k+1), g j = (R-1)*(∑ j ∈ range k, f (j+1))+min (y h) ((R-1)*y h) := by
        rw [sum_range_succ,mul_sum]
        congr 1
        · exact sum_congr rfl fun j hj => if_neg (mem_range.mp hj).ne
        · simp [g]
      apply le_trans (b:=∑ j ∈ range (k+1), g j)
      · apply sum_le_sum_of_subset_of_nonneg
        · intro j hj;exact mem_range.mpr (by have := mem_Ico.mp hj;omega)
        intro j _ _
        unfold g
        split
        · exact le_min q.le (mul_nonneg (sub_nonneg.mpr r) q.le)
        exact mul_nonneg (sub_nonneg.mpr r) (fp _)
      rw [v]
      linarith only [eq,p,mul_le_mul_of_nonneg_left tot (sub_nonneg.mpr r)]
    apply le_trans (b := ∑ j ∈ Ico i h, ((y h-y 0)+g j))
    · refine sum_le_sum fun j hj => ?_
      have := mem_Ico.mp hj
      unfold gap g
      split
      · rename_i jk
        subst j
        rw [show k+1=h by omega]
        rw [←min_add_add_left]
        apply le_min
        · linarith only [rat (h+k) h (by omega) (by omega),yl,rat (h+k) k (by omega) (by omega),eq,mul_le_mul_of_nonneg_left yk rp.le]
        linarith only [rat (h+k) h (by omega) (by omega),yl,rat (h+k) k (by omega) (by omega),eq,yl,mul_le_mul_of_nonneg_left yk rp.le]
      · linarith only [rat (j+1+k) (j+1) (by omega) (by omega),eq,
          mul_le_mul_of_nonneg_left (show y (j+1)-y 0 ≤ f (j+1) from le_max_left _ _) (sub_nonneg.mpr r)]
    rw [sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
    rw [add_assoc _ (y h-y 0)]
    exact add_le_add le_rfl u
  have d : 2*(↑(h-i:ℕ):ℝ) ≤ k := by exact_mod_cast dist
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have s : (k:ℝ)*(y h-y 0) ≤ 14*y h := by
    linarith only [small,(a.2 h).2,(a.2 i).1,e,extra,q,yl,p,min_le_left (y h) ((R-1)*y h),
      mul_le_mul_of_nonneg_right d (sub_nonneg.mpr yl),
      mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr yl)]
  have cap : R ≤ 1.31 := by
    apply le_of_mul_le_mul_right _ p
    linarith only [eq,s,p,mul_le_mul_of_nonneg_right lb (sub_nonneg.mpr yl)]
  have s' : (R-1)*y h ≤ 1.31*(y h-y 0) := by
    linarith only [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr yl),eq]
  have c := mul_le_mul_of_nonneg_right lb (sub_nonneg.mpr yl)
  linarith only [small,(a.2 h).2,(a.2 i).1,e,rat (h+k+1) h (by omega) (by omega),q,yl,c,s',
    min_le_right (y h) ((R-1)*y h),
    mul_le_mul_of_nonneg_right d (sub_nonneg.mpr yl),
    mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr yl)]

lemma ratio_from_drop (hk : 60 ≤ k) {A B : ℝ} (bp : 0 < B)
    (e : A = R*B) (drop : (k:ℝ)*(A-B) ≤ 7.2*A) : R ≤ 1+8.5/(k:ℝ) := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have v : (k:ℝ)*(R-1) ≤ 7.2*R := by
    apply le_of_mul_le_mul_right _ bp
    rw [e] at drop
    linarith only [drop]
  rw [←sub_le_iff_le_add',le_div_iff₀ kp]
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)-7.2 by linarith)
  linarith only [lb,mul_le_mul_of_nonneg_left v kp.le]

variable {n : ℕ} [NeZero n] {t : ℝ}

theorem periodic_variation (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (tp : 0 < t) (v : Fin n → ℝ) (vp : ∀ j, 0 < v j) (u : Fin n → ℝ)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i) (a : Fin n) :
    CloseRatio k (1+8.5/(k:ℝ)) (reverseHistory t v a) := by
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
  have cap : r ≤ 1+8.5/(k:ℝ) := by
    rcases le_total (Y b 0/Y b j.val) (Y b j.val/Y b 0) with l|l
    · have e : Y b j.val = r*Y b 0 :=
        (div_eq_iff ((rows b).1 0).ne').mp (max_eq_right l).symm
      exact ratio_from_drop hk ((rows b).1 0) e (lower_ratio hk lo hi hj (rows b) (all b) rp e)
    have e : Y b 0 = r*Y b j.val :=
      (div_eq_iff ((rows b).1 _).ne').mp (max_eq_left l).symm
    exact ratio_from_drop hk ((rows b).1 _) e (upper_ratio hk lo hi hj (rows b) (all b) rp e)
  intro i l il li
  exact (all a i l il li).trans (mul_le_mul_of_nonneg_right cap ((rows a).1 l).le)


end SharpT.Frontier.Nine.Ordering.Support.Middle
