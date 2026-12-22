import SupportSpread
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma average_drop (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (_hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (f : ℕ → ℝ) (f0 : f 0 = 0) (fp : ∀ i, 0 ≤ f i)
    {A D : ℝ} (_ap : 0 < A) (dp : 0 ≤ D) (tot : ∑ i ∈ range k, f (i+1) ≤ A)
    (d : ∀ i, i ≤ h → x*D ≤ x*f i+((h:ℝ)-i)*D+A+2.3*D) :
    (k:ℝ)*D ≤ 4.5*A := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  by_cases v : 2*h ≤ k
  · have t := d 0 (by omega)
    rw [f0,Nat.cast_zero] at t
    have r : 2*(h:ℝ) ≤ k := by exact_mod_cast v
    linarith only [t,mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 4.5*(x-h-2.3) by linarith) dp]
  have a : (k:ℝ) ≤ 2*h := by exact_mod_cast (by omega : k ≤ 2*h)
  have b : (h:ℝ) ≤ k+1 := by exact_mod_cast hh
  have s : ∑ i ∈ range h, f i ≤ A := by
    have u : ∑ i ∈ range (k+1), f i ≤ A := by rw [sum_range_succ',f0,add_zero];exact tot
    exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun i _ _ => fp i)) u
  have m := sum_le_sum (s:=range h) fun i t => d i (mem_range.mp t).le
  have j := sum_first h
  simp only [Nat.cast_succ,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at j
  simp only [sum_add_distrib,←sum_mul,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at m
  have r : h*(x-(h:ℝ)/2-2.8)*D ≤ (x+h)*A := by
    linarith only [m,mul_le_mul_of_nonneg_left s xp.le,congrArg (fun v => v*D) j]
  have g : (k:ℝ)*(x+h) ≤ 4.5*h*(x-(h:ℝ)/2-2.8) := by
    have g1 := mul_nonneg (show 0 ≤ (h:ℝ)-k/2 by linarith) (sub_nonneg.mpr b)
    have g2 := mul_nonneg (show 0 ≤ (k:ℝ)-60 by linarith) (show 0 ≤ (h:ℝ)-k/2 by linarith)
    have g3 := mul_nonneg (show 0 ≤ (k:ℝ)-60 by linarith) (sub_nonneg.mpr b)
    nlinarith only [g1,g2,g3,a,b,lb,mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ 4.5*(h:ℝ)-k by linarith)]
  apply le_of_mul_le_mul_right _ (show 0 < x+h by positivity)
  linarith only [mul_le_mul_of_nonneg_right g dp,r]

lemma high_average (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (a : RecRows x k y) (rat : CloseRatio k R y)
    (r : 1 ≤ R) (eq : y 0 = R*y h) :
    (k:ℝ)*(y 0-y h) ≤ 4.5*y 0 := by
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
  refine average_drop hk lo hi hh f (by simp [f]) (fun j => le_max_right _ _) p (sub_nonneg.mpr yl) tot ?_
  intro i ih
  rw [show f i=y 0-y i from max_eq_left (sub_nonneg.mpr (bound i (by omega)))]
  have e : older y i k - older y h k ≤ (h-i:ℕ)*(y 0-y h) := by
    rw [gap_sum y k ih]
    apply le_trans (b := ∑ _j ∈ Ico i h, (y 0-y h)) _ (by rw [sum_const,Nat.card_Ico,nsmul_eq_mul])
    refine sum_le_sum fun j hj => ?_
    have := mem_Ico.mp hj
    unfold gap
    apply le_of_mul_le_mul_left _ rp
    linarith only [rat (j+1) (j+1+k) (by omega) (by omega),eq,
      mul_le_mul_of_nonneg_left (bound (j+1) (by omega)) (sub_nonneg.mpr r)]
  rw [Nat.cast_sub ih] at e
  have u := (a.2 i).2
  have b : y (i+k+1) ≤ y 0 := by rw [eq];exact rat _ h (by omega) (by omega)
  linarith only [u,(a.2 h).1,e,b,yl]

lemma low_average (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (a : RecRows x k y) (rat : CloseRatio k R y)
    (r : 1 ≤ R) (cap : R ≤ 1.15) (eq : y h = R*y 0) :
    (k:ℝ)*(y h-y 0) ≤ 4.5*y h := by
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
  refine average_drop hk lo hi hh f (by simp [f]) fp q (sub_nonneg.mpr yl) (tot.trans yl) ?_
  intro i ih
  rw [show f i=y i-y 0 from max_eq_left (sub_nonneg.mpr (bound i (by omega)))]
  have e : older y h k - older y i k ≤ (h-i:ℕ)*(y h-y 0)+ (y h-y 0)+(R-1)*(y h-y 0) := by
    rw [←neg_sub, gap_sum y k ih, ←sum_neg_distrib]
    let g := fun j => if j = k then (R-1)*(y h-y 0) else (R-1)*f (j+1)
    have u : ∑ j ∈ Ico i h, g j ≤ (y h-y 0)+(R-1)*(y h-y 0) := by
      have v : ∑ j ∈ range (k+1), g j = (R-1)*(∑ j ∈ range k, f (j+1))+(R-1)*(y h-y 0) := by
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
        · exact mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr yl)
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
        linarith only [rat (h+k) h (by omega) (by omega),eq]
      · linarith only [rat (j+1+k) (j+1) (by omega) (by omega),eq,
          mul_le_mul_of_nonneg_left (show y (j+1)-y 0 ≤ f (j+1) from le_max_left _ _) (sub_nonneg.mpr r)]
    rw [sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
    linarith only [u]
  rw [Nat.cast_sub ih] at e
  linarith only [(a.2 h).2,(a.2 i).1,e,rat (h+k+1) h (by omega) (by omega),eq,
    mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr yl)]

lemma ratio_average (hk : 60 ≤ k) {A B : ℝ} (bp : 0 < B)
    (e : A = R*B) (drop : (k:ℝ)*(A-B) ≤ 4.5*A) : R ≤ 1+5.05/(k:ℝ) := by
  have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have v : (k:ℝ)*(R-1) ≤ 4.5*R := by
    apply le_of_mul_le_mul_right _ bp
    rw [e] at drop
    linarith only [drop]
  rw [←sub_le_iff_le_add',le_div_iff₀ kp]
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)-4.5 by linarith)
  linarith only [lb,mul_le_mul_of_nonneg_left v kp.le]

variable {n : ℕ} [NeZero n] {t : ℝ}

theorem average_variation (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (tp : 0 < t) (v : Fin n → ℝ) (vp : ∀ j, 0 < v j) (u : Fin n → ℝ)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i) (a : Fin n) :
    CloseRatio k (1+5.05/(k:ℝ)) (reverseHistory t v a) := by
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
  have cap0 : r ≤ 1.15 := by
    have rat : CloseRatio k (1+8.5/(k:ℝ)) (Y b) := periodic_variation hk lo hi tp v vp u law b
    have lb : (60:ℝ) ≤ k := by exact_mod_cast hk
    have u0 : 8.5/(k:ℝ) ≤ 0.15 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
    refine le_trans (b:=1+8.5/(k:ℝ)) (max_le ?_ ?_) (by linarith)
    · exact (div_le_iff₀ ((rows b).1 _)).mpr (rat 0 j.val (by omega) (by omega))
    exact (div_le_iff₀ ((rows b).1 _)).mpr (rat j.val 0 (by omega) (by omega))
  have cap : r ≤ 1+5.05/(k:ℝ) := by
    rcases le_total (Y b 0/Y b j.val) (Y b j.val/Y b 0) with l|l
    · have e : Y b j.val = r*Y b 0 :=
        (div_eq_iff ((rows b).1 0).ne').mp (max_eq_right l).symm
      exact ratio_average hk ((rows b).1 0) e (low_average hk lo hi hj (rows b) (all b) rp cap0 e)
    have e : Y b 0 = r*Y b j.val :=
      (div_eq_iff ((rows b).1 _).ne').mp (max_eq_left l).symm
    exact ratio_average hk ((rows b).1 _) e (high_average hk lo hi hj (rows b) (all b) rp e)
  intro i l il li
  exact (all a i l il li).trans (mul_le_mul_of_nonneg_right cap ((rows a).1 l).le)



end SharpT.Frontier.Nine.Ordering.Support.Middle
