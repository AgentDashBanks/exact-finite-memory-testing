import SupportPoly
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

def CloseRatio (k : ℕ) (R : ℝ) (y : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j+k+1 → j ≤ i+k+1 → y i ≤ R*y j

def RecRows (x : ℝ) (k : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ i, 0 < y i) ∧ ∀ i, older y i k ≤ x*y i ∧ x*y i ≤ older y i k + y (i+k+1)

lemma rec_rows (s : ∀ D, Strip x k D y) : RecRows x k y := by
  refine ⟨(s 0).1,fun i => ?_⟩
  have p := (s 0).1 (i+k+1)
  have e : older y i (k+1) = older y i k + y (i+k+1) := by
    unfold older
    rw [sum_range_succ,Nat.add_assoc]
  rcases (s (i+1)).2 i (by omega) with a|a <;> rw [a] <;> try rw [e]
  all_goals constructor <;> linarith

def gap (k : ℕ) (y : ℕ → ℝ) (j : ℕ) := y (j+1)-y (j+1+k)

lemma telescope_rows (y : ℕ → ℝ) (k i n : ℕ) :
    older y i k - older y (i+n) k = ∑ j ∈ range n, gap k y (i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : older y (i+n) k - older y (i+n+1) k = gap k y (i+n) := by
      have e : older y (i+n) (k+1) = older y (i+n) k + y (i+n+1+k) := by
        unfold older
        rw [sum_range_succ,show i+n+(k+1)=i+n+1+k by omega]
      have f : older y (i+n) (k+1) = older y (i+n+1) k + y (i+n+1) := by
        unfold older
        conv_lhs => rw [sum_range_succ']
        simp only [zero_add]
        congr 1
        exact sum_congr rfl fun j _ => by rw [show i+n+(j+1+1)=i+n+1+(j+1) by omega]
      unfold gap
      linarith only [e,f]
    rw [sum_range_succ,←ih,←Nat.add_assoc]
    linarith only [a]

lemma gap_sum (y : ℕ → ℝ) (k : ℕ) {i h : ℕ} (ih : i ≤ h) :
    older y i k - older y h k = ∑ j ∈ Ico i h, gap k y j := by
  have a := telescope_rows y k i (h-i)
  rw [Nat.add_sub_of_le ih] at a
  rw [a,←sum_Ico_eq_sum_range]

lemma min_entry (f : ℕ → ℝ) (a b : ℕ) (ab : a < b) (B : ℝ)
    (e : ∑ j ∈ Ico a b, f j ≤ ((b-a:ℕ):ℝ)*B) :
    ∃ i ∈ Ico a b, f i ≤ B := by
  by_contra! bad
  have t := sum_lt_sum_of_nonempty (show (Ico a b).Nonempty from ⟨a,mem_Ico.mpr ⟨le_rfl,ab⟩⟩) bad
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul] at t
  exact (not_lt_of_ge e) t

lemma near_index (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (f : ℕ → ℝ) (f0 : f 0 = 0) (fp : ∀ i, 0 ≤ f i)
    {A : ℝ} (ap : 0 < A) (tot : ∑ i ∈ range k, f (i+1) ≤ A) :
    ∃ i, i ≤ h ∧ 2*(h-i) ≤ k ∧ x*f i ≤ 2.1*A := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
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


lemma upper_ratio (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (a : RecRows x k y) (rat : CloseRatio k R y)
    (r : 1 ≤ R) (eq : y 0 = R*y h) :
    (k:ℝ)*(y 0-y h) ≤ 14*y 0 := by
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


lemma lower_ratio (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (hh : h ≤ k+1) (a : RecRows x k y) (rat : CloseRatio k R y)
    (r : 1 ≤ R) (eq : y h = R*y 0) :
    (k:ℝ)*(y h-y 0) ≤ 14*y h := by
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
    have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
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
  have e : older y h k - older y i k ≤ (h-i:ℕ)*(y h-y 0)+2*y h := by
    rw [←neg_sub, gap_sum y k ih, ←sum_neg_distrib]
    let g := fun j => if j = k then y h else (R-1)*f (j+1)
    have u : ∑ j ∈ Ico i h, g j ≤ 2*y h := by
      have v : ∑ j ∈ range (k+1), g j = (R-1)*(∑ j ∈ range k, f (j+1))+y h := by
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
        · exact q.le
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
        linarith only [rat (h+k) k (by omega) (by omega),eq,yl,mul_le_mul_of_nonneg_left yk rp.le]
      · linarith only [rat (j+1+k) (j+1) (by omega) (by omega),eq,
          mul_le_mul_of_nonneg_left (show y (j+1)-y 0 ≤ f (j+1) from le_max_left _ _) (sub_nonneg.mpr r)]
    rw [sum_add_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
    exact add_le_add le_rfl u
  have d : 2*(↑(h-i:ℕ):ℝ) ≤ k := by exact_mod_cast dist
  linarith only [small,(a.2 h).2,(a.2 i).1,e,extra,q,yl,
    mul_le_mul_of_nonneg_right d (sub_nonneg.mpr yl),
    mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr yl)]

end SharpT.Frontier.Nine.Ordering.Support
