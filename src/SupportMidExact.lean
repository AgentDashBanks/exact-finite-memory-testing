import SupportMidControl
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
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

def lineScore (C s l : ℝ) (k : ℕ) (W P : ℕ → ℝ) (r : ℕ) :=
    C*W r+s*P r-l*P (k-1-r)+∑ i ∈ range (k-1-r), P i*P (i+(r+1))

lemma score_decreases (C s l : ℝ) (W P : ℕ → ℝ) (cp : 0 ≤ C) (sp : 0 ≤ s)
    (lp : 0 ≤ l) (lh : l ≤ 1) (e : s+(∑ i ∈ range k, P i) = l)
    (wp : ∀ i, i+1 < k → W (i+1) ≤ W i)
    (pp : ∀ i, i < k → 0 ≤ P i) (lb : ∀ i, i < k → 0.498 ≤ (k:ℝ)*P i)
    (mo : ∀ i, i+1 < k → P i ≤ P (i+1))
    (last : 0.6225 ≤ (k:ℝ)*P (k-1))
    (d : ∀ i, i+1 < k → (k:ℝ)^2*(P (i+1)-P i) ≤ 0.186)
    (r : ℕ) (rk : r+1 < k) :
    lineScore C s l k W P (r+1) ≤ lineScore C s l k W P r := by
  let m := k-1-(r+1)
  have mk : m+1 < k := by unfold m;omega
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have mm (i : ℕ) (mi : m ≤ i) (ik : i < k) :
      P m ≤ P i ∧ (k:ℝ)^2*(P i-P m) ≤ ((i:ℝ)-m)*0.186 := by
    induction i,mi using Nat.le_induction with
    | base => simp
    | succ i _ ih =>
      obtain ⟨le,t⟩ := ih (by omega)
      rw [Nat.cast_succ]
      exact ⟨le.trans (mo i ik),by linarith only [t,d i ik]⟩
  have mass : (∑ i ∈ range m, P i) + ((k:ℝ)-m)*P m ≤ l-s := by
    rw [←e,add_sub_cancel_left,←sum_range_add_sum_Ico P (show m ≤ k by omega)]
    apply add_le_add le_rfl
    have q := sum_le_sum (s:=Ico m k) fun i h => (mm i (mem_Ico.mp h).1 (mem_Ico.mp h).2).1
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (by omega)] at q
    exact q
  have sum : (k:ℝ)^2*((∑ i ∈ range m, P i*P (i+(r+1+1))) -
      (∑ i ∈ range m, P i*P (i+(r+1)))) ≤ (l-s-((k:ℝ)-m)*P m)*0.186 := by
    rw [←sum_sub_distrib,mul_sum]
    apply le_trans (b:=∑ i ∈ range m, P i*0.186)
    · refine sum_le_sum fun i hi => ?_
      have v := mem_range.mp hi
      have g := mul_le_mul_of_nonneg_left (d (i+(r+1)) (by unfold m at v;omega))
        (pp i (by omega))
      rw [←Nat.add_assoc i (r+1) 1]
      linarith only [g]
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    linarith only [mass]
  obtain ⟨le,w⟩ := mm (k-1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at w
  have t := mul_le_mul_of_nonneg_right (show (k:ℝ)^2*(P (k-1)-P m) ≤ ((k:ℝ)-m)*0.186
    by linarith only [w]) (pp m (by omega))
  have a := lb m (by omega)
  have v := mul_le_mul_of_nonneg_left le pos.le
  have u := mul_nonneg (sub_nonneg.mpr a)
    (show 0 ≤ 2*(k:ℝ)*P (k-1)-k*P m-0.498 by linarith only [a,v])
  have tail : 2*0.186 ≤ (k:ℝ)^2*P m*P (k-1)+((k:ℝ)-m)*P m*0.186 := by
    linarith only [last,u,t]
  have g := mul_le_mul_of_nonneg_left (wp r rk) cp
  unfold lineScore
  rw [show k-1-r=m+1 by unfold m;omega,sum_range_succ,show m+(r+1)=k-1 by unfold m;omega]
  change C*W (r+1)+s*P (r+1)-l*P m+(∑ i ∈ range m, P i*P (i+(r+1+1))) ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  linarith only [sum,tail,lh,mul_le_mul_of_nonneg_left g (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_left (d r rk) sp,mul_le_mul_of_nonneg_left (d m mk) lp]

theorem tail_order (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    TailOrder x k := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let C := second (tailW k x) len
  let s := ∑ i, tailC k x i
  let W := entry (tailW k x)
  let P := negC k x
  let l := endC k x
  have id (i : ℕ) (h : i < k) :
      rho (tailW k x) (tailC k x) i = lineScore C s l k W P i := tail_rho k x i h
  have c : 0.58*k ≤ C := (second_size hk lo hi).1
  have cp : 0 ≤ C := by linarith
  have ll : 0.934 ≤ l := (endpoint_size hk lo hi).1
  have lh : l ≤ 1 := (endpoint_size hk lo hi).2
  have lp : 0 ≤ l := by linarith
  have e : s+(∑ i ∈ range k, P i) = l := signed_mass k x
  obtain ⟨b,last,d,b0,t⟩ := negC_control hk lo hi
  have pp (i : ℕ) (h : i < k) : 0 ≤ P i :=
    nonneg_of_mul_nonneg_right (le_trans (by norm_num : (0:ℝ) ≤ 0.498) (b i h).1) kp
  have sp : 0 ≤ s := by
    have m : ∑ i ∈ range k, P i ≤ l := t
    linarith only [e,m,ll]
  change (∀ i, i+1 < k → rho (tailW k x) (tailC k x) (i+1) ≤
      rho (tailW k x) (tailC k x) i) ∧ 1/(20*(k:ℝ)) ≤ rho (tailW k x) (tailC k x) (k-1)
  constructor
  · intro i h
    rw [id _ h,id _ (by omega)]
    exact score_decreases C s l W P cp sp lp lh e (weights_decrease hk lo hi)
      pp (fun j h => (b j h).1) (fun j h => (step_bound hk lo hi h).1 (pp j (by omega))) last d i h
  rw [id _ (by omega),lineScore,Nat.sub_self,range_zero,sum_empty,add_zero,
    div_le_iff₀ (by positivity : 0 < 20*(k:ℝ))]
  have wh : 1.75 ≤ (k:ℝ)^2 * W (k-1) := (weight_size hk lo hi (by omega : k-1 < k)).1
  have wp : 0 ≤ W (k-1) := nonneg_of_mul_nonneg_right (le_trans
    (by norm_num : (0:ℝ) ≤ 1.75) wh) (sq_pos_of_pos kp)
  have m : (k:ℝ)*P 0 ≤ 0.86 := b0
  have u := mul_le_mul lh m (mul_nonneg kp.le (pp 0 (by omega))) (by norm_num)
  linarith only [u,wh,mul_le_mul_of_nonneg_right c (mul_nonneg kp.le wp),
    mul_nonneg kp.le (mul_nonneg sp (pp (k-1) (by omega)))]

theorem tail_exact {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 60 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    exponent p = prediction x k :=
  from_tail_order hp hp1 odds hk lo hi (tail_order hk lo hi)


theorem above60 {p : ℝ} (hp : 60/61 ≤ p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  have b : 0 < 1-p := by linarith
  have lb : (60:ℝ) ≤ p/(1-p) := (le_div_iff₀ b).mpr (by linarith)
  exact tail_exact (by linarith) hp1 (div_mul_cancel₀ _ b.ne')
    (Nat.le_floor (by norm_num;exact lb)) (Nat.floor_le (by linarith))
    (Nat.lt_floor_add_one _).le

end SharpT.Frontier.Nine.Ordering.Support.Middle
