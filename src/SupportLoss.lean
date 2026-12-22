import SupportTangent
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 1800000

/-- Secant comparison in (3), valid without sorting the two input sums. -/
lemma loss_secant {r l T V a : ℝ} (ar : 0 ≤ r)
    (pr : 1-exp (-r) = a*exp T) (pl : 1-exp (-l) = a*exp V) :
    r-l ≤ (exp r-1)*(T-V) := by
  have pos : 0 ≤ exp r-1 := by linarith [add_one_le_exp r]
  have id : exp (r-l)-1 = (exp r-1)*(1-exp (V-T)) := by
    have eq : (1-exp (-r))*exp (V-T) = 1-exp (-l) := by
      rw [pr,pl,mul_assoc,←exp_add,show T+(V-T)=V by ring]
    have aux := congrArg (exp r * ·) eq
    have a1 : exp r * exp (-r) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
    have a2 : exp r * exp (-l) = exp (r-l) := by rw [←exp_add,sub_eq_add_neg]
    simp only [←mul_assoc,mul_sub,mul_one,a1,a2] at aux
    linarith only [aux]
  have a1 := mul_le_mul_of_nonneg_left (add_one_le_exp (V-T)) pos
  linarith only [id,a1,add_one_le_exp (r-l)]

lemma loss_rate {a r : ℝ} (ap : 0 ≤ a) (small : a ≤ 1/500)
    (low : a ≤ r) (high : r ≤ 1.01*a) :
    a ≤ exp r-1 ∧ exp r-1 ≤ 1.02*a := by
  have rp : 0 ≤ r := ap.trans low
  have rs : r ≤ 1/400 := by linarith
  have b := exp_bound_div_one_sub_of_interval rp (by linarith)
  have c : 1/(1-r) ≤ 1+1.02*a := by
    rw [div_le_iff₀ (by linarith : 0 < 1-r)]
    nlinarith only [ap,high,mul_le_mul_of_nonneg_left rs ap]
  constructor <;> linarith [add_one_le_exp r]

variable {ι : Type} [Fintype ι]
def past (σ : ℕ → Equiv.Perm ι) (k : ℕ) (e : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ range k, e (σ j i)
def changes (σ : ℕ → Equiv.Perm ι) (k : ℕ) (u : ι → ℝ) : ℝ :=
  ∑ i, u i*((k:ℝ)-past σ k u i)

lemma change_sym (σ : ℕ → Equiv.Perm ι) (k : ℕ) (u : ι → ℝ) :
    (∑ i, (1-u i)*past σ k u i) = changes σ k u := by
  have g : (∑ i, past σ k u i) = (k:ℝ)*∑ i, u i := lag_sum σ u k
  unfold changes
  simp_rw [sub_mul,one_mul,mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib,g,←sum_mul,mul_comm]

/-- The current short window can accumulate deficits, while at a long
    window we retain the signed credit for every previous zero. -/
theorem loss_bound (σ : ℕ → Equiv.Perm ι) (k : ℕ) (u e b : ι → ℝ)
    (a q : ℝ) (ap : 0 ≤ a) (qp : 0 ≤ q)
    (sm : a*((k:ℝ)+1) ≤ 1/100)
    (bit : ∀ i, u i = 0 ∨ u i = 1)
    (coef : ∀ i, a*q ≤ b i ∧ b i ≤ 1.02*a)
    (short : ∀ i, u i = 0 → e i ≤ b i*(past σ k e i + past σ k u i))
    (long : ∀ i, u i = 1 → e i ≤ b i*(past σ (k+1) e i + past σ (k+1) u i - ((k:ℝ)+1))) :
    (∑ i, e i) ≤ a*(1.04-q)*changes σ k u := by
  let P (i : ι) := max (e i) 0
  have pos (i : ι) : 0 ≤ P i := le_max_right _ _
  have ep (n : ℕ) (i : ι) : past σ n e i ≤ past σ n P i :=
    sum_le_sum fun j _ => le_max_left _ _
  have pp (n : ℕ) (i : ι) : 0 ≤ past σ n P i := sum_nonneg fun j _ => pos _
  have up (i : ι) : 0 ≤ u i := by rcases bit i with h|h <;> simp [h]
  have uh (i : ι) : u i ≤ 1 := by rcases bit i with h|h <;> simp [h]
  have pu (i : ι) : 0 ≤ past σ k u i := sum_nonneg fun j _ => up _
  have ph (i : ι) : past σ k u i ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ range k, (1:ℝ) := sum_le_sum fun _ _ => uh _
      _ = _ := by simp
  let A (i : ι) := 1.02*a*(past σ (k+1) P i + (1-u i)*past σ k u i)
  let B (i : ι) := u i*((k:ℝ)-past σ k u i)
  have pa (i : ι) : 0 ≤ A i := mul_nonneg (by positivity)
    (add_nonneg (pp _ i) (mul_nonneg (sub_nonneg.mpr (uh i)) (pu i)))
  have pb (i : ι) : 0 ≤ B i := mul_nonneg (up i) (sub_nonneg.mpr (ph i))
  have aq := mul_nonneg ap qp
  have bound (i : ι) : e i ≤ A i - a*q*B i := by
    have bp := aq.trans (coef i).1
    have su (f : ι → ℝ) : past σ (k+1) f i = past σ k f i + f (σ k i) := sum_range_succ _ _
    dsimp only [A,B]
    rcases bit i with h|h
    · simp only [h,sub_zero,one_mul,zero_mul,mul_zero]
      apply (short i h).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (coef i).2 (add_nonneg (pp _ _) (pu i)))
      apply mul_le_mul_of_nonneg_left _ bp
      rw [su P]
      linarith only [ep k i,pos (σ k i)]
    · simp only [h,sub_self,zero_mul,one_mul,add_zero]
      apply (long i h).trans
      rw [su u]
      have a1 := mul_le_mul_of_nonneg_left (ep (k+1) i) bp
      have a2 := mul_le_mul_of_nonneg_right (coef i).2 (pp (k+1) i)
      have a3 := mul_le_mul_of_nonneg_right (coef i).1 (sub_nonneg.mpr (ph i))
      have a4 := mul_le_mul_of_nonneg_left (uh (σ k i)) bp
      linarith only [a1,a2,a3,a4]
  have ptotal : (∑ i, P i) ≤ ∑ i, A i :=
    sum_le_sum fun i _ => max_le ((bound i).trans (sub_le_self _ (mul_nonneg aq (pb i)))) (pa i)
  have total : (∑ i, A i) = 1.02*a*(((k:ℝ)+1)*(∑ i, P i)+changes σ k u) := by
    have h : (∑ i, past σ (k+1) P i) = ((k:ℝ)+1)*∑ i, P i := by
      simpa using lag_sum σ P (k+1)
    dsimp only [A]
    rw [←mul_sum,sum_add_distrib,h,change_sym]
  have p0 := sum_nonneg (s:=univ) fun i _ => pos i
  have ca : 0 ≤ changes σ k u := sum_nonneg (s:=univ) fun i _ => pb i
  have st : (∑ i, A i) ≤ 1.04*a*changes σ k u := by
    have aux := mul_le_mul_of_nonneg_right sm p0
    linarith only [aux,total,ptotal,mul_nonneg ap ca]
  have z := sum_le_sum (s:=univ) fun i _ => bound i
  have aux : (∑ i, a*q*B i) = a*q*∑ i, B i := by rw [mul_sum]
  rw [sum_sub_distrib,aux] at z
  change (∑ i, e i) ≤ (∑ i, A i) - a*q*changes σ k u at z
  linarith only [st,z]

/-- Directly use the two fixed points and the periodic loss law (3).
    The period factor is kept on both sides. -/
theorem periodic_loss (σ : ℕ → Equiv.Perm ι) (k : ℕ) (u ℓ : ι → ℝ)
    (a q r Δ : ℝ) (ap : 0 ≤ a) (qp : 0 ≤ q) (qh : q ≤ 1)
    (tiny : a ≤ 1/500) (sm : a*((k:ℝ)+1) ≤ 1/100) (dp : 0 < Δ)
    (bit : ∀ i, u i = 0 ∨ u i = 1)
    (low : a ≤ r) (high : r ≤ 1.01*a)
    (lowL : a*q ≤ r-Δ) (highL : r-Δ ≤ 1.01*(a*q))
    (p0 : 1-exp (-r) = a*exp ((k:ℝ)*r))
    (p1 : 1-exp (-(r-Δ)) = a*q*exp (((k:ℝ)+1)*(r-Δ)))
    (law0 : ∀ i, u i = 0 → 1-exp (-ℓ i) = a*exp (past σ k ℓ i))
    (law1 : ∀ i, u i = 1 → 1-exp (-ℓ i) = a*q*exp (past σ (k+1) ℓ i)) :
    (∑ i, (r-ℓ i)/Δ) - ∑ i, u i ≤ a*(1.04-q)*changes σ k u := by
  let e (i : ι) := (r-ℓ i)/Δ - u i
  let b (i : ι) := exp (r-Δ*u i)-1
  have aq := mul_nonneg ap qp
  have qa : a*q ≤ a := mul_le_of_le_one_right ap qh
  have co (i : ι) : a*q ≤ b i ∧ b i ≤ 1.02*a := by
    unfold b
    rcases bit i with h|h
    · rw [h,mul_zero,sub_zero]
      exact ⟨qa.trans (loss_rate ap tiny low high).1,(loss_rate ap tiny low high).2⟩
    · rw [h,mul_one]
      have c := loss_rate aq (qa.trans tiny) lowL highL
      exact ⟨c.1,c.2.trans (by linarith)⟩
  have terms (i : ι) (n : ℕ) :
      (past σ n e i+past σ n u i)*Δ=(n:ℝ)*r-past σ n ℓ i := by
    unfold past
    rw [←sum_add_distrib,sum_mul]
    have eq (j : ℕ) : (e (σ j i)+u (σ j i))*Δ=r-ℓ (σ j i) := by
      dsimp only [e]; rw [sub_add_cancel,div_mul_cancel₀ _ dp.ne']
    simp_rw [eq,sum_sub_distrib]
    simp
  rw [←sum_sub_distrib]
  apply loss_bound σ k u e b a q ap qp sm bit co
  · intro i h
    change (r-ℓ i)/Δ-u i ≤ _
    rw [h,sub_zero,div_le_iff₀ dp,mul_assoc,terms]
    dsimp only [b]
    rw [h,mul_zero,sub_zero]
    exact loss_secant (ap.trans low) p0 (law0 i h)
  · intro i h
    change (r-ℓ i)/Δ-u i ≤ _
    rw [h,sub_le_iff_le_add,div_le_iff₀ dp,add_mul,one_mul,mul_assoc,
      sub_mul (past σ (k+1) e i + past σ (k+1) u i),terms,
      Nat.cast_add,Nat.cast_one]
    dsimp only [b]
    rw [h,mul_one]
    linarith only [loss_secant (aq.trans lowL) p1 (law1 i h)]

end SharpT.Frontier.Nine.Ordering.Support
