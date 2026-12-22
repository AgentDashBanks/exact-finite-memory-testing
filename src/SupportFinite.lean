import SupportSmall
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade
set_option maxHeartbeats 2200000

lemma past_drop (M : ℕ → ℝ) (k i : ℕ) (h : k ≤ i) :
    Integers.past (Integers.dropLog M) k i = log (M (i-k))-log (M i) := by
  induction k with
  | zero => simp [Integers.past]
  | succ k ih =>
    specialize ih (by omega)
    unfold Integers.past at *
    rw [sum_range_succ,ih,if_pos (by omega : k < i)]
    unfold Integers.dropLog
    rw [show i-1-k+1=i-k by omega,show i-(k+1)=i-1-k by omega]
    ring

lemma past_domination (v l : ℕ → ℝ) (i m L : ℕ) (cap : m ≤ L) :
    Integers.past v m i - Integers.past l m i ≤
      Integers.past (fun j => max (v j-l j) 0) L i := by
  unfold Integers.past
  rw [←sum_sub_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono cap) ?_)
  · apply sum_le_sum
    intro j _
    split
    · exact le_max_left _ _
    · simp
  · intro j _ _
    split
    · exact le_max_right _ _
    · exact le_rfl

lemma unchanged {v l : ℕ → ℝ} {a A : ℝ} {m i L : ℕ}
    (ap : 0 ≤ a) (tiny : a ≤ 1/500) (cap : m ≤ L)
    (lo : 0 ≤ v i) (hi : v i ≤ 1.01*a)
    (eq : 1-exp (-v i) = A*exp (Integers.past v m i))
    (orig : 1-exp (-l i) = A*exp (Integers.past l m i)) :
    v i - l i ≤ 2*a*Integers.past (fun j => max (v j-l j) 0) L i := by
  have xp : 0 ≤ exp (v i)-1 := by linarith [add_one_le_exp (v i)]
  have xh : exp (v i)-1 ≤ 2*a := by
    have z := exp_bound_div_one_sub_of_interval lo (by linarith : v i < 1)
    have b := (le_div_iff₀ (show 0 < 1-v i by linarith)).mp z
    have up : exp (v i) ≤ 1.1 := by
      have q : 1/(1-v i) ≤ 1.1 := by rw [div_le_iff₀ (by linarith : 0 < 1-v i)];linarith
      exact z.trans q
    linarith only [ap,hi,b,mul_le_mul_of_nonneg_right up lo]
  have pp : 0 ≤ Integers.past (fun j => max (v j-l j) 0) L i := by
    apply sum_nonneg
    intro _ _
    split
    · exact le_max_right _ _
    · exact le_rfl
  exact (loss_secant lo eq orig).trans
    ((mul_le_mul_of_nonneg_left (past_domination v l i m L cap) xp).trans
      (mul_le_mul_of_nonneg_right xh pp))

def fee (p q a : ℝ) (k m : ℕ) := if m < k then p*q^m-1.01*a else 0
def credit (q a : ℝ) (k m : ℕ) := if k+1 < m then a*q else 0

/-- Finite version of (6) with any admissible comparison losses v.
    The first k+1 positions have a separate, uniform startup allowance. -/
theorem finite_loss (s : Word) (n k : ℕ) (p q z : ℝ) (a : ℝ) (v : ℕ → ℝ)
    (hs : Lad s) (live : Live s n) (hp : 0 < p) (hq : 0 < q) (qh : q ≤ 1/5)
    (one : p+q=1) (hx : p*z=q) (am : a=p*q^k)
    (tiny : a ≤ 1/500) (sm : a*((k+1:ℕ):ℝ) ≤ 0.008)
    (start : v 0 = 0)
    (box : ∀ i, i ≤ n → 0 ≤ v i ∧ v i ≤ 1.01*a)
    (long : ∀ i, i ≤ n → k+1 < s i → v i ≤ 1.01*(a*q))
    (same : ∀ i, i ≤ n → k+1 < i → k ≤ s i → s i ≤ k+1 →
      1-exp (-v i) = p*q^(s i)*exp (Integers.past v (s i) i)) :
    log (Z s z n) + n*log p + (∑ i ∈ range n, v (i+1)) ≤
      1.03*((k:ℝ)+1)*a +
      ∑ i ∈ range n, (1.03*credit q a k (s (i+1))-fee p q a k (s (i+1))) := by
  obtain ⟨pos,zero,oneM,up,nn,eq⟩ := Integers.smallMass hs hp hq one hx
  let M := track s p q z
  let l := Integers.dropLog M
  let Z0 (i : ℕ) := if i < k+1 then a else 0
  let Z1 (i : ℕ) := credit q a k (s (i+1))
  let c (i : ℕ) := fee p q a k (s (i+1))
  have ap : 0 ≤ a := by rw [am];positivity
  have z0 (i) : 0 ≤ Z0 i := by unfold Z0;split <;> positivity
  have z1 (i) : 0 ≤ Z1 i := by unfold Z1 credit;split <;> positivity
  have init : v 0-l 0=0 := by simp [l,Integers.dropLog,M,start,zero,oneM]
  have cmp := deficit_total n (k+1) (fun j => v j-l j) c (fun i => Z0 i+Z1 i)
    a ap sm init (fun i => add_nonneg (z0 i) (z1 i))
  have step (i : ℕ) (hi : i < n) :
      (c i=0 ∧ v (i+1)-l (i+1) ≤ 1.01*(Z0 i+Z1 i)+
        2*a*Integers.past (fun j => max (v j-l j) 0) (k+1) (i+1)) ∨
      (0 ≤ c i ∧ v (i+1)-l (i+1) ≤ -c i) := by
    have bounds := box (i+1) hi
    have low : 0 ≤ l (i+1) := nn _
    have pay : 0 ≤ 2*a*Integers.past (fun j => max (v j-l j) 0) (k+1) (i+1) := by
      apply mul_nonneg (by positivity)
      apply sum_nonneg
      intro _ _
      split
      · exact le_max_right _ _
      · exact le_rfl
    have h := eq (i+1) (by omega)
    by_cases sh : s (i+1) < k
    · right
      have e : c i = p*q^(s (i+1))-1.01*a := if_pos sh
      have r : a ≤ p*q^(s (i+1))*q := by
        rw [am,mul_assoc,←pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le (by linarith) sh) hp.le
      have t : p*q^(s (i+1)) ≤ l (i+1) := h.1
      have r' := mul_le_mul_of_nonneg_left qh (show 0 ≤ p*q^(s (i+1)) by positivity)
      rw [e]
      constructor <;> linarith only [t,r,r',ap,bounds.2]
    left
    refine ⟨if_neg sh,?_⟩
    by_cases lg : k+1 < s (i+1)
    · have w : Z1 i = a*q := if_pos lg
      rw [w]
      linarith only [long _ hi lg,low,pay,z0 i]
    by_cases early : i < k+1
    · have w : Z0 i = a := if_pos early
      rw [w]
      linarith only [bounds.2,low,pay,z1 i]
    have orig : 1-exp (-l (i+1)) = p*q^(s (i+1))*exp (Integers.past l (s (i+1)) (i+1)) := by
      unfold l
      rw [past_drop M _ _ (hs _)]
      unfold Integers.dropLog
      rw [neg_sub,exp_sub,exp_sub,exp_log (pos _),exp_log (pos _),exp_log (pos _)]
      rw [←mul_div_assoc,eq_div_iff (pos _).ne',sub_mul,div_mul_cancel₀ _ (pos _).ne',one_mul]
      exact sub_eq_iff_eq_add.mpr (by linarith only [h.2])
    have est := unchanged ap tiny (Nat.le_of_not_lt lg) bounds.1 bounds.2
      (same _ hi (by omega) (by omega) (by omega)) orig
    exact est.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (add_nonneg (z0 i) (z1 i))))
  have agg := cmp step
  have sum0 : (∑ i ∈ range n, Z0 i) ≤ ((k:ℝ)+1)*a := by
    calc
      _ ≤ ∑ i ∈ range (n+(k+1)), Z0 i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => z0 i)
      _ = _ := by
        rw [add_comm n,sum_range_add]
        have h : (∑ i ∈ range (k+1), Z0 i) = ∑ _i ∈ range (k+1), a :=
          sum_congr rfl fun _ hi => if_pos (mem_range.mp hi)
        rw [h]
        simp [Z0]
  have tel : (∑ i ∈ range n, l (i+1)) = -log (M (n+1)) := by
    have t (j : ℕ) : (∑ i ∈ range j, l (i+1)) = -log (M (j+1)) := by
      induction j with
      | zero => simp [M,oneM]
      | succ j ih => rw [sum_range_succ,ih]; unfold l Integers.dropLog;ring
    exact t n
  have zp := Z_pos live (pos_of_mul_pos_right (by rwa [hx] : 0<p*z) hp.le).le
  have y : log (p^n*Z s z n) ≤ log (M (n+1)) := log_le_log (by positivity) (up n)
  rw [log_mul (by positivity) zp.ne',log_pow] at y
  simp only [sum_sub_distrib,←mul_sum,sum_add_distrib,tel] at agg
  change _ ≤ _ + ∑ i ∈ range n, (1.03*Z1 i-c i)
  rw [sum_sub_distrib,←mul_sum]
  linarith only [agg,y,sum0]

end SharpT.Frontier.Nine.Ordering.Support
