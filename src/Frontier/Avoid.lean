import Frontier.Windows
noncomputable section
namespace SharpT.Frontier
open Real Finset
def track (s : Word) (p q v : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => q*track s p q v n + p*p^n*Z s v n
def debit (s : Word) (B : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, B (s (i+1))
def penalty (p q : ℝ) (k : ℕ) := -log (1-p*q^k)
variable {s : Word} {p q v : ℝ} {n k : ℕ}
lemma debit_next (s : Word) (B : ℕ → ℝ) (n : ℕ) :
    debit s B (n+1) = debit s B n + B (s (n+1)) := sum_range_succ _ _
lemma mass_id (e : p*v=q) (h : k ≤ n) :
    p^n*part s v n k + q^k*track s p q v (n-k) = track s p q v n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [next,pow_succ,pow_succ,track.eq_2,Nat.succ_sub_succ]
      have a := ih (n:=n) (by omega)
      linear_combination (p^n * part s v n k)*e + q*a
lemma avoid (hs : Lad s) (hp : 0 < p) (hq : 0 < q) (ab : p+q=1) (e : p*v=q)
    (n : ℕ) : p^n*Z s v n ≤ exp (-debit s (penalty p q) n) := by
  let M := track s p q v
  have vp : 0 < v := pos_of_mul_pos_right (by rwa [e]) hp.le
  have nn (i : ℕ) : 0 ≤ M i := by
    induction i with
    | zero => exact zero_le_one
    | succ i ih =>
      change 0 ≤ q*M i+p*p^i*Z s v i
      have := Z_nonneg (s:=s) (n:=i) vp.le
      positivity
  have eq (i : ℕ) : M (i+1)=q*M i+p*(p^i*Z s v i) := by
    unfold M; rw [track]; ring
  have one : M 1=1 := by rw [eq]; change q*1+_=1; simp; linarith
  have law (i : ℕ) (hi : 0 < i) :
      p^i*Z s v i + q^(s i)*M (i-s i) = M i := by
    rw [recur _ hi]; exact mass_id e (hs i)
  have anti : Antitone M := by
    apply antitone_nat_of_succ_le
    intro i
    rcases Nat.eq_zero_or_pos i with a|a
    · rw [a,one]; exact le_refl _
    have l : p^i*Z s v i ≤ M i := by
      have u := mul_nonneg (pow_nonneg hq.le (s i)) (nn (i-s i))
      linarith only [u,law i a]
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left l hp.le,congrArg (· * M i) ab]
  have step (i : ℕ) (hi : 0 < i) :
      p^i*Z s v i ≤ (1-q^(s i))*M i := by
    linarith only [law i hi,mul_le_mul_of_nonneg_left (anti (Nat.sub_le i (s i)))
      (pow_nonneg hq.le (s i))]
  have pos (i : ℕ) : 0 < 1-p*q^(s i) := by
    have l := pow_le_one₀ hq.le (show q ≤ 1 by linarith) (n:=s i)
    nlinarith
  have main (i : ℕ) : M (i+1) ≤ exp (-debit s (penalty p q) i) := by
    induction i with
    | zero => simp [one,debit]
    | succ i ih =>
      rw [debit_next,neg_add,exp_add,penalty,neg_neg,exp_log (pos _),eq (i+1)]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih (pos _).le)
      linarith only [mul_le_mul_of_nonneg_left (step (i+1) (by omega)) hp.le,
        congrArg (· * M (i+1)) ab]
  cases n with
  | zero => simp [debit]
  | succ i =>
    rw [debit_next,neg_add,exp_add,penalty,neg_neg,exp_log (pos _)]
    apply (step (i+1) (by omega)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (main i) (pos _).le)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hq (s (i+1))]) (nn _)
end SharpT.Frontier
