import Frontier.BridgeMix
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


def shift (k : ℕ) (x : ℝ) := 2 * (log x - log k) / (k+1:ℝ)
def big (k : ℕ) (x : ℝ) := log x - shift k x
def row (k : ℕ) (x : ℝ) (t : ℕ) := log t - log x + ((t:ℝ)+1)/2 * shift k x
lemma neutral (k : ℕ) (x : ℝ) : row k x k = 0 := by
  unfold row shift
  field_simp
  <;> ring

variable {s' : Word}
lemma unroll (ht : t ≤ n) : part s' x n t =
    ∑ j ∈ range t, x^j * Z s' x (n-1-j) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [next,ih (by omega),sum_range_succ',mul_sum]
      simp only [Nat.add_sub_cancel,pow_zero,one_mul,tsub_zero]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [pow_succ',show n-(j+1)=n-1-j by omega,mul_assoc]

lemma arith (t : ℕ) : ∑ j ∈ range t, ((j:ℝ)+1) = (t:ℝ)*((t:ℝ)+1)/2 := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,ih];push_cast;ring

def energy (k : ℕ) (x : ℝ) (s' : Word) (i : ℕ) := log (Z s' x i) - i*big k x

lemma jensen (hp : 0<x) (hs : Lad s') (live : Live s' (n+1))
    (tp : 0<t) (th : t ≤ s' (n+1)) (k : ℕ) :
    (t:ℝ)*row k x t + (∑ j ∈ range t, energy k x s' (n-j)) ≤
      t*energy k x s' (n+1) := by
  have ht := th.trans (hs _)
  have tv : (0:ℝ)<t := by positivity
  let v := fun j : ℕ => x^j * Z s' x (n-j)
  let y := Z s' x (n+1)
  have yp : 0 < y := Z_pos live hp.le
  have bound : (∑ j ∈ range t, v j) ≤ y := by
    unfold y
    rw [recur x (Nat.succ_pos n),unroll (hs _)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono th) fun j _ _ =>
      mul_nonneg (pow_nonneg hp.le _) (Z_nonneg hp.le)
  have term (j : ℕ) (h : j ∈ range t) :
      energy k x s' (n-j) - energy k x s' (n+1) +
      (log t - log x) + ((j:ℝ)+1)*shift k x ≤ v j*t/y - 1 := by
    have q : 0 < Z s' x (n-j) := Z_pos (live_le live (by omega)) hp.le
    have a := log_le_sub_one_of_pos (show 0 < v j*t/y by unfold v;positivity)
    unfold v at *
    rw [log_div (by positivity) yp.ne',log_mul (by positivity) tv.ne',
        log_mul (by positivity) q.ne',log_pow] at a
    have := mem_range.mp h
    unfold energy big
    rw [Nat.cast_sub (by omega : j ≤ n)]
    unfold y at a ⊢
    push_cast
    linarith only [a]
  have a := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    ←sum_mul,arith,card_range,nsmul_eq_mul,nsmul_eq_mul,sum_sub_distrib,
    ←sum_div,←sum_mul,sum_const,card_range,nsmul_eq_mul] at a
  have w : (∑ j ∈ range t, v j)*t/y ≤ t :=
    (div_le_iff₀ yp).mpr (by rw [mul_comm (t:ℝ)];exact mul_le_mul_of_nonneg_right bound tv.le)
  unfold row
  linarith only [a,w]

end SharpT.Frontier.Integers
