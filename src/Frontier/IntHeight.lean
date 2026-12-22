import Frontier.BridgeMix
import Frontier.BridgeUpper
import Frontier.Avoid
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


def H (m : ℕ) : ℕ → ℝ
| 0 => 1
| n+1 => (1+1/(m:ℝ))^n / m

lemma hpos (m d : ℕ) : 0 ≤ H m d := by
  cases d <;> rw [H] <;> positivity
lemma hmono (hd : 0 < d) (hi : d ≤ i) : H m d ≤ H m i := by
  cases d <;> cases i <;> try omega
  rw [H,H]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by simp) (by omega)) (by positivity)

lemma hsum (hm : 0 < m) (hd : 0 < d) : ∑ r ∈ range d, H m r = (m:ℝ)*H m d := by
  induction d with
  | zero => omega
  | succ d ih =>
    have p : (0:ℝ)<m := by exact_mod_cast hm
    cases d with
    | zero => simp [H,p.ne']
    | succ d =>
      rw [sum_range_succ,ih (by omega),H,H,pow_succ]
      field_simp
      <;> ring

lemma hbound (hm : 4 ≤ m) (hd : 0 < d) : H m (min d m) ≤ 1/2 := by
  apply le_trans (hmono (by omega : 0 < min d m) (min_le_right d m))
  by_cases p : m < 6
  · interval_cases m <;> norm_num [H]
  cases m with
  | zero => omega
  | succ m =>
    have l : (6:ℝ) ≤ ↑(m+1:ℕ) := by exact_mod_cast (show 6 ≤ m+1 by omega)
    rw [H,div_le_iff₀ (by linarith : (0:ℝ)<↑(m+1:ℕ))]
    calc
      _ ≤ exp (1/↑(m+1:ℕ)) ^ m := pow_le_pow_left₀ (by positivity)
        (by linarith [add_one_le_exp (1/↑(m+1:ℕ))]) _
      _ ≤ exp 1 := by
        rw [← exp_nat_mul,exp_le_exp,← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ)<↑(m+1:ℕ))]
        push_cast; linarith
      _ ≤ _ := by
        have h : (7/8:ℝ)^8 ≤ exp (-1) := by
          rw [show (-1:ℝ)=↑(8:ℕ)*(-1/8) by norm_num,exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-1/8)]) _
        rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at h
        linarith

def ht (m d : ℕ) := H m (min d m)
lemma htmono (hm : 0<m) (hd : 0<d) (e : d ≤ i) : ht m d ≤ ht m i :=
  hmono (by omega) (by omega)
lemma hthalf (hm : 4 ≤ m) (hd : 0<d) : ht m d ≤ 1/2 := hbound hm hd
lemma htsum (hm : 4 ≤ m) (hd : 0<d) :
    ∑ r ∈ range d, ht m r = (max d m : ℕ)*ht m d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d+1 ≤ m
    · rw [max_eq_right h,show ht m (d+1)=H m (d+1) by simp [ht,h],
        ←hsum (by omega : 0<m) hd]
      exact sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        simp [ht,show i ≤ m by omega]
    rw [sum_range_succ,ih (by omega),max_eq_left (by omega : m ≤ d),
        max_eq_left (by omega : m ≤ d+1),show ht m (d+1)=ht m d by
          simp [ht,min_eq_right (by omega : m ≤ d+1),min_eq_right (by omega : m ≤ d)]]
    push_cast; ring

end SharpT.Frontier.Integers
