import SupportCycle
import SupportProjection

noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 2500000

def f (x : ℝ) (k : ℕ) := log (L x⁻¹ k)
def g (x : ℝ) (k : ℕ) := log (L x k)
def df (x : ℝ) (k : ℕ) := f x (k+1)-f x k
def dg (x : ℝ) (k : ℕ) := g x (k+1)-g x k

/-- Local data needed for the projection proof. The additive startup
    constant B must be uniform in the original block and its length. -/
structure Chart (x B : ℝ) (k n : ℕ) (s : Word) where
  cyc : Cycle k n (dg x k) (df x k)
  err : ℕ → ℝ
  fee : ℕ → ℝ
  gainL : ℕ → ℝ
  endpoint : ℕ → ℝ
  init : err 0 = 0
  small : cyc.a*((k+1:ℕ):ℝ) ≤ 0.008
  gp : ∀ i, 0 ≤ gainL i
  lossStep : ∀ i, i < n →
    (fee i = 0 ∧ err (i+1) ≤ 1.01*gainL i +
      2*cyc.a*Integers.past (fun j => max (err j) 0) (k+1) (i+1)) ∨
    (0 ≤ fee i ∧ err (i+1) ≤ -fee i)
  lossEnd : log (Z s x⁻¹ n) - n*f x k ≤ B +
    df x k*(∑ i, (cyc.r-cyc.ℓ i)/df x k) + ∑ i ∈ range n, err (i+1)
  start : endpoint 0 ≤ log (Z s x n)
  finish : n*g x k + dg x k*(∑ i, cyc.h i) ≤ endpoint n
  exchange : ∀ i, i < n →
    1.03*gainL i-fee i ≤ slope x k*(endpoint i-endpoint (i+1))

variable {x B p : ℝ} {k n : ℕ} {s : Word}

theorem Chart.estimate (c : Chart x B k n s) (dp : 0 < dg x k) (fp : 0 < df x k) :
    log (Z s x⁻¹ n)-n*f x k-slope x k*(log (Z s x n)-n*g x k) ≤ B := by
  have sp : 0 < slope x k := div_pos fp dp
  have prod : slope x k*dg x k = df x k := div_mul_cancel₀ _ dp.ne'
  have costs := deficit_total n (k+1) c.err c.fee c.gainL c.cyc.a
    c.cyc.ap c.small c.init c.gp c.lossStep
  have steps := sum_le_sum (s:=range n) fun i hi => c.exchange i (mem_range.mp hi)
  have tel : ∑ i ∈ range n, (c.endpoint i - c.endpoint (i+1)) = c.endpoint 0-c.endpoint n := by
    simp_rw [←neg_sub (c.endpoint (_+1)) (c.endpoint _)]
    rw [sum_neg_distrib,sum_range_sub,neg_sub]
  have factor : (∑ i ∈ range n, slope x k*(c.endpoint i-c.endpoint (i+1))) =
      slope x k*(c.endpoint 0-c.endpoint n) := by rw [←mul_sum,tel]
  rw [factor] at steps
  have last := mul_le_mul_of_nonneg_left c.finish sp.le
  rw [mul_add,←mul_assoc _ (dg x k),prod] at last
  have score := mul_le_mul_of_nonneg_left (c.cyc.support dp fp) fp.le
  linarith only [score,last,mul_le_mul_of_nonneg_left c.start sp.le,c.lossEnd,costs,steps]

/-- A bounded error on capped words vanishes under exact concatenation.
    This version explicitly preserves Lad in the premise. -/
theorem fixed_of_charts (xp : 0 < x) (dp : 0 < dg x k) (fp : 0 < df x k)
    (supply : ∀ w n, Lad w → Live w n → Nonempty (Chart x B k n w)) :
    Bridge.Fixed x (f x k) (g x k) (slope x k) := by
  intro w m hw hm _
  by_contra! z
  have pos := sub_pos.mpr z
  obtain ⟨j,hj⟩ := exists_nat_gt (B / (log (Z w x⁻¹ m)-m*f x k-slope x k*(log (Z w x m)-m*g x k)))
  obtain ⟨_,_,v,hv,l,a,c,_⟩ := times_has xp (pack_of xp hw hm) j
  have u := congrArg log a
  have t := congrArg log c
  simp only [gain,inv_inv,log_exp,
    log_mul (pow_pos xp _).ne' (Z_pos l (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos xp _).ne' (Z_pos hm (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos l xp.le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos hm xp.le).ne',
    log_inv,log_pow,Nat.cast_mul] at u t
  obtain ⟨vdata⟩ := supply v _ hv l
  have est := vdata.estimate dp fp
  rw [Nat.cast_mul] at est
  linarith only [est,u,congrArg (slope x k * ·) t,(div_lt_iff₀ pos).mp hj]

/-- Conditional theorem. Constructing the charts for every capped word
    remains necessary before this can be invoked unconditionally. -/
theorem from_charts (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 2 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (supply : ∀ w n, Lad w → Live w n → Nonempty (Chart x B k n w)) :
    exponent p = prediction x k := by
  have xl : 2 ≤ x := le_trans (by exact_mod_cast hk) lo
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have fp : 0 < df x k :=
    sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) kp) (grow (inv_pos.mpr xp) kp))
  exact le_antisymm
    (Bridge.upper hp hp1 odds xl (div_pos fp dp).le (fixed_of_charts xp dp fp supply))
    (AnyWindow.achievable hp hp1 odds hk lo hi)

#print axioms from_charts
end SharpT.Frontier.Nine.Ordering.Support
