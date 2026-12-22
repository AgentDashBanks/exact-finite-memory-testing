import SupportExchange

noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 2500000

/-- Remaining purely binary statement. No unrestricted block, endpoint
    polynomial, hull or machine appears in it. -/
def BinaryBound (x : ℝ) (k : ℕ) : Prop :=
  let q := 1/(1+x)
  let a := (1-q)*q^k
  ∀ (n : ℕ) [NeZero n] (u : Fin n → ℝ), (∀ i, u i = 0 ∨ u i = 1) →
    ∃ Y : ℕ → ℝ, Profile x k n u Y ∧
      dg x k * ((∑ i, u i) + a*(1.04-q)*changes (back n) k u) ≤
      log (Y (k+2+n)) + n*log x - n*g x k

theorem binary_to_large {x : ℝ} {k : ℕ} (xp : 0 < x) (kp : 0 < k)
    (bound : BinaryBound x k) : LargeBound x k := by
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have fp : 0 < df x k :=
    sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) kp) (grow (inv_pos.mpr xp) kp))
  have sp : 0 ≤ slope x k := (div_pos fp dp).le
  have prod : slope x k*dg x k = df x k := div_mul_cancel₀ _ dp.ne'
  let q := 1/(1+x)
  let p := 1-q
  let a := p*q^k
  refine ⟨0,?_⟩
  intro s n inst hs live
  have bit (j : Fin n) : bitAt s k j = 0 ∨ bitAt s k j = 1 := by
    unfold bitAt; split <;> simp
  obtain ⟨Y,prof,top⟩ := bound n (bitAt s k) bit
  change dg x k*baseScore s n k a q ≤ _ at top
  have ex (m : ℕ) := splice_exists xp live prof.pos (by omega : 0 < k+2) m
  choose A laws using ex
  let N := k+2+n
  have original : log (A 0 N) ≤ log (Z s x n) - n*log x := by
    have v := log_le_log ((laws 0).positive N le_rfl) ((laws 0).initial xp hs prof.start)
    rw [log_div (Z_pos live xp.le).ne' (pow_pos xp n).ne',log_pow] at v
    exact v
  have stop : A n N = Y N := (laws n).prefixEq N le_rfl
  have localBill (i : ℕ) (hi : i ∈ range n) :
      1.03*credit q a k (s (i+1))-fee p q a k (s (i+1)) ≤
      slope x k*(log (A i N)-log (A (i+1) N)) :=
    exchange_step (laws i) (laws (i+1)) xp sp live (mem_range.mp hi) prof
  have all := sum_le_sum (s:=range n) localBill
  have tel : (∑ i ∈ range n, (log (A i N)-log (A (i+1) N))) =
      log (A 0 N)-log (A n N) := by
    simp_rw [←neg_sub (log (A (_+1) N)) (log (A _ N))]
    rw [sum_neg_distrib,sum_range_sub (fun i => log (A i N)),neg_sub]
  have billBound : bill s n k p q a ≤ slope x k*(log (A 0 N)-log (Y N)) := by
    unfold bill
    apply all.trans
    rw [←mul_sum,tel,stop]
  have mix := mul_le_mul_of_nonneg_left top sp
  rw [←mul_assoc,prod] at mix
  change df x k*baseScore s n k a q ≤ slope x k*(log (Y N)+n*log x-n*g x k) at mix
  change df x k*baseScore s n k a q + bill s n k p q a ≤
    slope x k*(log (Z s x n)-n*g x k)+0
  linarith only [billBound,mix,mul_le_mul_of_nonneg_left original sp]

/-- The reduction back to the machine problem. The remaining premise
    consists solely of inequalities for binary window histories. -/
theorem from_binary {p x : ℝ} {k : ℕ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (binary : BinaryBound x k) :
    exponent p = prediction x k := by
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  exact from_large hp hp1 odds hk lo hi
    (binary_to_large (by linarith) (by omega) binary)

#print axioms from_binary
end SharpT.Frontier.Nine.Ordering.Support
