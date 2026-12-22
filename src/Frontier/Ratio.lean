import Frontier.Tree
import SharpT.Exact
noncomputable section
namespace SharpT.Graph
open Real Finset Frontier
def price (x b C : ℝ) := log C + (1+b)*log x
variable {x b C : ℝ} {G : Graph} {t m : ℕ}

lemma price_nn (law : Law x b C) : 0 ≤ price x b C := by
  have := law.bp
  exact add_nonneg (log_nonneg law.cl) (mul_nonneg (by positivity) (log_nonneg (by linarith [law.x2])))

lemma ratio_precise (law : Law x b C) (ht : t ∈ G.V) (hm : m ∈ G.V)
    (tr : (G.trees m).Nonempty) (con : G.Conn t m) :
    G.Pw t x⁻¹ / G.Pw m x⁻¹ ≤ exp (log C + (G.V.card-1:ℝ)*price x b C)*(G.Pw t x / G.Pw m x)^b := by
  have xl : 1 ≤ x := by linarith [law.x2]
  have xp : 0 < x := by linarith
  have cp := zero_lt_one.trans_le law.cl
  have bp := law.bp
  have mz : 0 < G.Pw m x⁻¹ := sum_pos (fun _ _ => by positivity) tr
  have mx : 0 < G.Pw m x := sum_pos (fun _ _ => by positivity) tr
  by_cases hT : (G.trees t).Nonempty
  · have tz : 0 < G.Pw t x⁻¹ := sum_pos (fun _ _ => by positivity) hT
    have tx : 0 < G.Pw t x := sum_pos (fun _ _ => by positivity) hT
    have h := (PowerProof.claim _ G rfl t m ht hm hT con).2 law
    have l := log_le_log tz h
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow tx,log_rpow (by positivity),log_mul (by positivity) mz.ne',log_pow] at l
    have ch : G.Pw m x ≤ x^(2*(G.V.card-1))*G.Pw m x⁻¹ := by
      unfold Pw
      rw [mul_sum]
      apply sum_le_sum
      intro S hS
      have ck := card_le_card (mem_trees.mp hS).1
      rw [card_erase_of_mem hm] at ck
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_right₀ xl (by omega)
    have d := log_le_log mx ch
    rw [log_mul (by positivity) mz.ne',log_pow,Nat.cast_mul,Nat.cast_ofNat] at d
    have c : 1 ≤ G.V.card := card_pos.mpr ⟨m,hm⟩
    rw [Nat.cast_sub c,Nat.cast_one] at d l
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div tz.ne' mz.ne',log_mul (by positivity) (by positivity),log_exp,
      log_rpow (by positivity),log_div tx.ne' mx.ne',price]
    linarith only [l,mul_le_mul_of_nonneg_left d bp.le]
  · simp [Pw,not_nonempty_iff_eq_empty.mp hT,zero_rpow bp.ne']
lemma ratio_bound (law : Law x b C) (ht : t ∈ G.V) (hm : m ∈ G.V)
    (tr : (G.trees m).Nonempty) (con : G.Conn t m) :
    G.Pw t x⁻¹ / G.Pw m x⁻¹ ≤ exp (G.V.card*price x b C)*(G.Pw t x / G.Pw m x)^b := by
  have xp : 0 < x := by linarith [law.x2]
  apply (ratio_precise law ht hm tr con).trans
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg
    (div_nonneg (G.Pw_nonneg t xp.le) (G.Pw_nonneg m xp.le)) _)
  apply exp_le_exp.mpr
  have h := mul_nonneg (show 0 ≤ 1+b by linarith [law.bp]) (log_nonneg (by linarith [law.x2] : 1 ≤ x))
  unfold price
  linarith
end SharpT.Graph
