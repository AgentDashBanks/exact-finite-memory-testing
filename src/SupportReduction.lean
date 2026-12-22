import SupportEnvelope

noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Grade AnyWindow
set_option maxHeartbeats 2200000

/-- Only the large endpoint of the original word occurs here.
    The allowance K is independent of the word and its length. -/
def LargeBound (x : ℝ) (k : ℕ) : Prop :=
  let q := 1/(1+x)
  let p := 1-q
  let a := p*q^k
  ∃ K : ℝ, ∀ (s : Word) (n : ℕ) [NeZero n], Lad s → Live s n →
    df x k*baseScore s n k a q + bill s n k p q a ≤
    slope x k * (log (Z s x n)-n*g x k) + K

/-- A uniform additive allowance vanishes by repeating a capped word.
    We require a bound only for positive lengths. -/
lemma repeat_bound {x α β t K : ℝ} (xp : 0 < x)
    (bound : ∀ w n, Lad w → Live w n → 0 < n →
      log (Z w x⁻¹ n)-n*α-t*(log (Z w x n)-n*β) ≤ K) :
    Bridge.Fixed x α β t := by
  intro w m hw hm hm0
  by_contra! z
  have pos := sub_pos.mpr z
  obtain ⟨j,hj⟩ := exists_nat_gt (|K| / (log (Z w x⁻¹ m)-m*α-t*(log (Z w x m)-m*β)))
  have jp : 0 < j := by
    have p := lt_of_le_of_lt (div_nonneg (abs_nonneg K) pos.le) hj
    exact_mod_cast p
  obtain ⟨_,_,v,hv,l,a,c,_⟩ := times_has xp (pack_of xp hw hm) j
  have u := congrArg log a
  have v0 := congrArg log c
  simp only [gain,inv_inv,log_exp,
    log_mul (pow_pos xp _).ne' (Z_pos l (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos xp _).ne' (Z_pos hm (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos l xp.le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos hm xp.le).ne',
    log_inv,log_pow,Nat.cast_mul] at u v0
  have est := bound _ _ hv l (Nat.mul_pos jp hm0)
  rw [Nat.cast_mul] at est
  linarith only [est,le_abs_self K,u,congrArg (t * ·) v0,(div_lt_iff₀ pos).mp hj]

/-- A sufficient condition for the original optimum, including integer
    endpoints. This is an implication. LargeBound remains to be proved. -/
theorem from_large {p x : ℝ} {k : ℕ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (large : LargeBound x k) :
    exponent p = prediction x k := by
  have xl : 2 ≤ x := le_trans (by exact_mod_cast (show 2 ≤ k by omega)) lo
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have fp : 0 < df x k :=
    sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) kp) (grow (inv_pos.mpr xp) kp))
  refine le_antisymm ?_ (AnyWindow.achievable hp hp1 odds (by omega) lo hi)
  change exponent p ≤ Bridge.value x (f x k) (g x k) (slope x k)
  apply Bridge.upper hp hp1 odds xl (show 0 ≤ slope x k from (div_pos fp dp).le)
  let q := 1/(1+x)
  let a := (1-q)*q^k
  obtain ⟨K,hK⟩ := large
  apply repeat_bound xp (K:=K+1.03*((k:ℝ)+1)*a)
  intro w n hw hn hn0
  letI : NeZero n := ⟨hn0.ne'⟩
  have h := small_envelope w k hk hw hn x lo
  dsimp only at h
  unfold a q
  linarith only [h,hK w n hw hn]

#print axioms small_envelope
#print axioms from_large
end SharpT.Frontier.Nine.Ordering.Support
