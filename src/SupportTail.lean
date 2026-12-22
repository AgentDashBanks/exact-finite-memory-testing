import SupportTailWeight
import SupportPayments
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

def TailOrder (x : ℝ) (k : ℕ) : Prop :=
  let w := tailW k x
  let r := rho w (mixed w (tiltE k x) len)
  (∀ i, i+1 < k → r (i+1) ≤ r i) ∧ 1/(20*(k:ℝ)) ≤ r (k-1)

lemma tail_remaining (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (test : TailOrder x k) : Remaining x k := by
  have lb : (200:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  obtain ⟨wp,w0,wz⟩ := weight_sign hk xp
  have band := band_of_coefficients (by omega : 11 ≤ k) lo (tailW k x) wp
    ⟨by linarith only [(gap_scale hk lo hi).1],wz,tail_cap hk lo hi,test⟩
  intro n inst u bit t tp v vp law
  have r := periodic_variation hk lo hi tp v vp u law
  have p (i : Fin n) := (reverse_strip tp v vp u law 0 i).1
  refine ⟨?_,?_,band_spectrum xp kp t v u bit _ wp w0 band ?_⟩
  · intro i _ m mp mk
    have pos := factorY_pos (k+2) tp v vp i
    dsimp only
    rw [history_window _ tp v i k (by omega),history_window _ tp v i m (by omega),
      mul_div_mul_left _ _ pos.ne']
    exact short_payment hk lo hi (r i) (p i) mp mk
  · intro i _
    have pos := factorY_pos (k+2) tp v vp i
    dsimp only
    rw [history_window _ tp v i (k+1) (by omega),history_entry _ tp v i (k+2) le_rfl,
      mul_left_comm (1/(1+x)),mul_div_mul_left _ _ pos.ne']
    exact long_payment hk lo hi (r i) (p i)
  intro i j
  rw [history_log tp dp v vp u bit]
  by_cases h : j.val < k
  · exact Or.inr (weight_local hk lo hi (r i) (p i) j h _ (by unfold sizes;split <;> simp))
  exact Or.inl (by simp [tailW,h])

theorem from_tail_order {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 200 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (test : TailOrder x k) : exponent p = prediction x k :=
  from_spectrum hp hp1 odds (by omega) lo hi (tail_remaining hk lo hi test)

end SharpT.Frontier.Nine.Ordering.Support
