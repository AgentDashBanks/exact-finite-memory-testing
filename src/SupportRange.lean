import SupportExact
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}

open Filter Topology

lemma L_one (xp : 0 < x) : L x 1 = 1 := by
  simpa [AnyWindow.total] using (specL xp (by decide : 0 < 1)).2.symm

lemma L_two (xp : 0 < x) : L x 2 = Grade.R x := by
  have p := lp xp (by decide : 0 < 2)
  have e := (specL xp (by decide : 0 < 2)).2
  rw [show 2 = 1+1 from rfl,split_total,show AnyWindow.total x (L x (1+1)) 1 = 1 by
    simp [AnyWindow.total],mul_one] at e
  have r := R_eq xp
  have a := R_gt xp
  have b : (L x 2)^2 = L x 2+x := by
    have u : 1+x/L x 2 = L x 2 := e
    field_simp at u
    linarith
  apply sub_eq_zero.mp
  have u : (L x 2-Grade.R x)*(L x 2+Grade.R x-1)=0 := by nlinarith
  exact (mul_eq_zero.mp u).resolve_right (by linarith)

lemma first_prediction (xp : 0 < x) : prediction x 1 = rate x := by
  unfold prediction rate
  rw [L_one xp,L_one (inv_pos.mpr xp),L_two xp,L_two (inv_pos.mpr xp),log_one]
  ring

theorem high_limit {p : ℝ} (hp : 200/201 ≤ p) (hp1 : p < 1) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop
      (𝓝 (prediction (p/(1-p)) ⌊p/(1-p)⌋₊)) := by
  rw [←high_accuracy hp hp1]
  have b : 0 < 1-p := by linarith
  exact machine_limit (by linarith) hp1 (div_mul_cancel₀ p b.ne')
    ((le_div_iff₀ b).mpr (by linarith))

def MiddleInput (x : ℝ) (k : ℕ) : Prop :=
  if k < 4 then Bridge.Fixed x (f x k) (g x k) (slope x k) else FiniteTests x k

theorem middle_sufficient {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 2 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) (cert : MiddleInput x k) :
    exponent p = prediction x k := by
  unfold MiddleInput at cert
  split at cert
  · have xl : 2 ≤ x := le_trans (by exact_mod_cast hk : (2:ℝ) ≤ k) lo
    have xp : 0 < x := by linarith
    have kp : 0 < k := by omega
    have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
    have fp : 0 < df x k :=
      sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) kp) (grow (inv_pos.mpr xp) kp))
    refine le_antisymm ?_ (AnyWindow.achievable hp hp1 odds (by omega) lo hi)
    exact Bridge.upper hp hp1 odds xl (show 0 ≤ slope x k from (div_pos fp dp).le) cert
  exact from_finite hp hp1 odds (by omega) lo hi cert

theorem full_if_middle
    (mid : ∀ k : ℕ, 2 ≤ k → k < 200 → ∀ x : ℝ, k ≤ x → x < (k:ℝ)+1 → MiddleInput x k)
    {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  let x := p/(1-p)
  let k := ⌊x⌋₊
  have b : 0 < 1-p := by linarith
  have xp : 1 < x := (one_lt_div b).mpr (by linarith)
  have kl : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have ku : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have o : x*(1-p)=p := div_mul_cancel₀ p b.ne'
  change exponent p = prediction x k
  by_cases h : 2 ≤ k
  · by_cases u : 200 ≤ k
    · exact tail_exact hp hp1 o u kl ku.le
    exact middle_sufficient hp hp1 o h kl ku.le (mid k h (by omega) x kl ku)
  have a : 1 ≤ k := Nat.le_floor (by norm_num;exact xp.le)
  have t : k = 1 := by omega
  rw [t,first_prediction (by linarith)]
  apply rate_exact hp
  rw [t,Nat.cast_one] at ku
  unfold x at ku
  rw [div_lt_iff₀ b] at ku
  linarith

end SharpT.Frontier.Nine.Ordering.Support
