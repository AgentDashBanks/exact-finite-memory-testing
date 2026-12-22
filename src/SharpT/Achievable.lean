import SharpT.Counter
import SharpT.Roots

/-! Graded counter lower bound for the exact OPT and liminf in Ergodic. -/
noncomputable section
namespace SharpT.Grade
open Real Filter

lemma small_wave {x : ℝ} (hx : 1 < x) {m L : ℕ} (hm : m ≤ L)
    (hb : (m:ℝ)*log (R x) ≤ L*log x) :
    0 < slow m x⁻¹ (x⁻¹*R x) L ∧ slow m x⁻¹ (x⁻¹*R x) L ≤ 2*((L:ℝ)+1) := by
  have h : 0 < x := by linarith
  have z := inv_pos.mpr h
  have a := R_pos h
  have pos := wave_pos z (mul_pos z a) m L
  have w := wave_log z a hm
  rw [log_inv] at w
  have k : wave m x⁻¹ (x⁻¹*R x) L ≤ 1 := by
    by_contra! hn
    linarith [log_pos hn]
  have l : (0:ℝ) ≤ L := by positivity
  unfold slow high
  split <;> constructor <;> nlinarith

lemma rate_pos {x : ℝ} (hx : 1 < x) : 0 < rate x := by
  have h : 0 < x := by linarith
  exact mul_pos (half_pos (log_pos hx))
    (add_pos zero_lt_one (div_pos (log_pos (R_gt (inv_pos.mpr h))) (log_pos (R_gt h))))

def cost (x p : ℝ) := 3 * rate x + log (R x⁻¹) + log (x * R x⁻¹) - log p

theorem graded_finite {p x : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hx : 1 < x) (h2 : x ≤ 2) (e : (1-p)*x=p) (N : ℕ) (hn : 2 ≤ N) :
    N * rate x - cost x p - log (2 * N) ≤ -log (OPT p N) := by
  let L := N/2-1
  have large : 2*(L+1) ≤ N := by unfold L; omega
  have close : N ≤ 2*L+3 := by unfold L; omega
  obtain ⟨m,hm,hb,ha⟩ := cutoff hx h2 L
  have h : 0 < x := by linarith
  have z := inv_pos.mpr h
  have a := R_pos z
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have hi : p*x⁻¹ = 1-p := by rw [← mul_inv_cancel_right₀ h.ne' (1-p), e]
  have ga : 1 ≤ x * R x⁻¹ := one_le_mul_of_one_le_of_one_le hx.le (R_gt z).le
  have gb : 1 ≤ x⁻¹ * R x := by
    rw [← div_eq_inv_mul, one_le_div h]
    exact R_ge hx h2
  have A := wave_pos h (mul_pos h a) m L
  obtain ⟨B,B'⟩ := small_wave hx hm hb
  have ca := right_profile hp0 (show 1-p ≤ 1 by linarith) ga e (root_id h e) m
  have rr := root_id z hi
  rw [inv_inv] at rr
  have cb := wrong_profile hp0 hq (show 1-p ≤ p by linarith) z gb hi rr m
  have opt := attain _ _ L large hp hp1 (zero_le_one.trans ga) A B.le ca cb
  have optpos := lt_of_lt_of_le (exp_pos _) (OPT_ge hp hp1 (show 1 ≤ N by omega))
  have k := log_le_log optpos opt
  rw [log_div (mul_pos (mul_pos h a) B).ne' (mul_pos hp0 A).ne',
      log_mul (mul_pos h a).ne' B.ne', log_mul hp0.ne' A.ne',wave_log h a hm] at k
  have bN : 2*((L:ℝ)+1) ≤ 2*(N:ℝ) := by exact_mod_cast (show 2*(L+1) ≤ 2*N by omega)
  have logB := log_le_log B (B'.trans bN)
  have rN : (N:ℝ) ≤ 2*(L:ℝ)+3 := by exact_mod_cast close
  unfold cost
  linarith [mul_le_mul_of_nonneg_right rN (rate_pos hx).le]

def exponent (p : ℝ) := liminf (fun N : ℕ => -log (OPT p N) / N) atTop

/-- The matching graded-counter rate holds for every 1/2 < p ≤ 2/3. -/
theorem graded_le {p : ℝ} (hp : 1/2 < p) (hp2 : p ≤ 2/3) :
    rate (p/(1-p)) ≤ exponent p := by
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1-p := by linarith
  set x := p/(1-p)
  have hx : 1 < x := (one_lt_div hq).mpr (by linarith)
  have h2 : x ≤ 2 := (div_le_iff₀ hq).mpr (by linarith)
  have e : (1-p)*x=p := mul_div_cancel₀ _ hq.ne'
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le
  · exact isCoboundedUnder_ge_of_eventually_le atTop (Edet_eventually hp hp1 hε)
  have hlog := isLittleO_log_id_atTop.bound (show 0 < ε/4 by linarith)
  have h2N : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [h2N.eventually hlog, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*cost x p / ε)] with N hl hn hc
  have npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [Real.norm_eq_abs,id] at hl
  have hl' : log (2 * N) ≤ ε / 4 * (2 * N) := by
    calc log (2 * (N:ℝ)) ≤ |log (2 * N)| := le_abs_self _
      _ ≤ ε / 4 * |2 * (N:ℝ)| := hl
      _ = ε / 4 * (2 * N) := by rw [abs_of_pos (by linarith)]
  apply (le_div_iff₀ npos).mpr
  linarith [graded_finite hp hp1 hx h2 e N hn, (div_le_iff₀ hε).mp hc]

end SharpT.Grade
