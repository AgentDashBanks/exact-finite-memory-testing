import SupportLocal
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 2800000

lemma sine_chord {x y : ℝ} (xp : 0 ≤ x) (le : x ≤ y) (yh : y ≤ π) :
    x*sin y ≤ y*sin x := by
  have conc : ConcaveOn ℝ (Set.Icc 0 π) sin := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=cos) (f'':=fun t => -sin t)
      (convex_Icc _ _) continuous_sin.continuousOn
    · exact fun x _ => (hasDerivAt_sin x).hasDerivWithinAt
    · exact fun x _ => (hasDerivAt_cos x).hasDerivWithinAt
    · exact fun x hx => neg_nonpos.mpr (sin_nonneg_of_mem_Icc (interior_subset hx))
  rcases (xp.trans le).eq_or_lt with h|h
  · rw [←h];simp
  have b : x/y ≤ 1 := (div_le_one h).mpr le
  have e := conc.2 (show y ∈ Set.Icc 0 π from ⟨h.le,yh⟩)
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (div_nonneg xp h.le) (sub_nonneg.mpr b) (show x/y + (1-x/y) = 1 by ring)
  simp only [smul_eq_mul,sin_zero,mul_zero,add_zero,div_mul_cancel₀ _ h.ne'] at e
  rw [div_mul_eq_mul_div,div_le_iff₀ h] at e
  linarith only [e]

lemma sin_line {x : ℝ} (xp : 0 ≤ x) (hi : x ≤ π/2) : 2*x ≤ π*sin x := by
  have a := sine_chord xp hi (by linarith [pi_pos])
  rw [sin_pi_div_two] at a
  linarith

lemma sin_upper (x : ℝ) (xp : 0 ≤ x) : sin x ≤ x := by
  have h : Monotone (fun s : ℝ => s-sin s) :=
    monotone_of_hasDerivAt_nonneg (f':=fun s => 1-cos s)
      (fun s => (hasDerivAt_id' s).sub (hasDerivAt_sin s)) (fun s => sub_nonneg.mpr (cos_le_one s))
  have a := h xp
  simpa [sub_nonneg] using a

def trigLoss (θ a : ℝ) := 1-cos (a*θ)
def residual (θ L a : ℝ) := L^2*trigLoss θ a - a^2*trigLoss θ L

lemma half_loss (θ a : ℝ) : trigLoss θ a = 2*sin (a*θ/2)^2 := by
  have h := cos_two_mul' (a*θ/2)
  rw [show 2*(a*θ/2) = a*θ by ring] at h
  unfold trigLoss
  linarith only [h,sin_sq_add_cos_sq (a*θ/2)]

lemma loss_upper {a θ : ℝ} (ap : 0 ≤ a) (tp : 0 ≤ θ) :
    trigLoss θ a ≤ a^2*θ^2/2 := by
  let t := a*θ/2
  have p : 0 ≤ t := by unfold t;positivity
  have h : |sin t| ≤ t := by
    rcases le_total t π with e|e
    · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi p e)]
      exact sin_upper t p
    · have v := sin_upper _ pi_div_two_pos.le
      rw [sin_pi_div_two] at v
      exact (abs_sin_le_one t).trans (by linarith)
  rw [half_loss]
  have g := sq_le_sq.mpr (show |sin t| ≤ |t| by rwa [abs_of_nonneg p])
  unfold t at g
  linarith only [g]

lemma residual_low {θ L a : ℝ} (tp : 0 < θ) (ap : 0 ≤ a) (al : a ≤ L)
    (low : L*θ ≤ 2*π) : 0 ≤ residual θ L a := by
  have le := mul_le_mul_of_nonneg_right al tp.le
  have e := sine_chord (show 0 ≤ a*θ/2 by positivity)
    (show a*θ/2 ≤ L*θ/2 by linarith) (by linarith)
  have q : a*sin (L*θ/2) ≤ L*sin (a*θ/2) := by
    apply le_of_mul_le_mul_left _ tp
    linarith only [e]
  have p := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ L*θ/2 by
    have := ap.trans al; positivity) (by linarith)
  have b := pow_le_pow_left₀ (mul_nonneg ap p) q 2
  unfold residual
  rw [half_loss,half_loss]
  linarith only [b]

lemma residual_slow_charge {θ L a : ℝ} (tp : 0 < θ) (ap : 0 ≤ a)
    (le : 2*a ≤ L) (low : L*θ ≤ 2*π) :
    a^2*(L*θ)^4/512 ≤ residual θ L a := by
  have lp : 0 ≤ L := by linarith
  let y := L*θ/4
  have yp : 0 ≤ y := by unfold y; positivity
  have yh : y ≤ π/2 := by unfold y; linarith
  have sy := sin_nonneg_of_nonneg_of_le_pi yp (by linarith [pi_pos])
  have lin : L*θ/8 ≤ sin y := by
    have b := sin_line yp yh
    have c := mul_le_mul_of_nonneg_right pi_le_four sy
    unfold y at *
    linarith only [b,c]
  have e := sine_chord (show 0 ≤ a*θ/2 by positivity)
    (show a*θ/2 ≤ y by unfold y;linarith only [mul_le_mul_of_nonneg_right le tp.le])
    (by linarith [pi_pos])
  have cmp : 2*a*sin y ≤ L*sin (a*θ/2) := by
    apply le_of_mul_le_mul_left _ tp
    unfold y at *
    linarith only [e]
  have sq := pow_le_pow_left₀ (by positivity) cmp 2
  have fourth := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lin 4)
    (sq_nonneg a)
  unfold residual
  rw [half_loss,half_loss,show L*θ/2=2*y by unfold y;ring,sin_two_mul]
  have id := congrArg (fun z => a^2*sin y^2*z) (sin_sq_add_cos_sq y)
  dsimp only at id
  linarith only [sq,fourth,id]

lemma residual_fast_small {θ L a : ℝ} (tp : 0 < θ) (ap : 0 ≤ a)
    (lp : 0 ≤ L) (le : a*θ ≤ π) (high : 2*π ≤ L*θ) :
    0 ≤ residual θ L a := by
  have h := sin_line (show 0 ≤ a*θ/2 by positivity) (by linarith)
  have b : a ≤ L*sin (a*θ/2) := by
    apply le_of_mul_le_mul_left _ pi_pos
    linarith only [mul_le_mul_of_nonneg_left h lp,mul_le_mul_of_nonneg_left high ap,
      mul_nonneg ap pi_pos.le]
  have s := pow_le_pow_left₀ ap b 2
  unfold residual
  rw [half_loss]
  have z : trigLoss θ L ≤ 2 := by unfold trigLoss;linarith [neg_one_le_cos (L*θ)]
  linarith only [s,mul_le_mul_of_nonneg_left z (sq_nonneg a)]
end SharpT.Frontier.Nine.Ordering.Support
