import SharpT.Reciprocal

/-! Scalar steps for the strong-signal proof. Separate from the earlier release. -/
noncomputable section
namespace SharpT.Frontier
open Real Reciprocal

def score (a r s u : ℝ) : ℝ := s*(u/r)^a + (1-s)*((1-u)/(1-r))^a
def slope (r s : ℝ) := s/r - (1-s)/(1-r)

variable {a r s u v k : ℝ}

theorem tangent (ha : 1 ≤ a) (hr : 0 < r) (hr1 : r < 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    1 + a*slope r s*(u-r) ≤ score a r s u := by
  have h := sub_pos.mpr hr1
  have l := mul_le_mul_of_nonneg_left (power_line ha (div_nonneg hu hr.le)) hs
  have b := mul_le_mul_of_nonneg_left
    (power_line ha (div_nonneg (sub_nonneg.mpr hu1) h.le)) (sub_nonneg.mpr hs1)
  unfold score slope
  apply le_trans _ (add_le_add l b)
  exact le_of_eq (by field_simp; ring)

theorem margin (ha : 1 ≤ a) (hr : 0 < r) (hr1 : r < 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : exp (a*k) ≤ 1+a*slope r s*(u-r)) :
    1 ≤ exp (-(a*k))*score a r s u := by
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),one_mul]
  exact h.trans (tangent ha hr hr1 hs hs1 hu hu1)

variable {x z c d : ℝ}
theorem window_gap (hz : 0 < z) (hz' : z ≤ 1/2) (_hc : 0 < c)
    (eq : c+z*c^2=1) : c < 1-z^2 := by
  have l : 0 < 1-z^2 := by nlinarith
  have t : z < (1-z^2)^2 := by nlinarith [show 3/4 ≤ 1-z^2 by nlinarith]
  by_contra! e
  have q := pow_le_pow_left₀ l.le e 2
  nlinarith [mul_lt_mul_of_pos_left (t.trans_le q) hz]

theorem split_gaps (hz : 0 < z) (hz' : z ≤ 1/2) (hc : 0 < c)
    (eq : c+z*c^2=1) :
    z/(1+z*(1-z^2)+z) < z*c^2 ∧ z*c^2 < z*(1-z^2)/(1+z*(1-z^2)) := by
  have t := window_gap hz hz' hc eq
  have t1 : 0 < 1-z^2 := hc.trans t
  have id : c*(1+z*c)=1 := by linarith
  have id' : c^2*(1+z*c+z)=1 := by linarith only [eq,congrArg (c * ·) id]
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [congrArg (z * ·) id',mul_lt_mul_of_pos_left t
      (show 0 < z^2*c^2 by positivity)]
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [congrArg (fun w => z*(1-z^2)*w) eq,
      mul_lt_mul_of_pos_left t (mul_pos hz hc)]

theorem slope_signs (hx : 2 ≤ x) (hz : 0 < z) (hxz : x*z=1)
    (hc : 0 < c) (hd : 0 < d) (e : c+z*c^2=1) (e' : d+x*d^2=1)
    (h : c < x*d) :
    0 < slope (z*c^2) (x*d^2) ∧ slope ((1+x)*(z*c^2)) ((1+x)*d^2) < 0 := by
  have xp : 0 < x := by linarith
  have w : 1-z*c^2=c := by linarith
  have w' : 1-x*d^2=d := by linarith
  have s : 1-(1+x)*(z*c^2)=c*(z*c^2) := by
    linarith only [e,congrArg (c * ·) e,congrArg (c^2 * ·) hxz]
  have s' : 1-(1+x)*d^2=x*d^3 := by linarith only [e',congrArg (d * ·) e']
  have z1 : z < 1 := by nlinarith
  unfold slope
  rw [w,w',s,s']
  constructor
  · rw [sub_pos,div_lt_div_iff₀ hc (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left (show z*c < x*d by nlinarith) (mul_pos hc hd)]
  · rw [sub_neg,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h (show 0 < (1+x)*d^2*z*c^2 by positivity)]

theorem strict_drop {D f g b : ℝ} (h : g < D) (hb : b < f/g) (hg : 0 < g) :
    (D+f+b*(D-g))/2 < D/2*(1+f/g) := by
  have t := mul_lt_mul_of_pos_right hb (sub_pos.mpr h)
  rw [mul_sub (f/g),div_mul_cancel₀ f hg.ne'] at t
  linarith

theorem strong_root (hx : 2 < x) : log (Grade.R x) < log x := by
  have h : 0 < x := by linarith
  apply log_lt_log (Grade.R_pos h)
  by_contra! e
  have v := mul_nonneg (sub_nonneg.mpr e)
    (show 0 ≤ Grade.R x+x-1 by linarith [Grade.R_gt h])
  nlinarith [Grade.R_eq h]

theorem choose_tilt {f g m : ℝ} (hf : 0 < f) (hg : f < g) (hm : 0 < m) :
    let a₀ := g/f
    let A := (g + log (1+a₀*m))/f
    let K := f-g/A
    1 < A ∧ 0 < K ∧ 1/A < f/g ∧ exp (A*K) ≤ 1+A*m := by
  intro a₀ A K
  have h0 : 1 < a₀ := (one_lt_div hf).mpr hg
  have m0 := mul_pos (zero_lt_one.trans h0) hm
  have p := log_pos (show 1 < 1+a₀*m by linarith)
  have t : a₀ < A := by
    unfold A a₀
    exact div_lt_div_of_pos_right (by linarith) hf
  have hA := h0.trans t
  have pos := zero_lt_one.trans hA
  have g0 := hf.trans hg
  have e : A*K = log (1+a₀*m) := by
    unfold K
    rw [mul_sub,mul_div_cancel₀ _ pos.ne',show A*f = g+log (1+a₀*m) from div_mul_cancel₀ _ hf.ne']
    ring
  refine ⟨hA, pos_of_mul_pos_right (show 0 < A*K by rwa [e]) pos.le,?_,?_⟩
  · rw [div_lt_div_iff₀ pos g0,one_mul,mul_comm]
    exact (div_lt_iff₀ hf).mp t
  · rw [e,exp_log (by linarith)]
    linarith [mul_lt_mul_of_pos_right t hm]

/-- Pass from the tree inequality to a bound on the ratio of visit counts.
    T and M denote logs at the two roots. -/
theorem visit_bound {Tz Tx Mz Mx K D n b : ℝ} (hb : 0 ≤ b)
    (tree : Tz ≤ (n+1)*K + (1-b)*(n*D+Mz) + b*Tx)
    (change : Mx ≤ Mz + 2*n*D) :
    Tz-Mz-b*(Tx-Mx) ≤ K + n*(K+(1+b)*D) := by
  linarith only [tree,mul_le_mul_of_nonneg_left change hb]

#print axioms choose_tilt
#print axioms visit_bound
#print axioms tangent
#print axioms margin
#print axioms split_gaps
#print axioms slope_signs
#print axioms strict_drop
#print axioms strong_root
end SharpT.Frontier
