import SupportBeta
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
open Real Finset Grade AnyWindow Middle
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
variable {k i : ℕ} {a b l u t x : ℝ}


def root (k : ℕ) (t : ℝ) := exp t/L (exp t) k
def A (k : ℕ) (x : ℝ) := ∑ i ∈ range k, x^i
def B (k : ℕ) (x : ℝ) := ∑ i ∈ range k, x^i * (↑(i+1:ℕ):ℝ)
def C (k : ℕ) (x : ℝ) := ∑ i ∈ range k, x^i * (↑(i+1:ℕ):ℝ)^2
def V (k : ℕ) (x : ℝ) := (C k x*A k x-(B k x)^2)*A k x

lemma identities (kp : 0 < k) (t : ℝ) :
    let x := root k t
    0 < B k x ∧ speed k t = 1-A k x/B k x ∧ accel k t = V k x/(B k x)^3 := by
  let x := root k t
  have xp : 0 < x := div_pos (exp_pos _) (lp (exp_pos _) kp)
  have h : x*A k x = exp t := by
    rw [A,mul_sum,←power_total (exp_pos t) kp]
    exact sum_congr rfl fun i _ => (pow_succ' x i).symm
  have ap : 0 < A k x := pos_of_mul_pos_right (h.symm ▸ exp_pos t : 0 < x*A k x) xp.le
  have f (i : ℕ) : atom k i t = x^i/A k x := by
    have e : atom k i t = x^(i+1)/exp t := by
      rw [atom,curve,exp_sub,exp_nat_mul,exp_sub,exp_log (lp (exp_pos _) kp)]
      rfl
    rw [e,←h,pow_succ']
    field_simp
    ring
  have m : mean k t = B k x/A k x := by
    simp only [mean,f,B,div_mul_eq_mul_div,←sum_div]
  have n : secondMoment k t = C k x/A k x := by
    simp only [secondMoment,f,C,div_mul_eq_mul_div,←sum_div]
  have bp : 0 < B k x := by
    have y := mean_one kp t
    rw [m,le_div_iff₀ ap] at y
    linarith
  refine ⟨bp,?_,?_⟩
  · rw [speed,m,one_div,inv_div]
  change accel k t = V k x / B k x ^ 3
  rw [accel,m,n,V]
  field_simp
  <;> ring

def Bounds (k : ℕ) (z s v p q : ℝ) :=
  0 ≤ (1-s)*B k z-A k z ∧ 0 ≤ A k z-(1-v)*B k z ∧
  0 ≤ V k z-p*B k z^3 ∧ 0 ≤ q*B k z^3-V k z

lemma box {s v p q : ℝ} (kp : 0 < k) (h : Bounds k (root k t) s v p q) :
    s ≤ speed k t ∧ speed k t ≤ v ∧ p ≤ accel k t ∧ accel k t ≤ q := by
  obtain ⟨bp,d,e⟩ := identities kp t
  obtain ⟨h1,h2,h3,h4⟩ := h
  rw [d,e,le_sub_comm,sub_le_comm,div_le_iff₀ bp,le_div_iff₀ bp,
      le_div_iff₀ (pow_pos bp 3),div_le_iff₀ (pow_pos bp 3)]
  exact ⟨sub_nonneg.mp h1,sub_nonneg.mp h2,sub_nonneg.mp h3,sub_nonneg.mp h4⟩

lemma normroot (kp : 0 < k) (al : 0 ≤ a) (bl : 0 ≤ b)
    (lo : mass k a ≤ exp t) (hi : exp t < mass k b) :
    ∃ u : ℝ, 0 ≤ u ∧ root k t = (a+b*u)/(1+u) := by
  have h : mass k (root k t) = exp t := power_total (exp_pos _) kp
  have p : 0 ≤ root k t := (div_pos (exp_pos _) (lp (exp_pos _) kp)).le
  have e := compare_mass kp al p (lo.trans h.ge)
  have f := compare_mass kp p bl (h.le.trans hi.le)
  have d : 0 < b-root k t := sub_pos.mpr (lt_of_le_of_ne f (by
    intro eq
    rw [eq] at h
    exact hi.ne h.symm))
  refine ⟨(root k t-a)/(b-root k t),div_nonneg (sub_nonneg.mpr e) d.le,?_⟩
  rw [eq_div_iff (by have := div_nonneg (sub_nonneg.mpr e) d.le; positivity)]
  field_simp
  ring


lemma rescale {d s v p q e f g : ℝ} (hd : 0 < d) (hA : d*A k x = e)
    (hB : d*B k x = f) (hC : d*C k x = g)
    (h : 0 ≤ (1-s)*f-e ∧ 0 ≤ e-(1-v)*f ∧
      0 ≤ (g*e-f^2)*e-p*f^3 ∧ 0 ≤ q*f^3-(g*e-f^2)*e) :
    Bounds k x s v p q := by
  rw [←hA,←hB,←hC] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  unfold Bounds V
  refine ⟨nonneg_of_mul_nonneg_right ?_ hd,nonneg_of_mul_nonneg_right ?_ hd,
    nonneg_of_mul_nonneg_right ?_ (pow_pos hd 3),nonneg_of_mul_nonneg_right ?_ (pow_pos hd 3)⟩
  · linarith only [h1]
  · linarith only [h2]
  · linarith only [h3]
  · linarith only [h4]

lemma estimate0 (hu : 0 ≤ u) : Bounds 3 ((0.2+0.23*u)/(1+u)) 0.183 0.224 0.12 0.17 := by
  let z : ℝ := 0.2+0.23*u
  let w : ℝ := 1+u
  have wp : 0 < w := by unfold w;positivity
  change Bounds 3 (z/w) _ _ _ _
  apply rescale (pow_pos wp 2)
    (e:=1*z^0*w^2+1*z^1*w^1+1*z^2*w^0)
    (f:=1*z^0*w^2+2*z^1*w^1+3*z^2*w^0)
    (g:=1*z^0*w^2+4*z^1*w^1+9*z^2*w^0)
  · norm_num [A,sum_range_succ];field_simp <;> ring
  · norm_num [B,sum_range_succ];field_simp <;> ring
  · norm_num [C,sum_range_succ];field_simp <;> ring
  unfold z w
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma estimate1 (hu : 0 ≤ u) : Bounds 4 ((0.2+0.23*u)/(1+u)) 0.183 0.224 0.12 0.17 := by
  let z : ℝ := 0.2+0.23*u
  let w : ℝ := 1+u
  have wp : 0 < w := by unfold w;positivity
  change Bounds 4 (z/w) _ _ _ _
  apply rescale (pow_pos wp 3)
    (e:=1*z^0*w^3+1*z^1*w^2+1*z^2*w^1+1*z^3*w^0)
    (f:=1*z^0*w^3+2*z^1*w^2+3*z^2*w^1+4*z^3*w^0)
    (g:=1*z^0*w^3+4*z^1*w^2+9*z^2*w^1+16*z^3*w^0)
  · norm_num [A,sum_range_succ];field_simp <;> ring
  · norm_num [B,sum_range_succ];field_simp <;> ring
  · norm_num [C,sum_range_succ];field_simp <;> ring
  unfold z w
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma estimate2 (hu : 0 ≤ u) : Bounds 3 ((1+1.16*u)/(1+u)) 0.5 0.55 0 0.10 := by
  let z : ℝ := 1+1.16*u
  let w : ℝ := 1+u
  have wp : 0 < w := by unfold w;positivity
  change Bounds 3 (z/w) _ _ _ _
  apply rescale (pow_pos wp 2)
    (e:=1*z^0*w^2+1*z^1*w^1+1*z^2*w^0)
    (f:=1*z^0*w^2+2*z^1*w^1+3*z^2*w^0)
    (g:=1*z^0*w^2+4*z^1*w^1+9*z^2*w^0)
  · norm_num [A,sum_range_succ];field_simp <;> ring
  · norm_num [B,sum_range_succ];field_simp <;> ring
  · norm_num [C,sum_range_succ];field_simp <;> ring
  unfold z w
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma estimate3 (hu : 0 ≤ u) : Bounds 4 ((0.94+1.001*u)/(1+u)) 0.55 0.601 0 0.10 := by
  let z : ℝ := 0.94+1.001*u
  let w : ℝ := 1+u
  have wp : 0 < w := by unfold w;positivity
  change Bounds 4 (z/w) _ _ _ _
  apply rescale (pow_pos wp 3)
    (e:=1*z^0*w^3+1*z^1*w^2+1*z^2*w^1+1*z^3*w^0)
    (f:=1*z^0*w^3+2*z^1*w^2+3*z^2*w^1+4*z^3*w^0)
    (g:=1*z^0*w^3+4*z^1*w^2+9*z^2*w^1+16*z^3*w^0)
  · norm_num [A,sum_range_succ];field_simp <;> ring
  · norm_num [B,sum_range_succ];field_simp <;> ring
  · norm_num [C,sum_range_succ];field_simp <;> ring
  unfold z w
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity
end SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
