import SupportParseval
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 3000000

def price (x : ℝ) (k : ℕ) : ℝ :=
  let q := 1/(1+x)
  ((1-q)*q^k)*(1.04-q)

/-- One real trigonometric inequality, independent of period or word. -/
def Band (x : ℝ) (k : ℕ) (w : Fin (k+1) → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 2*π →
    let X : Fin (k+1) → ℝ := realLag θ
    let Y : Fin (k+1) → ℝ := imagLag θ
    let c := mixed w (tiltE k x) len
    2*dot w X * (2*price x k*totalLag k θ/dg x k) ≤
      2*dot w X*second w len - ((dot c X)^2+(dot c Y)^2)

variable {k n : ℕ} {x t : ℝ}

lemma band_positive (w : Fin (k+1) → ℝ) (wp : ∀ j, 0 ≤ w j)
    (w0 : 0 < w 0) {θ : ℝ} (a : 0 < θ) (b : θ < 2*π) :
    0 < dot w (realLag θ) := by
  apply sum_pos' (fun j _ => mul_nonneg (wp j) (sub_nonneg.mpr (cos_le_one _)))
  refine ⟨0,mem_univ _,mul_pos w0 ?_⟩
  simpa [realLag,len] using sub_pos.mpr (cos_strict a b)

theorem band_spectrum [NeZero n] (xp : 0 < x) (kp : 0 < k) (t : ℝ)
    (v u : Fin n → ℝ) (bit : ∀ i, u i = 0 ∨ u i = 1)
    (w : Fin (k+1) → ℝ) (wp : ∀ j, 0 ≤ w j) (w0 : 0 < w 0)
    (band : Band x k w) (localEstimate : WeightBound k x t v u w) :
    Spectrum x k t v u := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    let a := field x k v
    refine ⟨w,fun i : Fin m => actualWave k a u i.succ,localEstimate,?_,
      actual_energy xp kp t v u w wp,actual_mass a u bit k⟩
    intro i
    obtain ⟨lo,hi⟩ := angles i.succ (Fin.succ_ne_zero _)
    refine ⟨?_,band_positive w wp w0 lo hi,band _ lo hi⟩
    intro j
    simp only [actualWave,realLag,imagLag,neg_sq]
    exact unit_circle _

/-- Direct sufficient condition used at large k. -/
theorem band_of_margin (hk : 11 ≤ k) (xl : (k:ℝ) ≤ x)
    (w : Fin (k+1) → ℝ) (wp : ∀ j, 0 ≤ w j)
    (db : 1 ≤ dg x k*(k:ℝ)^2)
    (cap : ∀ θ : ℝ, 0 < θ → θ < 2*π →
      dot w (realLag θ)*(k:ℝ)^2 ≤ 3*totalLag k θ)
    (low : ∀ θ : ℝ, 0 < θ → θ < 2*π →
      let c := mixed w (tiltE k x) len
      (totalLag k θ / (k:ℝ))^2/20000 ≤ second w len * dot w (realLag θ) -
        ((dot c (realLag θ))^2 + (dot c (imagLag θ))^2)/2) :
    Band x k w := by
  have p : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have dp : 0 < dg x k := pos_of_mul_pos_left (by linarith : 0 < dg x k*(k:ℝ)^2)
    (sq_nonneg _)
  have small : 120000*(k:ℝ)^2*price x k ≤ 1 :=
    price_tail x _ _ k hk xl rfl rfl
  intro θ a b
  let A := dot w (realLag θ)
  let H := totalLag k θ
  have ap : 0 ≤ A := sum_nonneg fun j _ =>
    mul_nonneg (wp j) (sub_nonneg.mpr (cos_le_one _))
  have hp : 0 ≤ H := sum_nonneg fun _ _ => sub_nonneg.mpr (cos_le_one _)
  have b1 : 120000*price x k ≤ dg x k := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    linarith only [small,db]
  have b2 : 2*price x k*H/dg x k ≤ H/60000 := by
    rw [div_le_iff₀ dp]; linarith only [mul_le_mul_of_nonneg_right b1 hp]
  have b3 : A*H/60000 ≤ (H/(k:ℝ))^2/20000 := by
    rw [div_pow]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<20000), le_div_iff₀ (sq_pos_of_pos p)]
    have c : A*(k:ℝ)^2 ≤ 3*H := cap θ a b
    nlinarith only [mul_le_mul_of_nonneg_right c hp]
  have g := low θ a b
  dsimp only at g ⊢
  unfold A H at b3
  apply le_trans (mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2*A by positivity))
  unfold A H
  linarith only [g,b3]

end SharpT.Frontier.Nine.Ordering.Support
