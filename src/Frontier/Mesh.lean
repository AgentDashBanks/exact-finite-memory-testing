import Frontier.Telescope
import Mathlib.Analysis.Convex.Deriv
noncomputable section
namespace SharpT.Frontier.Nine
open Real Grade Filter Topology
variable {x v p : ℝ}

lemma mesh_width {t : ℝ} (ht : 1280 ≤ t) :
    log ((t+1)/640)-log (t/640) ≤ 1/1280 := by
  have tp : 0 < t := by linarith
  rw [← log_div (by positivity) (by positivity),show (t+1)/640/(t/640)=(t+1)/t by field_simp]
  apply (log_le_sub_one_of_pos (by positivity : 0<(t+1)/t)).trans
  field_simp
  exact one_div_le_one_div_of_le (by norm_num) ht

lemma curvature {i j j' j'' b b' b'' : ℝ}
    (hi : -85 ≤ i) (hj : |j| ≤ 4) (hj' : |j'| ≤ 34) (hj'' : |j''| ≤ 85)
    (hb : |b| ≤ 33/100) (hb' : |b'| ≤ 7) (hb'' : |b''| ≤ 77) :
    -900 ≤ i - (b*j''+2*b'*j'+b''*j) := by
  have p {u v a c : ℝ} (l : |u| ≤ a) (r : |v| ≤ c) : u*v ≤ a*c :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul l r (abs_nonneg _) ((abs_nonneg _).trans l))
  linarith only [hi,p hb hj'',p hb' hj',p hb'' hj]

variable {a b l r : ℝ} {J K T : ℝ → ℝ}
lemma lifted (h : ∀ t ∈ Set.Icc a b, HasDerivAt J (K t) t)
    (k : ∀ t ∈ Set.Icc a b, HasDerivAt K (T t) t)
    (bound : ∀ t ∈ Set.Icc a b, -900 ≤ T t) :
    ConvexOn ℝ (Set.Icc a b) (fun t => J t+450*t^2) := by
  have v (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun y => J y+450*y^2) (K t + 900*t) t := by
    convert (h t ht).add (((hasDerivAt_id' t).pow 2).const_mul 450) using 1
    norm_num; ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fun t => K t+900*t)
    (f'':=fun t => T t+900) (convex_Icc _ _)
  · intro t ht
    exact (v t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (v t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have d : HasDerivAt (fun t => K t+900*t) (T t+900) t := by
      simpa using (k t (interior_subset ht)).add ((hasDerivAt_id' t).const_mul 900)
    exact d.hasDerivWithinAt
  intro t ht
  linarith [bound t (interior_subset ht)]

theorem interpolate (ab : a ≤ b) (width : b-a ≤ 1/1280)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r=1)
    (conv : ConvexOn ℝ (Set.Icc a b) (fun t => J t+450*t^2)) :
    J (l*a+r*b) ≤ l*J a + r*J b + 69/1000000 := by
  have h := conv.2 (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) hl hr sum
  simp only [smul_eq_mul] at h
  have prod : l*r ≤ 1/4 := by nlinarith [sq_nonneg (l-r)]
  have bound := mul_le_mul prod (pow_le_pow_left₀ (sub_nonneg.mpr ab) width 2)
    (sq_nonneg _) (by norm_num)
  have e : l*a^2+r*b^2-(l*a+r*b)^2=l*r*(b-a)^2 := by
    linear_combination -(l*a^2+r*b^2)*sum
  linarith only [h,bound,e]

theorem edge (ab : a ≤ b) (width : b-a ≤ 1/1280)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r=1)
    {s t u v : ℝ}
    (test : (J (l*a+r*b)=0 ∧ s ≤ t ∧ u ≤ v) ∨
      (ConvexOn ℝ (Set.Icc a b) (fun y => J y+450*y^2) ∧
        J a + 1/10000 ≤ t-s ∧ J b + 1/10000 ≤ v-u)) :
    J (l*a+r*b) ≤ (l*t+r*v)-(l*s+r*u) := by
  rcases test with ⟨e,p,q⟩|⟨c,p,q⟩
  · rw [e]
    exact sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left p hl) (mul_le_mul_of_nonneg_left q hr))
  linarith only [interpolate ab width hl hr sum c,mul_le_mul_of_nonneg_left p hl,
    mul_le_mul_of_nonneg_left q hr,sum]

end SharpT.Frontier.Nine
