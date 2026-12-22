import StridePoly
import RelaxSegment
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
open Real Finset Grade AnyWindow Middle
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
variable {k i : ℕ} {a b l u t x : ℝ}


lemma side0 (lo : 3.45 ≤ exp t) (hi : exp t ≤ 4) :
    0.183 ≤ speed 3 (-t) ∧ speed 3 (-t) ≤ 0.224 ∧
    0.12 ≤ accel 3 (-t) ∧ accel 3 (-t) ≤ 0.17 := by
  obtain ⟨u,hu,e⟩ := normroot (k:=3) (t:=-t) (a:=0.2) (b:=0.23)
    (by decide) (by norm_num) (by norm_num)
    (by rw [exp_neg,←one_div,le_div_iff₀ (exp_pos t)];norm_num [mass,sum_range_succ];linarith)
    (by rw [exp_neg,←one_div,div_lt_iff₀ (exp_pos t)];norm_num [mass,sum_range_succ];linarith)
  apply box (by decide)
  rw [e]
  exact estimate0 hu

lemma side1 (lo : 3.45 ≤ exp t) (hi : exp t ≤ 4) :
    0.183 ≤ speed 4 (-t) ∧ speed 4 (-t) ≤ 0.224 ∧
    0.12 ≤ accel 4 (-t) ∧ accel 4 (-t) ≤ 0.17 := by
  obtain ⟨u,hu,e⟩ := normroot (k:=4) (t:=-t) (a:=0.2) (b:=0.23)
    (by decide) (by norm_num) (by norm_num)
    (by rw [exp_neg,←one_div,le_div_iff₀ (exp_pos t)];norm_num [mass,sum_range_succ];linarith)
    (by rw [exp_neg,←one_div,div_lt_iff₀ (exp_pos t)];norm_num [mass,sum_range_succ];linarith)
  apply box (by decide)
  rw [e]
  exact estimate1 hu

lemma side2 (lo : 3.45 ≤ exp t) (hi : exp t ≤ 4) :
    0.5 ≤ speed 3 t ∧ speed 3 t ≤ 0.55 ∧
    0 ≤ accel 3 t ∧ accel 3 t ≤ 0.10 := by
  obtain ⟨u,hu,e⟩ := normroot (k:=3) (t:=t) (a:=1) (b:=1.16)
    (by decide) (by norm_num) (by norm_num)
    (by norm_num [mass,sum_range_succ];linarith)
    (by norm_num [mass,sum_range_succ];linarith)
  apply box (by decide)
  rw [e]
  exact estimate2 hu

lemma side3 (lo : 3.45 ≤ exp t) (hi : exp t ≤ 4) :
    0.55 ≤ speed 4 t ∧ speed 4 t ≤ 0.601 ∧
    0 ≤ accel 4 t ∧ accel 4 t ≤ 0.10 := by
  obtain ⟨u,hu,e⟩ := normroot (k:=4) (t:=t) (a:=0.94) (b:=1.001)
    (by decide) (by norm_num) (by norm_num)
    (by norm_num [mass,sum_range_succ];linarith)
    (by norm_num [mass,sum_range_succ];linarith)
  apply box (by decide)
  rw [e]
  exact estimate3 hu

theorem tighter (lo : 3.45 ≤ exp t) (hi : exp t ≤ 4) :
    |Middle.beta 3 t| ≤ 0.08 ∧ |betaD 3 t| ≤ 0.415 ∧ |betaDD 3 t| ≤ 1.2 := by
  obtain ⟨s1,s2,s3,s4⟩ := side0 lo hi
  obtain ⟨m1,m2,m3,m4⟩ := side1 lo hi
  obtain ⟨b1,b2,b3,b4⟩ := side2 lo hi
  obtain ⟨c1,c2,c3,c4⟩ := side3 lo hi
  have r : |riseD 3 (-t)| ≤ 0.041 := by
    change |speed 4 (-t)-speed 3 (-t)| ≤ _
    rw [abs_le];constructor <;> linarith only [s1,s2,m1,m2]
  have rd : |riseDD 3 (-t)| ≤ 0.05 := by
    change |accel 4 (-t)-accel 3 (-t)| ≤ _
    rw [abs_le];constructor <;> linarith only [s3,s4,m3,m4]
  have v : |riseD 3 t| ≤ 0.101 := by
    change |speed 4 t-speed 3 t| ≤ _
    rw [abs_le];constructor <;> linarith only [b1,b2,c1,c2]
  have vd : |riseDD 3 t| ≤ 0.1 := by
    change |accel 4 t-accel 3 t| ≤ _
    rw [abs_le];constructor <;> linarith only [b3,b4,c3,c4]
  have y : 3 ≤ exp t := by linarith only [lo]
  have g : 0.1185 ≤ riseG 3 t := (slope3 y).1
  have gp : 0 < riseG 3 t := by linarith only [g]
  have z := (beta_limits3 y).1
  have d : |betaD 3 t| ≤ 0.415 := by
    rw [betaD,abs_div,abs_of_pos gp,div_le_iff₀ gp]
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul]
    linarith only [g,r,mul_le_mul z v (abs_nonneg _) (by norm_num)]
  refine ⟨z,d,?_⟩
  rw [betaDD,abs_div,abs_of_pos gp,div_le_iff₀ gp]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [g,rd,mul_le_mul z vd (abs_nonneg _) (by norm_num),
    mul_le_mul d v (abs_nonneg _) (by norm_num)]
variable {r : ℝ} {J K T : ℝ → ℝ}
lemma lifted (h : ∀ t ∈ Set.Icc a b, HasDerivAt J (K t) t)
    (k : ∀ t ∈ Set.Icc a b, HasDerivAt K (T t) t)
    (bound : ∀ t ∈ Set.Icc a b, -166 ≤ T t) :
    ConvexOn ℝ (Set.Icc a b) (fun t => J t+83*t^2) := by
  have v (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun y => J y+83*y^2) (K t + 166*t) t := by
    convert (h t ht).add (((hasDerivAt_id' t).pow 2).const_mul 83) using 1
    norm_num; ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fun t => K t+166*t)
    (f'':=fun t => T t+166) (convex_Icc _ _)
  · intro t ht
    exact (v t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (v t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have d : HasDerivAt (fun t => K t+166*t) (T t+166) t := by
      simpa using (k t (interior_subset ht)).add ((hasDerivAt_id' t).const_mul 166)
    exact d.hasDerivWithinAt
  intro t ht
  linarith [bound t (interior_subset ht)]

theorem interpolate (ab : a ≤ b) (width : b-a ≤ 5/3000)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r=1)
    (conv : ConvexOn ℝ (Set.Icc a b) (fun t => J t+83*t^2)) :
    J (l*a+r*b) ≤ l*J a + r*J b + 59/1000000 := by
  have h := conv.2 (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) hl hr sum
  simp only [smul_eq_mul] at h
  have prod : l*r ≤ 1/4 := by nlinarith [sq_nonneg (l-r)]
  have bound := mul_le_mul prod (pow_le_pow_left₀ (sub_nonneg.mpr ab) width 2)
    (sq_nonneg _) (by norm_num)
  have e : l*a^2+r*b^2-(l*a+r*b)^2=l*r*(b-a)^2 := by
    linear_combination -(l*a^2+r*b^2)*sum
  linarith only [h,bound,e]

theorem edge (ab : a ≤ b) (width : b-a ≤ 5/3000)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r=1)
    {s t u v : ℝ}
    (test : (J (l*a+r*b)=0 ∧ s ≤ t ∧ u ≤ v) ∨
      (ConvexOn ℝ (Set.Icc a b) (fun y => J y+83*y^2) ∧
        J a + 6/100000 ≤ t-s ∧ J b + 6/100000 ≤ v-u)) :
    J (l*a+r*b) ≤ (l*t+r*v)-(l*s+r*u) := by
  rcases test with ⟨e,p,q⟩|⟨c,p,q⟩
  · rw [e]
    exact sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left p hl) (mul_le_mul_of_nonneg_left q hr))
  linarith only [interpolate ab width hl hr sum c,mul_le_mul_of_nonneg_left p hl,
    mul_le_mul_of_nonneg_left q hr,sum]


open Triple
lemma lift (e : Route.Edge) (lo : 3.45 ≤ exp a) (hi : exp b ≤ 4) :
    ConvexOn ℝ (Set.Icc a b) (fun t => Route.score e t + 83*t^2) := by
  have reg : Regular a b 7 22 129 (Route.small e) (Route.large e)
      (deriv (Route.small e)) (deriv (Route.large e))
      (deriv (deriv (Route.small e))) (deriv (deriv (Route.large e))) := by
    have p (x : ℝ) (m : x ∈ Set.Icc a b) : 3 ≤ exp x :=
      (show (3:ℝ) ≤ 3.45 by norm_num).trans (lo.trans (exp_le_exp.mpr m.1))
    constructor
    · intro t m
      obtain ⟨_,_,k,_⟩ := smallJet e (p t m)
      exact k.first.differentiableAt.hasDerivAt
    · intro t m
      obtain ⟨_,_,k,_⟩ := smallJet e (p t m)
      exact k.second.differentiableAt.hasDerivAt
    · intro t m
      obtain ⟨_,_,k,_⟩ := largeJet e (p t m)
      exact k.first.differentiableAt.hasDerivAt
    · intro t m
      obtain ⟨_,_,k,_⟩ := largeJet e (p t m)
      exact k.second.differentiableAt.hasDerivAt
    intro t m
    exact Triple.regular e (p t m) ((exp_le_exp.mpr m.2).trans hi)
  rw [Route.score_eq]
  apply lifted (K:=drift 3 (deriv (Route.small e)) (Route.large e) (deriv (Route.large e)))
    (T:=bend 3 (deriv (deriv (Route.small e))) (Route.large e)
      (deriv (Route.large e)) (deriv (deriv (Route.large e))))
  · intro t m
    exact (reg.d1 t m).sub ((beta_d (by decide : 2 ≤ 3) (by decide) t).mul (reg.e1 t m))
  · exact drift_deriv (by decide) (by decide) reg
  intro t m
  obtain ⟨i,j,d,w⟩ := reg.bounds t m
  obtain ⟨r,s,q⟩ := tighter (lo.trans (exp_le_exp.mpr m.1)) ((exp_le_exp.mpr m.2).trans hi)
  have prod {u v a c : ℝ} (l : |u| ≤ a) (r : |v| ≤ c) : u*v ≤ a*c :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul l r (abs_nonneg _) ((abs_nonneg _).trans l))
  unfold bend
  linarith only [i,prod r w,prod s d,prod q j]

#print axioms tighter
#print axioms lift
end SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
