import OrderingWitness
import Mathlib.Analysis.Convex.Deriv
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Three
open Real Grade Filter Topology
variable {x v p : ℝ}

lemma mesh_width {t : ℝ} (ht : 2592 ≤ t) :
    log ((t+1)/864)-log (t/864) ≤ 1/2592 := by
  have tp : 0 < t := by linarith
  rw [← log_div (by positivity) (by positivity),show (t+1)/864/(t/864)=(t+1)/t by field_simp]
  apply (log_le_sub_one_of_pos (by positivity : 0<(t+1)/t)).trans
  field_simp
  exact one_div_le_one_div_of_le (by norm_num) ht

lemma curvature {i j j' j'' b b' b'' : ℝ}
    (hi : -160 ≤ i) (hj : |j| ≤ 7) (hj' : |j'| ≤ 44) (hj'' : |j''| ≤ 160)
    (hb : |b| ≤ 85/1000) (hb' : |b'| ≤ 10) (hb'' : |b''| ≤ 205) :
    -2600 ≤ i - (b*j''+2*b'*j'+b''*j) := by
  have p {u v a c : ℝ} (l : |u| ≤ a) (r : |v| ≤ c) : u*v ≤ a*c :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul l r (abs_nonneg _) ((abs_nonneg _).trans l))
  linarith only [hi,p hb hj'',p hb' hj',p hb'' hj]

variable {a b l r : ℝ} {J K T : ℝ → ℝ}
lemma lifted (h : ∀ t ∈ Set.Icc a b, HasDerivAt J (K t) t)
    (k : ∀ t ∈ Set.Icc a b, HasDerivAt K (T t) t)
    (bound : ∀ t ∈ Set.Icc a b, -2600 ≤ T t) :
    ConvexOn ℝ (Set.Icc a b) (fun t => J t+1300*t^2) := by
  have v (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun y => J y+1300*y^2) (K t + 2600*t) t := by
    convert (h t ht).add (((hasDerivAt_id' t).pow 2).const_mul 1300) using 1
    norm_num; ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fun t => K t+2600*t)
    (f'':=fun t => T t+2600) (convex_Icc _ _)
  · intro t ht
    exact (v t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (v t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have d : HasDerivAt (fun t => K t+2600*t) (T t+2600) t := by
      simpa using (k t (interior_subset ht)).add ((hasDerivAt_id' t).const_mul 2600)
    exact d.hasDerivWithinAt
  intro t ht
  linarith [bound t (interior_subset ht)]

theorem interpolate (ab : a ≤ b) (width : b-a ≤ 1/2592)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r=1)
    (conv : ConvexOn ℝ (Set.Icc a b) (fun t => J t+1300*t^2)) :
    J (l*a+r*b) ≤ l*J a + r*J b + 49/1000000 := by
  have h := conv.2 (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) hl hr sum
  simp only [smul_eq_mul] at h
  have prod : l*r ≤ 1/4 := by nlinarith [sq_nonneg (l-r)]
  have bound := mul_le_mul prod (pow_le_pow_left₀ (sub_nonneg.mpr ab) width 2)
    (sq_nonneg _) (by norm_num)
  have e : l*a^2+r*b^2-(l*a+r*b)^2=l*r*(b-a)^2 := by
    linear_combination -(l*a^2+r*b^2)*sum
  linarith only [h,bound,e]

theorem edge (ab : a ≤ b) (width : b-a ≤ 1/2592)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r=1)
    {s t u v : ℝ}
    (test : (J (l*a+r*b)=0 ∧ s ≤ t ∧ u ≤ v) ∨
      (ConvexOn ℝ (Set.Icc a b) (fun y => J y+1300*y^2) ∧
        J a + 6/100000 ≤ t-s ∧ J b + 6/100000 ≤ v-u)) :
    J (l*a+r*b) ≤ (l*t+r*v)-(l*s+r*u) := by
  rcases test with ⟨e,p,q⟩|⟨c,p,q⟩
  · rw [e]
    exact sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left p hl) (mul_le_mul_of_nonneg_left q hr))
  linarith only [interpolate ab width hl hr sum c,mul_le_mul_of_nonneg_left p hl,
    mul_le_mul_of_nonneg_left q hr,sum]

def node (n : ℕ) := log ((n:ℝ)/864)
lemma bracket_mesh (xl : 3 ≤ x) (xu : x ≤ 4) :
    ∃ n : ℕ, 2592 ≤ n ∧ n < 3456 ∧ node n ≤ log x ∧ log x ≤ node (n+1) := by
  let n := min ⌊864*x⌋₊ 3455
  have e : 2592 ≤ n := le_min (Nat.le_floor (by push_cast; linarith)) (by decide)
  have d : n < 3456 := lt_of_le_of_lt (min_le_right _ _) (by decide)
  have np : (2592:ℝ) ≤ n := by exact_mod_cast e
  refine ⟨n,e,d,log_le_log (by positivity) ?_, log_le_log (by linarith) ?_⟩
  · have u : (n:ℝ) ≤ ⌊864*x⌋₊ := by exact_mod_cast (min_le_left ⌊864*x⌋₊ 3455)
    linarith [Nat.floor_le (show 0 ≤ 864*x by linarith)]
  push_cast
  unfold n
  rcases min_choice ⌊864*x⌋₊ 3455 with h|h
  · rw [h]; linarith [Nat.lt_floor_add_one (864*x)]
  · rw [h]; norm_num; linarith

/-- An edge may be refined by a pair of vertices. Multiple edges can have
the same endpoints. The graph can have any finite number of states. -/
structure Test (V E : Type) where
  src : E → V
  dst : E → V
  score : E → ℝ → ℝ
  potential : ℕ → V → ℝ

namespace Test
variable {V E : Type} (G : Test V E)
def Checked := ∀ n : ℕ, 2592 ≤ n → n < 3456 → ∀ e : E,
  let J := G.score e
  let diff := fun i => G.potential i (G.dst e) - G.potential i (G.src e)
  ((∀ t ∈ Set.Icc (node n) (node (n+1)), J t=0) ∧ 0 ≤ diff n ∧ 0 ≤ diff (n+1)) ∨
  (ConvexOn ℝ (Set.Icc (node n) (node (n+1))) (fun t => J t + 1300*t^2) ∧
    J (node n) + 6/100000 ≤ diff n ∧ J (node (n+1)) + 6/100000 ≤ diff (n+1))

theorem all_real_edges (test : G.Checked) (xl : 3 ≤ x) (xu : x ≤ 4) :
    ∃ H : V → ℝ, ∀ e : E, G.score e (log x) ≤ H (G.dst e) - H (G.src e) := by
  obtain ⟨n,lo,hi,a,b⟩ := bracket_mesh xl xu
  have np : (2592:ℝ) ≤ n := by exact_mod_cast lo
  have p : (0:ℝ)<n := by linarith
  have ab : node n < node (n+1) := by
    unfold node; push_cast
    exact log_lt_log (by positivity) (by linarith)
  have w : node (n+1)-node n ≤ 1/2592 := by
    unfold node; push_cast; exact mesh_width np
  let l := (node (n+1)-log x)/(node (n+1)-node n)
  let r := (log x-node n)/(node (n+1)-node n)
  have d := sub_pos.mpr ab
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr b) d.le
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr a) d.le
  have sm : l+r=1 := by unfold l r; rw [← add_div,sub_add_sub_cancel,div_self d.ne']
  have eq : l*node n+r*node (n+1)=log x := by unfold l r; field_simp; ring
  refine ⟨fun i => l*G.potential n i+r*G.potential (n+1) i,?_⟩
  intro e
  rw [← eq]
  apply edge ab.le w hl hr sm
  rcases test n lo hi e with ⟨z,g,k⟩|h
  · exact Or.inl ⟨by rw [eq]; exact z _ ⟨a,b⟩,sub_nonneg.mp g,sub_nonneg.mp k⟩
  exact Or.inr h

def Covers (x : ℝ) := ∃ K : ℝ, ∀ s : Word, ∀ n : ℕ, Live s n →
    ∃ (A : ℕ → ℝ) (q : ℕ → V), A 0 ≤ K ∧
      log (Z s x⁻¹ n)-n*log (AnyWindow.L x⁻¹ 3)-
        Ordering.slope x 3*(log (Z s x n)-n*log (AnyWindow.L x 3)) ≤ A n + K ∧
      ∀ i < n, ∃ e, G.src e = q i ∧ G.dst e = q (i+1) ∧ A (i+1)-A i ≤ G.score e (log x)

theorem whole_interval [Finite V] (test : G.Checked) (xl : 3 ≤ x) (xu : x ≤ 4)
    (paths : G.Covers x) (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) :
    exponent p = AnyWindow.prediction x 3 := by
  have xp : 0 < x := by linarith
  have dg := sub_pos.mpr (log_lt_log (AnyWindow.lp xp (by decide : 0<3))
    (AnyWindow.grow xp (by decide : 0<3)))
  have df := sub_pos.mpr (log_lt_log (AnyWindow.lp (inv_pos.mpr xp) (by decide : 0<3))
    (AnyWindow.grow (inv_pos.mpr xp) (by decide : 0<3)))
  refine le_antisymm ?_ (AnyWindow.achievable hp hp1 e (by decide) (by norm_num;exact xl) (by norm_num;exact xu))
  change exponent p ≤ Bridge.value x (log (AnyWindow.L x⁻¹ 3)) (log (AnyWindow.L x 3)) (Ordering.slope x 3)
  apply Bridge.upper hp hp1 e (by linarith) (div_pos df dg).le
  obtain ⟨H,h⟩ := G.all_real_edges test xl xu
  obtain ⟨L,b⟩ := (Set.finite_range (fun v => |H v|)).bddAbove
  have u (v : V) : -L ≤ H v ∧ H v ≤ L := abs_le.mp (b (Set.mem_range_self v))
  obtain ⟨K,cover⟩ := paths
  apply Bridge.fromBound xp (K:=2*(K+L))
  intro s n l
  obtain ⟨A,q,a,c,m⟩ := cover s n l
  have z (i : ℕ) (hi : i ≤ n) : A i - H (q i) ≤ K+L := by
    induction i with
    | zero => linarith [(u (q 0)).1]
    | succ i ih =>
      obtain ⟨edge,v,w,r⟩ := m i hi
      have d := h edge
      rw [v,w] at d
      linarith only [d,r,ih (by omega)]
  unfold Ordering.slope at c
  linarith only [c,z n le_rfl,(u (q n)).2]

#print axioms whole_interval
end Test
end SharpT.Frontier.Nine.Ordering.Three


