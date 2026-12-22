import StrideBound
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
open Real Finset Grade AnyWindow Middle
set_option maxHeartbeats 6000000
set_option maxRecDepth 3000
variable {k i : ℕ} {a b l u t x : ℝ}

open Triple
lemma connect {n m : ℕ} (lo : 3000 ≤ n) (hi : m ≤ 3456) (nm : n < m) (gap : m ≤ n+5)
    {A B : Route.H → ℝ} (f : Node (Three.node n) A) (g : Node (Three.node m) B)
    {x : ℝ} (a : Three.node n ≤ log x) (b : log x ≤ Three.node m) :
    ∃ F : Route.H → ℝ, ∀ e : Route.Edge, Route.score e (log x) ≤
      F (Route.target e.1 e.2.1.val e.2.1.isLt) - F e.1 := by
  have np : (3000:ℝ) ≤ n := by exact_mod_cast lo
  have mp : (m:ℝ) ≤ 3456 := by exact_mod_cast hi
  have mn : (n:ℝ) < m := by exact_mod_cast nm
  have hg : (m:ℝ) ≤ n+5 := by exact_mod_cast gap
  have p : (0:ℝ)<n := by linarith
  have ab : Three.node n < Three.node m := by
    unfold Three.node
    exact log_lt_log (by positivity) (by linarith)
  have w : Three.node m-Three.node n ≤ 5/3000 := by
    have pm : (0:ℝ)<m := by linarith
    unfold Three.node
    rw [←log_div (by positivity) (by positivity),show (m:ℝ)/864/(n/864)=m/n by field_simp]
    apply (log_le_sub_one_of_pos (by positivity : 0<(m:ℝ)/n)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ p]
    linarith only [hg,np]
  let l := (Three.node m-log x)/(Three.node m-Three.node n)
  let r := (log x-Three.node n)/(Three.node m-Three.node n)
  have d := sub_pos.mpr ab
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr b) d.le
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr a) d.le
  have sm : l+r=1 := by unfold l r; rw [← add_div,sub_add_sub_cancel,div_self d.ne']
  have eq : l*Three.node n+r*Three.node m=log x := by unfold l r; field_simp; ring
  refine ⟨fun i => l*A i+r*B i,?_⟩
  intro e
  rw [← eq]
  apply edge ab.le w hl hr sm
  have v := f e
  have u := g e
  dsimp only at v u
  by_cases h : Route.matched e
  · rw [if_pos h] at v u
    exact Or.inl ⟨Route.matched_zero e h _,sub_nonneg.mp v,sub_nonneg.mp u⟩
  rw [if_neg h] at v u
  refine Or.inr ⟨?_,v,u⟩
  apply lift e
  · rw [Three.node, exp_log (by linarith)]
    linarith
  rw [Three.node, exp_log (by linarith)]
  linarith

theorem segment {n m : ℕ} (lo : 3000 ≤ n) (hi : m ≤ 3456) (nm : n < m) (gap : m ≤ n+5)
    (f : Solved n) (g : Solved m)
    {p x : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (a : (n:ℝ)/864 ≤ x) (b : x ≤ (m:ℝ)/864) :
    exponent p = prediction x 3 := by
  have np : (3000:ℝ) ≤ n := by exact_mod_cast lo
  have up : (m:ℝ) ≤ 3456 := by exact_mod_cast hi
  have xp : 1 < x := by linarith
  apply middle_sufficient hp hp1 odds (by decide : 2 ≤ 3) (by norm_num;linarith) (by norm_num;linarith)
  obtain ⟨_,f⟩ := f
  obtain ⟨_,g⟩ := g
  obtain ⟨F,h⟩ := connect lo hi nm gap f g (log_le_log (by linarith : (0:ℝ)<n/864) a)
    (by unfold Three.node;exact log_le_log (by linarith) b)
  rw [MiddleInput,if_pos (by decide : 3<4)]
  apply Route.fixedRoute xp F
  intro q j hj zq xq zp bp
  have t := h (q,⟨j,hj⟩,zq,xq)
  simp only [Route.score,exp_log (zero_lt_one.trans xp),dif_pos xp,Route.start,if_pos zp,if_pos bp] at t
  exact t

def Range (n m : ℕ) := ∀ {p x : ℝ}, 1/2 < p → p < 1 → x*(1-p)=p →
    (n:ℝ)/864 ≤ x → x ≤ (m:ℝ)/864 → exponent p = prediction x 3

theorem bridge {n m : ℕ} (lo : 3000 ≤ n) (hi : m ≤ 3456) (nm : n < m) (gap : m ≤ n+5)
    (f : Solved n) (g : Solved m) : Range n m :=
  fun hp hp1 odds a b => segment lo hi nm gap f g hp hp1 odds a b

theorem single {n : ℕ} (lo : 2592 ≤ n) (hi : n < 3456)
    (f : Solved n) (g : Solved (n+1)) : Range n (n+1) := by
  intro p x hp hu odds a b
  rw [Nat.cast_succ] at b
  exact Triple.segment lo hi f g hp hu odds a b

theorem join {n m j : ℕ} (s : Range n m) (r : Range m j) : Range n j := by
  intro p x hp hp1 o lo hi
  rcases le_total x ((m:ℝ)/864) with e|e
  · exact s hp hp1 o lo e
  exact r hp hp1 o e hi

#print axioms bridge
#check segment
end SharpT.Frontier.Nine.Ordering.Support.Relax.Stride
