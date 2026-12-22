import RelaxBind
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair
open Middle
lemma interpolate {n : ℕ} (lo : 1280 ≤ n) (hi : n < 1920)
    {A B : Bridge.H → ℝ} (f : Node (Two.node n) A) (g : Node (Two.node (n+1)) B)
    {x : ℝ} (a : Two.node n ≤ log x) (b : log x ≤ Two.node (n+1)) :
    ∃ F : Bridge.H → ℝ, ∀ e : SecondPath.Edge, SecondPath.score e (log x) ≤
      F (Bridge.target e.1 e.2.1.val e.2.1.isLt) - F e.1 := by
  have np : (1280:ℝ) ≤ n := by exact_mod_cast lo
  have p : (0:ℝ)<n := by linarith
  have ab : Two.node n < Two.node (n+1) := by
    unfold Two.node; push_cast
    exact log_lt_log (by positivity) (by linarith)
  have w : Two.node (n+1)-Two.node n ≤ 1/1280 := by
    unfold Two.node; push_cast; exact Two.mesh_width np
  let l := (Two.node (n+1)-log x)/(Two.node (n+1)-Two.node n)
  let r := (log x-Two.node n)/(Two.node (n+1)-Two.node n)
  have d := sub_pos.mpr ab
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr b) d.le
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr a) d.le
  have sm : l+r=1 := by unfold l r; rw [← add_div,sub_add_sub_cancel,div_self d.ne']
  have eq : l*Two.node n+r*Two.node (n+1)=log x := by unfold l r; field_simp; ring
  refine ⟨fun i => l*A i+r*B i,?_⟩
  intro e
  rw [← eq]
  apply Two.edge ab.le w hl hr sm
  have v := f e
  have u := g e
  dsimp only at v u
  by_cases h : SecondPath.matched e
  · rw [if_pos h] at v u
    exact Or.inl ⟨SecondPath.matched_zero e h _,sub_nonneg.mp v,sub_nonneg.mp u⟩
  rw [if_neg h] at v u
  refine Or.inr ⟨?_,v,u⟩
  obtain ⟨_,_,_,_,reg⟩ := bends n lo hi e h
  have ll : 2 ≤ exp (Two.node n) := by
    rw [Two.node,exp_log (by linarith)]
    linarith
  rw [SecondPath.score_eq]
  exact lift2 ll reg

def Solved (n : ℕ) := ∃ A, Node (Two.node n) A

theorem segment {n : ℕ} (lo : 1280 ≤ n) (hi : n < 1920)
    (f : Solved n) (g : Solved (n+1))
    {p x : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (a : (n:ℝ)/640 ≤ x) (b : x ≤ ((n:ℝ)+1)/640) :
    exponent p = prediction x 2 := by
  have np : (1280:ℝ) ≤ n := by exact_mod_cast lo
  have up : (n:ℝ)+1 ≤ 1920 := by exact_mod_cast hi
  have xp : 1 < x := by linarith
  apply middle_sufficient hp hp1 odds (by decide : 2 ≤ 2) (by norm_num;linarith) (by norm_num;linarith)
  obtain ⟨_,f⟩ := f
  obtain ⟨_,g⟩ := g
  obtain ⟨F,h⟩ := interpolate lo hi f g (log_le_log (by linarith : (0:ℝ)<n/640) a)
    (by unfold Two.node;push_cast;exact log_le_log (by linarith) b)
  rw [MiddleInput,if_pos (by decide : 2<4)]
  apply SecondPath.fixedRoute xp F
  intro q j hj zq xq zp bp
  have t := h (q,⟨j,hj⟩,zq,xq)
  simp only [SecondPath.score,exp_log (zero_lt_one.trans xp),dif_pos xp,SecondPath.start,if_pos zp,if_pos bp] at t
  exact t

end Pair

namespace Triple
open Middle
lemma interpolate {n : ℕ} (lo : 2592 ≤ n) (hi : n < 3456)
    {A B : Route.H → ℝ} (f : Node (Three.node n) A) (g : Node (Three.node (n+1)) B)
    {x : ℝ} (a : Three.node n ≤ log x) (b : log x ≤ Three.node (n+1)) :
    ∃ F : Route.H → ℝ, ∀ e : Route.Edge, Route.score e (log x) ≤
      F (Route.target e.1 e.2.1.val e.2.1.isLt) - F e.1 := by
  have np : (2592:ℝ) ≤ n := by exact_mod_cast lo
  have p : (0:ℝ)<n := by linarith
  have ab : Three.node n < Three.node (n+1) := by
    unfold Three.node; push_cast
    exact log_lt_log (by positivity) (by linarith)
  have w : Three.node (n+1)-Three.node n ≤ 1/2592 := by
    unfold Three.node; push_cast; exact Three.mesh_width np
  let l := (Three.node (n+1)-log x)/(Three.node (n+1)-Three.node n)
  let r := (log x-Three.node n)/(Three.node (n+1)-Three.node n)
  have d := sub_pos.mpr ab
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr b) d.le
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr a) d.le
  have sm : l+r=1 := by unfold l r; rw [← add_div,sub_add_sub_cancel,div_self d.ne']
  have eq : l*Three.node n+r*Three.node (n+1)=log x := by unfold l r; field_simp; ring
  refine ⟨fun i => l*A i+r*B i,?_⟩
  intro e
  rw [← eq]
  apply Three.edge ab.le w hl hr sm
  have v := f e
  have u := g e
  dsimp only at v u
  by_cases h : Route.matched e
  · rw [if_pos h] at v u
    exact Or.inl ⟨Route.matched_zero e h _,sub_nonneg.mp v,sub_nonneg.mp u⟩
  rw [if_neg h] at v u
  refine Or.inr ⟨?_,v,u⟩
  obtain ⟨_,_,_,_,reg⟩ := bends n lo hi e h
  have ll : 3 ≤ exp (Three.node n) := by
    rw [Three.node,exp_log (by linarith)]
    linarith
  rw [Route.score_eq]
  exact lift3 ll reg

def Solved (n : ℕ) := ∃ A, Node (Three.node n) A

theorem segment {n : ℕ} (lo : 2592 ≤ n) (hi : n < 3456)
    (f : Solved n) (g : Solved (n+1))
    {p x : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (a : (n:ℝ)/864 ≤ x) (b : x ≤ ((n:ℝ)+1)/864) :
    exponent p = prediction x 3 := by
  have np : (2592:ℝ) ≤ n := by exact_mod_cast lo
  have up : (n:ℝ)+1 ≤ 3456 := by exact_mod_cast hi
  have xp : 1 < x := by linarith
  apply middle_sufficient hp hp1 odds (by decide : 2 ≤ 3) (by norm_num;linarith) (by norm_num;linarith)
  obtain ⟨_,f⟩ := f
  obtain ⟨_,g⟩ := g
  obtain ⟨F,h⟩ := interpolate lo hi f g (log_le_log (by linarith : (0:ℝ)<n/864) a)
    (by unfold Three.node;push_cast;exact log_le_log (by linarith) b)
  rw [MiddleInput,if_pos (by decide : 3<4)]
  apply Route.fixedRoute xp F
  intro q j hj zq xq zp bp
  have t := h (q,⟨j,hj⟩,zq,xq)
  simp only [Route.score,exp_log (zero_lt_one.trans xp),dif_pos xp,Route.start,if_pos zp,if_pos bp] at t
  exact t

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
