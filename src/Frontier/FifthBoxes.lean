import Frontier.FifthMatrix
import Frontier.FifthFour
noncomputable section
namespace SharpT.Frontier.Nine.Fifth
open Real Grade Filter Topology

variable {x : ℝ}
def Zside (h : 1 < x) : Side :=
  ⟨x⁻¹,x⁻¹,inv_pos.mpr (by linarith),inv_nonneg.mpr (by linarith),inv_lt_one_of_one_lt₀ h⟩
def Xside (h : 1 < x) : Side := ⟨x,0,by linarith,le_rfl,one_pos⟩
open AnyWindow
lemma box_ok {l h : Box} {s : Side} {a b c d : ℝ}
    (va : a ≤ s.v) (vb : s.v ≤ b) (wc : c ≤ s.w) (wd : s.w ≤ d)
    (ok : 0 < a ∧ d < 1 ∧ val l.v ≤ a ∧ b ≤ val h.v ∧ val l.v2 ≤ a^2 ∧ b^2 ≤ val h.v2 ∧
      val l.v3 ≤ a^3 ∧ b^3 ≤ val h.v3 ∧
      val l.tail ≤ a^4/(1-c) ∧ b^4/(1-d) ≤ val h.tail ∧ val l.stay ≤ c ∧ d ≤ val h.stay ∧
      val l.shift ≤ 1-d ∧ 1-c ≤ val h.shift ∧
      0 < val l.r ∧ 0 < val h.r ∧ val l.r ≤ AnyWindow.total a (val l.r) 4 ∧ AnyWindow.total b (val h.r) 4 ≤ val h.r ∧
      val l.more ≤ a^2/val h.r + a^3/(val h.r)^2 ∧
      b^2/val l.r + b^3/(val l.r)^2 ≤ val h.more ∧
      val l.last ≤ a^3/val h.r ∧ b^3/val l.r ≤ val h.last) : Inside l h s := by
  obtain ⟨ap,dh,v1,v2,w1,w2,j1,j2,t1,t2,s1,s2,k1,k2,ul,uh,l1,h1,m1,m2,n1,n2⟩ := ok
  have vp := s.vp
  have bp := vp.trans_le vb
  have mono {u v t : ℝ} (up : 0 < u) (le : u ≤ v) (tp : 0 < t) : AnyWindow.total u t 4 ≤ AnyWindow.total v t 4 :=
    Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right le tp.le) _
  have eq : AnyWindow.total s.v (W s.v) 4 = W s.v := (specL vp (by decide)).2
  have lo : val l.r ≤ W s.v := by
    apply le_of_not_gt
    intro z
    exact (not_le_of_gt z) (l1.trans ((mono ap va ul).trans ((AnyWindow.dec vp (wp vp) z.le 4).trans eq.le)))
  have hi : W s.v ≤ val h.r := by
    apply le_of_not_gt
    intro z
    exact (not_le_of_gt z) (eq.ge.trans ((AnyWindow.dec vp uh z.le 4).trans ((mono vp vb uh).trans h1)))
  refine ⟨v1.trans va,vb.trans v2,w1.trans (pow_le_pow_left₀ ap.le va 2),
    (pow_le_pow_left₀ vp.le vb 2).trans w2,j1.trans (pow_le_pow_left₀ ap.le va 3),
    (pow_le_pow_left₀ vp.le vb 3).trans j2,t1.trans ?_,le_trans ?_ t2,
    s1.trans wc,wd.trans s2,k1.trans (by linarith),(le_trans (by linarith) k2),
    lo,hi,m1.trans ?_,le_trans ?_ m2,n1.trans ?_,le_trans ?_ n2⟩
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ ap.le va 4) (by linarith) (by linarith)
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ vp.le vb 4) (by linarith) (by linarith)
  · exact add_le_add (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ap.le va 2) (wp vp) hi)
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ ap.le va 3)
        (pow_pos (wp vp) 2) (pow_le_pow_left₀ (wp vp).le hi 2))
  · exact add_le_add (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ vp.le vb 2) ul lo)
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ vp.le vb 3)
        (pow_pos ul 2) (pow_le_pow_left₀ ul.le lo 2))
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ ap.le va 3) (wp vp) hi
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ vp.le vb 3) ul lo

set_option maxHeartbeats 2200000 in
lemma boxes (a : 3.99999999 ≤ x) (b : x ≤ 4.00000001) (p : 1 < x) :
    Inside Four.cfg.zL Four.cfg.zH (Zside p) ∧ Inside Four.cfg.xL Four.cfg.xH (Xside p) := by
  have u : (4.00000001:ℝ)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (by norm_num) (by linarith)).mpr b
  have v : x⁻¹ ≤ (3.99999999:ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr a
  constructor
  · apply box_ok (s:=Zside p) u v u v
    norm_num [Four.cfg,val,AnyWindow.total,Finset.sum_range_succ,D]
  · apply box_ok (s:=Xside p) a b (le_refl (0:ℝ)) (le_refl (0:ℝ))
    norm_num [Four.cfg,val,AnyWindow.total,Finset.sum_range_succ,D]

end SharpT.Frontier.Nine.Fifth
