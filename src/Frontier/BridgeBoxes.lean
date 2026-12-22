import Frontier.BridgeMatrix
import Frontier.BridgeTwo
import Frontier.BridgeThree
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

variable {x : ℝ}
def Zside (h : 1 < x) : Side :=
  ⟨x⁻¹,x⁻¹,inv_pos.mpr (by linarith),inv_nonneg.mpr (by linarith),inv_lt_one_of_one_lt₀ h⟩
def Xside (h : 1 < x) : Side := ⟨x,0,by linarith,le_rfl,one_pos⟩
lemma box_ok {l h : Box} {s : Side} {a b c d : ℝ}
    (va : a ≤ s.v) (vb : s.v ≤ b) (wc : c ≤ s.w) (wd : s.w ≤ d)
    (ok : 0 < a ∧ d < 1 ∧ val l.v ≤ a ∧ b ≤ val h.v ∧ val l.v2 ≤ a^2 ∧ b^2 ≤ val h.v2 ∧
      val l.tail ≤ a^3/(1-c) ∧ b^3/(1-d) ≤ val h.tail ∧ val l.stay ≤ c ∧ d ≤ val h.stay ∧
      val l.shift ≤ 1-d ∧ 1-c ≤ val h.shift ∧
      1 ≤ val l.r ∧ 1 ≤ val h.r ∧ val l.r^2 ≤ val l.r + a ∧ val h.r + b ≤ val h.r^2 ∧
      0 < val l.u ∧ 0 < val h.u ∧ 0 ≤ residual a (val l.u) ∧ residual b (val h.u) ≤ 0 ∧
      val l.more ≤ a^2/val h.u ∧ b^2/val l.u ≤ val h.more) : Inside l h s := by
  obtain ⟨ap,dh,v1,v2,w1,w2,t1,t2,s1,s2,k1,k2,rl,rh,p,q,ul,uh,l1,h1,m1,m2⟩ := ok
  have vp := s.vp
  have rp := R_gt vp
  have re := R_eq vp
  have lr : val l.r ≤ R s.v := by
    by_contra! ll
    nlinarith [mul_pos (sub_pos.mpr ll) (show 0 < val l.r+R s.v-1 by linarith)]
  have hr : R s.v ≤ val h.r := by
    by_contra! ll
    nlinarith [mul_pos (sub_pos.mpr ll) (show 0 < val h.r+R s.v-1 by linarith)]
  have mono {u v t : ℝ} (up : 0 < u) (le : u ≤ v) (tp : 0 < t) : residual u t ≤ residual v t := by
    have k := div_le_div_of_nonneg_right le tp.le
    unfold residual
    linarith [pow_le_pow_left₀ (div_nonneg up.le tp.le) k 2]
  have lo := compareU vp ul (l1.trans (mono ap va ul))
  have hi : U s.v ≤ val h.u := by
    by_contra! ll
    linarith only [decreasing vp uh ll,(spec vp).2,mono vp vb uh,h1]
  refine ⟨v1.trans va,vb.trans v2,w1.trans (pow_le_pow_left₀ ap.le va 2),
    (pow_le_pow_left₀ vp.le vb 2).trans w2, t1.trans ?_,le_trans ?_ t2,
    s1.trans wc,wd.trans s2,k1.trans (by linarith),(le_trans (by linarith) k2),
    lr,hr,lo,hi,m1.trans ?_,le_trans ?_ m2⟩
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ ap.le va 3) (by linarith) (by linarith)
  · exact div_le_div₀ (by have := vp.trans_le vb; positivity) (pow_le_pow_left₀ vp.le vb 3) (by linarith) (by linarith)
  · exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ap.le va 2) (Upos vp) hi
  · exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ vp.le vb 2) ul lo

set_option maxHeartbeats 1800000

lemma Two.boxes (a : 2 ≤ x) (b : x ≤ 2.000004) (p : 1 < x) :
    Inside Two.cfg.zL Two.cfg.zH (Zside p) ∧ Inside Two.cfg.xL Two.cfg.xH (Xside p) := by
  have u : (2.000004:ℝ)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (by norm_num) (by linarith)).mpr b
  have v : x⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr a
  constructor
  · apply box_ok (s:=Zside p) u v u v
    norm_num [Two.cfg,val,residual,D]
  · apply box_ok (s:=Xside p) a b (le_refl (0:ℝ)) (le_refl (0:ℝ))
    norm_num [Two.cfg,val,residual,D]

lemma Three.boxes (a : 2.9999999 ≤ x) (b : x ≤ 3.0000001) (p : 1 < x) :
    Inside Three.cfg.zL Three.cfg.zH (Zside p) ∧ Inside Three.cfg.xL Three.cfg.xH (Xside p) := by
  have u : (3.0000001:ℝ)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (by norm_num) (by linarith)).mpr b
  have v : x⁻¹ ≤ (2.9999999:ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr a
  constructor
  · apply box_ok (s:=Zside p) u v u v
    norm_num [Three.cfg,val,residual,D]
  · apply box_ok (s:=Xside p) a b (le_refl (0:ℝ)) (le_refl (0:ℝ))
    norm_num [Three.cfg,val,residual,D]

end SharpT.Frontier.Nine.Bridge
