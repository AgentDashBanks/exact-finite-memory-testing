import RelaxBind
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair
open Bridge (D val)

lemma rootsFit {l h : Box} {s : Bridge.Side} (e : Fits l h s) :
    (val l.b.r ≤ L s.v 2 ∧ L s.v 2 ≤ val h.b.r) ∧
    (val l.b.u ≤ L s.v 3 ∧ L s.v 3 ≤ val h.b.u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,_⟩ := e
  rw [L_two s.vp,Middle.cubic_root s.vp]
  exact ⟨⟨a,b⟩,c,d⟩

lemma good {c : Ticket} {x : ℝ} (xp : 1 < x)
    (z : Fits c.zl c.zh (Bridge.Zside xp)) (y : Fits c.xl c.xh (Bridge.Xside xp))
    (a b d e : ℕ)
    (s : bracket c.zl.b.r c.zh.b.r c.zl.b.u c.zh.b.u a b)
    (t : bracket c.xl.b.r c.xh.b.r c.xl.b.u c.xh.b.u d e)
    (m : price c.low c.high a b d e) : Good c x xp := by
  obtain ⟨f,g⟩ := rootsFit z
  obtain ⟨h,i⟩ := rootsFit y
  have p := zero_lt_one.trans xp
  refine ⟨z,y,f.1,h.2,?_⟩
  have lo := gap_check (lp (inv_pos.mpr p) (k:=2) (by decide))
    (lp (inv_pos.mpr p) (k:=3) (by decide)) f g s
  have hi := gap_check (lp p (k:=2) (by decide)) (lp p (k:=3) (by decide)) h i t
  exact quote lo hi t.2.1 m

end Pair

namespace Triple
open Bridge (D val)

lemma rootsFit {l h : Box} {s : Fifth.Side} (e : Fits l h s) :
    (val l.b.u ≤ L s.v 3 ∧ L s.v 3 ≤ val h.b.u) ∧
    (val l.w.r ≤ L s.v 4 ∧ L s.v 4 ≤ val h.w.r) := by
  obtain ⟨w,a,b,_⟩ := e
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,c,d,_⟩ := w
  rw [Middle.cubic_root s.vp]
  exact ⟨⟨a,b⟩,c,d⟩

lemma good {c : Ticket} {x : ℝ} (xp : 1 < x)
    (z : Fits c.zl c.zh (Fifth.Zside xp)) (y : Fits c.xl c.xh (Fifth.Xside xp))
    (a b d e : ℕ)
    (s : bracket c.zl.b.u c.zh.b.u c.zl.w.r c.zh.w.r a b)
    (t : bracket c.xl.b.u c.xh.b.u c.xl.w.r c.xh.w.r d e)
    (m : price c.low c.high a b d e) : Good c x xp := by
  obtain ⟨f,g⟩ := rootsFit z
  obtain ⟨h,i⟩ := rootsFit y
  have p := zero_lt_one.trans xp
  refine ⟨z,y,f.1,h.2,?_⟩
  have lo := gap_check (lp (inv_pos.mpr p) (k:=3) (by decide))
    (lp (inv_pos.mpr p) (k:=4) (by decide)) f g s
  have hi := gap_check (lp p (k:=3) (by decide)) (lp p (k:=4) (by decide)) h i t
  exact quote lo hi t.2.1 m

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
