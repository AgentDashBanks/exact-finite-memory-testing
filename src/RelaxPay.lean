import RelaxReplay
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair
variable {b : Bool} {q : ℝ → Bridge.V}

lemma Packet.pay (hu : 0 ≤ u) (h : Packet t b u q) (j : ℕ) :
    Band t (fun x => Bridge.P (side b x) j (q x)) (-1) (u+1) 4 := by
  have a := h.h0.widen (by norm_num : (-1:ℝ) ≤ 0) (by linarith : u ≤ u+1)
    (by norm_num : (2:ℝ) ≤ 4)
  have p := (ker_band (t:=t) 3 0 (by decide) (by decide) (u:=1) (by norm_num) (c:=2) (by norm_num))
  have w := p.add (ker_band (t:=t) 3 1 (by decide) (by decide) (u:=1) (by norm_num) (c:=2) (by norm_num))
  have z := (a.add ((h.h1.mul w).widen (by norm_num) le_rfl (by norm_num))).add
    ((h.h2.mul p).widen (by norm_num) le_rfl (by norm_num))
  by_cases e : j = 2
  · apply z.congr
    exact Eventually.of_forall fun x => by
      simp only [Bridge.P,if_pos e,Bridge.extra3,side,←Middle.cubic_root (exp_pos _),id3,ker]
      ring
  have a2 := (ker_band (t:=t) 2 0 (by decide) (by decide) (u:=1) (by norm_num) (c:=2) (by norm_num))
  apply (a.add ((h.h1.mul a2).widen (by norm_num) le_rfl (by norm_num))).congr
  exact Eventually.of_forall fun x => by
    simp only [Bridge.P,if_neg e,side,←L_two (exp_pos _),id2,ker]
    ring

end Pair

namespace Triple
variable {b : Bool} {q : ℝ → Fifth.V}

lemma Packet.pay (hu : 0 ≤ u) (h : Packet t b u q) (j : ℕ) :
    Band t (fun x => Route.P (side b x) j (q x)) (-1) (u+2) (35/4) := by
  have a := h.h0.widen (by norm_num : (-1:ℝ) ≤ 0) (by linarith : u ≤ u+2)
    (by norm_num : (2:ℝ) ≤ (35/4))
  have p := (ker_band (t:=t) 3 0 (by decide) (by decide) (u:=2) (by norm_num) (c:=(27/4)) (by norm_num))
  have w := p.add (ker_band (t:=t) 3 1 (by decide) (by decide) (u:=2) (by norm_num) (c:=(27/4)) (by norm_num))
  have z := (a.add ((h.h1.mul w).widen (by norm_num) le_rfl (by norm_num))).add
    ((h.h2.mul p).widen (by norm_num) le_rfl (by norm_num))
  by_cases e : j = 3
  · have f := (ker_band (t:=t) 4 0 (by decide) (by decide) (u:=2) (by norm_num) (c:=(27/4)) (by norm_num))
    have g := f.add (ker_band (t:=t) 4 1 (by decide) (by decide) (u:=2) (by norm_num) (c:=(27/4)) (by norm_num))
    have i := g.add (ker_band (t:=t) 4 2 (by decide) (by decide) (u:=2) (by norm_num) (c:=(27/4)) (by norm_num))
    have v := (a.add ((h.h1.mul i).widen (by norm_num) le_rfl (by norm_num))).add
      ((h.h2.mul g).widen (by norm_num) le_rfl (by norm_num))
    apply (v.add ((h.h3.mul f).widen (by norm_num) le_rfl (by norm_num))).congr
    exact Eventually.of_forall fun x => by
      simp only [Route.P,if_pos e,Fifth.P,Fifth.more4,Fifth.last4,Fifth.W,side,id4,ker]
      ring
  apply z.congr
  exact Eventually.of_forall fun x => by
    simp only [Route.P,if_neg e,side,←Middle.cubic_root (exp_pos _),id3,ker]
    ring

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
