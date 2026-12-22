import RelaxStart
import RelaxPay
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair
open Middle

def value (b : Bool) (w : Bridge.H) (v : Bridge.V) (j : ℕ) (x : ℝ) :=
  Bridge.reward (side b x) (SecondPath.start (side b x) w v) (Bridge.code w) j (L (exp x) 2)

lemma value_bound {b : Bool} (p : Valid b t) (w : Bridge.H) (v : Bridge.V) (j : ℕ) :
    ∃ y z, Jet t (value b w v j) y z ∧ |y| ≤ 18 ∧ |z| ≤ 81 := by
  let q (x : ℝ) := SecondPath.start (side b x) w v
  have h : Packet t b (4+Bridge.depth w) q := by
    simp only [q,starting]
    exact replay p _ _ _
  have m : (Bridge.depth w:ℝ) ≤ 10 := by
    exact_mod_cast (Bridge.links w (j:=0) (by decide)).2.2.1
  have d := (h.pay (by positivity) (Bridge.code w % 4)).widen le_rfl
    (by linarith : (4:ℝ)+Bridge.depth w+1 ≤ 16) le_rfl
  have a := ((h.step p (by positivity) j).pay (by positivity) j).widen le_rfl
    (by linarith : (4:ℝ)+Bridge.depth w+1+1 ≤ 16) le_rfl
  have qp : 0 < Bridge.A (q t) := SecondPath.start_positive _ _ _
  have mp : 0 < Bridge.A (Bridge.move (side b t) j (q t)) := by
    rw [Bridge.ma]
    exact qp.trans_le (le_add_of_nonneg_left (Bridge.move (side b t) j (q t)).ha)
  obtain ⟨s,z,i,l,hc,o,g⟩ := a.log_bound (mp.trans_le (Bridge.pa _ _ _))
  obtain ⟨s',z',i',l',hc',o',g'⟩ := d.log_bound (qp.trans_le (Bridge.pa _ _ _))
  have k := (i.sub i').sub (rootJet (k:=2) (by decide) (by decide))
  obtain ⟨sl,sh⟩ := speed_limits (k:=2) (by decide) t
  obtain ⟨al,ah⟩ := accel_limits (k:=2) (by decide) t
  norm_num at ah
  exact ⟨_,_,k,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Pair

namespace Triple
open Middle

def value (b : Bool) (w : Route.H) (v : Fifth.V) (j : ℕ) (x : ℝ) :=
  Route.reward (side b x) (Route.start (side b x) w v) (Route.code w) j (L (exp x) 3)

lemma value_bound {b : Bool} (p : Valid b t) (w : Route.H) (v : Fifth.V) (j : ℕ) :
    ∃ y z, Jet t (value b w v j) y z ∧ |y| ≤ 22 ∧ |z| ≤ 129 := by
  let q (x : ℝ) := Route.start (side b x) w v
  have h : Packet t b (5+Route.depth w) q := by
    simp only [q,starting]
    exact replay p _ _ _
  have m : (Route.depth w:ℝ) ≤ 12 := by
    exact_mod_cast (Route.links w (j:=0) (by decide)).2.2.1
  have d := (h.pay (by positivity) (Route.code w % 5)).widen le_rfl
    (by linarith : (5:ℝ)+Route.depth w+2 ≤ 20) le_rfl
  have a := ((h.step p (by positivity) j).pay (by positivity) j).widen le_rfl
    (by linarith : (5:ℝ)+Route.depth w+1+2 ≤ 20) le_rfl
  have qp : 0 < Fifth.A (q t) := Route.start_positive _ _ _
  have mp : 0 < Fifth.A (Fifth.move (side b t) j (q t)) := by
    rw [Fifth.ma]
    exact qp.trans_le (le_add_of_nonneg_left (Fifth.move (side b t) j (q t)).ha)
  obtain ⟨s,z,i,l,hc,o,g⟩ := a.log_bound (mp.trans_le (Route.pa _ _ _))
  obtain ⟨s',z',i',l',hc',o',g'⟩ := d.log_bound (qp.trans_le (Route.pa _ _ _))
  have k := (i.sub i').sub (rootJet (k:=3) (by decide) (by decide))
  obtain ⟨sl,sh⟩ := speed_limits (k:=3) (by decide) t
  obtain ⟨al,ah⟩ := accel_limits (k:=3) (by decide) t
  norm_num at ah
  exact ⟨_,_,k,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
