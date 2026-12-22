import RelaxKernel
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair

lemma zero_step (s : Bridge.Side) (j : ℕ) (v : Bridge.V) (h : Bridge.A v = 0) :
    Bridge.A (Bridge.move s j v) = 0 := by
  obtain ⟨a,b⟩ := Bridge.cba v
  have bv : Bridge.B v = 0 := le_antisymm (b.trans h.le) (Bridge.bnn _)
  have cv : Bridge.C v = 0 := le_antisymm (a.trans bv.le) (Bridge.cnn _)
  have dv : v.d = 0 := le_antisymm ((le_add_of_nonneg_left v.hc).trans cv.le) v.hd
  simp [Bridge.ma,Bridge.digit,h,bv,cv,dv]

lemma survives (s : Bridge.Side) (v : Bridge.V) (n m : ℕ) :
    0 < Bridge.A (Bridge.applyWord s n m v) ↔ 0 < Bridge.A v := by
  induction n generalizing m with
  | zero => simp [Bridge.applyWord]
  | succ n ih =>
    rw [Bridge.applyWord,←ih (m/4)]
    constructor
    · intro h
      by_contra! y
      rw [zero_step s _ _ (le_antisymm y (Bridge.ann _))] at h
      exact lt_irrefl _ h
    intro h
    rw [Bridge.ma]
    exact h.trans_le (le_add_of_nonneg_left (Bridge.move s (m%4) (Bridge.applyWord s n (m/4) v)).ha)

def chosen (v : Bridge.V) := if 0 < Bridge.A v then v else Bridge.seed

lemma starting (s : Bridge.Side) (w : Bridge.H) (v : Bridge.V) :
    SecondPath.start s w v = Bridge.applyWord s (Bridge.depth w) (Bridge.code w) (chosen v) := by
  simp only [SecondPath.start,survives,chosen]
  split <;> rfl

end Pair

namespace Triple

lemma zero_step (s : Fifth.Side) (j : ℕ) (v : Fifth.V) (h : Fifth.A v = 0) :
    Fifth.A (Fifth.move s j v) = 0 := by
  obtain ⟨a,b⟩ := Fifth.cba v
  have bv : Fifth.B v = 0 := le_antisymm (b.trans h.le) (Fifth.bnn _)
  have cv : Fifth.C v = 0 := le_antisymm (a.trans bv.le) (Fifth.cnn _)
  have ev : Fifth.E v = 0 := le_antisymm ((Fifth.ec v).trans cv.le) (Fifth.enn _)
  have dv : v.e = 0 := le_antisymm ((le_add_of_nonneg_left v.hd).trans ev.le) v.he
  simp [Fifth.ma,Fifth.digit,h,bv,cv,ev,dv]

lemma survives (s : Fifth.Side) (v : Fifth.V) (n m : ℕ) :
    0 < Fifth.A (Fifth.applyWord s n m v) ↔ 0 < Fifth.A v := by
  induction n generalizing m with
  | zero => simp [Fifth.applyWord]
  | succ n ih =>
    rw [Fifth.applyWord,←ih (m/5)]
    constructor
    · intro h
      by_contra! y
      rw [zero_step s _ _ (le_antisymm y (Fifth.ann _))] at h
      exact lt_irrefl _ h
    intro h
    rw [Fifth.ma]
    exact h.trans_le (le_add_of_nonneg_left (Fifth.move s (m%5) (Fifth.applyWord s n (m/5) v)).ha)

def chosen (v : Fifth.V) := if 0 < Fifth.A v then v else Fifth.seed

lemma starting (s : Fifth.Side) (w : Route.H) (v : Fifth.V) :
    Route.start s w v = Fifth.applyWord s (Route.depth w) (Route.code w) (chosen v) := by
  simp only [Route.start,survives,chosen]
  split <;> rfl

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
