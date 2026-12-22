import RelaxForms
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
open Bridge (val unbias D dp)
def bracket (al ah bl bh lo hi : ℕ) : Prop :=
  lo ≤ 4*D ∧ 0 < lo ∧
  Bridge.scale^64*ah ≤ Bridge.cube (4*D-lo)^64*bl ∧
  Bridge.scale^64*bh ≤ Bridge.cube (4*D+hi)^64*al

lemma div_sub (m : ℕ) (h : m ≤ 4*D) : unbias (4*D-m) = -val m := by
  unfold unbias val
  rw [Nat.cast_sub h]
  push_cast
  have v := dp.ne'
  field_simp
  ring

lemma div_add (m : ℕ) : unbias (4*D+m) = val m := by
  unfold unbias val
  push_cast
  have v := dp.ne'
  field_simp
  ring

lemma upper {x y : ℝ} {a b u : ℕ} (xp : 0 < x) (yp : 0 < y)
    (xb : x ≤ val a) (yb : val b ≤ y)
    (h : Bridge.scale^64*a ≤ Bridge.cube u^64*b) :
    log x - log y ≤ unbias u := by
  have w := Bridge.reduce_pow (y:=u) (a:=(a:ℝ)) (b:=(b:ℝ)) (Nat.cast_nonneg _)
    (by exact_mod_cast h)
  have j : val a ≤ exp (unbias u)*val b := by
    unfold val
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right w dp.le
  have e := log_le_log xp (xb.trans (j.trans (mul_le_mul_of_nonneg_left yb (exp_pos _).le)))
  rw [log_mul (exp_pos _).ne' yp.ne',log_exp] at e
  linarith

lemma gap_check {x y : ℝ} {al ah bl bh lo hi : ℕ} (xp : 0 < x) (yp : 0 < y)
    (a : val al ≤ x ∧ x ≤ val ah) (b : val bl ≤ y ∧ y ≤ val bh)
    (h : bracket al ah bl bh lo hi) :
    val lo ≤ log y-log x ∧ log y-log x ≤ val hi := by
  have l := upper xp yp a.2 b.1 h.2.2.1
  have r := upper yp xp b.2 a.1 h.2.2.2
  rw [div_sub _ h.1] at l
  rw [div_add] at r
  exact ⟨by linarith,r⟩

def price (l h a b c d : ℕ) := l*d ≤ a*D ∧ b*D ≤ h*c
lemma quote {x y : ℝ} {l h a b c d : ℕ} (f : val a ≤ x ∧ x ≤ val b)
    (g : val c ≤ y ∧ y ≤ val d) (cp : 0 < c) (t : price l h a b c d) :
    val l ≤ x/y ∧ x/y ≤ val h := by
  have yp : 0 < y := (div_pos (Nat.cast_pos.mpr cp) dp).trans_le g.1
  have bound {i j k : ℕ} (h : i*j ≤ k*D) : val i*val j ≤ val k := by
    unfold val
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos dp dp) dp]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) dp.le
  have rev {i j k : ℕ} (h : k*D ≤ i*j) : val k ≤ val i*val j := by
    unfold val
    rw [div_mul_div_comm,div_le_div_iff₀ dp (mul_pos dp dp),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) dp.le
  exact ⟨(le_div_iff₀ yp).mpr ((mul_le_mul_of_nonneg_left g.2 (Bridge.valpos _)).trans
    ((bound t.1).trans f.1)),(div_le_iff₀ yp).mpr (f.2.trans
    ((rev t.2).trans (mul_le_mul_of_nonneg_left g.1 (Bridge.valpos _))))⟩

def coins (i : ℕ) : ℝ := (i:ℝ)/(D*D)
lemma pay {p q y z l h fee : ℕ} {s : ℝ}
    (r : val l ≤ s ∧ s ≤ val h) (e : payment p q y z l h fee = true) :
    unbias y + s*unbias z + coins fee ≤ coins q - coins p := by
  rw [payment,Bool.and_eq_true] at e
  have w : unbias y+s*unbias z ≤ coins q - coins (p+fee) := by
    rcases le_total 0 (unbias z) with v|v
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right r.2 v)).trans (Bridge.amount e.2)
    exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right r.1 v)).trans (Bridge.amount e.1)
  unfold coins at *
  rw [Nat.cast_add,add_div] at w
  linarith

end SharpT.Frontier.Nine.Ordering.Support.Relax
