import RelaxRaw
import RelaxSplit
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Triple
open Fifth (Side V D applyWord val dp ann back_bounds step_bounds row_le reduce_pow unbias cube scale scale_pos)

def Fits (l h : Box) (s : Side) :=
  Fifth.Inside l.w h.w s ∧ val l.b.u ≤ U s.v ∧ U s.v ≤ val h.b.u ∧
    val l.b.more ≤ s.v^2/U s.v ∧ s.v^2/U s.v ≤ val h.b.more

variable {l h : Box} {s : Side} {n m j y base : ℕ}

lemma alt (p : Box) (j : ℕ) (hj : j ≠ 3) (q : V) :
    Fifth.dot (row p j) q = D*(Fifth.A q+(val p.b.u-1)*Fifth.B q+val p.b.more*Fifth.C q) := by
  have d := dp.ne'
  simp only [row,if_neg hj,Fifth.dot,Fifth.A,Fifth.B,Fifth.C,Fifth.E,val,Nat.cast_add]
  field_simp
  ring

lemma form_bounds (e : Fits l h s) (j : ℕ) (q : V) :
    Fifth.dot (row l j) q ≤ D*Route.P s j q ∧ (D:ℝ)*Route.P s j q ≤ Fifth.dot (row h j) q := by
  by_cases k : j = 3
  · subst j
    simpa only [row,Route.P,if_true] using Fifth.form_bounds e.1 3 q
  rw [alt l j k,alt h j k,Route.P,if_neg k]
  obtain ⟨_,a,b,c,d⟩ := e
  constructor
  · exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (sub_le_sub a le_rfl) (Fifth.bnn q)))
      (mul_le_mul_of_nonneg_right c (Fifth.cnn q))) dp.le
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub b le_rfl) (Fifth.bnn q)))
    (mul_le_mul_of_nonneg_right d (Fifth.cnn q))) dp.le

lemma forms (e : Fits l h s) (n m j : ℕ) (q : V) :
    Fifth.dot (Fifth.back l.w n m (row l j)) q ≤ (D:ℝ)^(n+1)*Route.P s j (applyWord s n m q) ∧
    (D:ℝ)^(n+1)*Route.P s j (applyWord s n m q) ≤ Fifth.dot (Fifth.back h.w n m (row h j)) q := by
  rw [pow_succ,mul_assoc]
  have v := form_bounds e j (applyWord s n m q)
  exact ⟨(back_bounds e.1 n m q (row l j)).1.trans
    (mul_le_mul_of_nonneg_left v.1 (pow_nonneg dp.le _)),
    (mul_le_mul_of_nonneg_left v.2 (pow_nonneg dp.le _)).trans
      (back_bounds e.1 n m q (row h j)).2⟩

lemma next_forms (e : Fits l h s) (n m j : ℕ) (q : V) (hj : j < 5) :
    Fifth.dot (Fifth.back l.w n m (Fifth.pull l.w j (row l j))) q ≤ (D:ℝ)^(n+2)*Route.P s j (Fifth.move s j (applyWord s n m q)) ∧
    (D:ℝ)^(n+2)*Route.P s j (Fifth.move s j (applyWord s n m q)) ≤ Fifth.dot (Fifth.back h.w n m (Fifth.pull h.w j (row h j))) q := by
  have v := forms e (n+1) (m*5+j) j q
  rw [Fifth.back,Fifth.back,applyWord,show (m*5+j)/5=m by omega,show (m*5+j)%5=j by omega] at v
  exact v

lemma small_le (e : Fits l h s) (hj : j < 5) (q : V)
    (test : small l h n m j y base = true) :
    Route.P s j (Fifth.move s j (applyWord s n m q)) ≤ exp (unbias y)*(val base*Route.P s (m%5) (applyWord s n m q)) := by
  have t := row_le test q
  push_cast at t
  have sc := scale_pos
  have z := (mul_le_mul_of_nonneg_left (next_forms e n m j q hj).2 (pow_nonneg scale_pos.le 64)).trans
    (t.trans (mul_le_mul_of_nonneg_left (forms e n m (m%5) q).1 (mul_nonneg (pow_nonneg (Nat.cast_nonneg (cube y)) 64) (Nat.cast_nonneg base))))
  have v : 0 ≤ Route.P s (m%5) (applyWord s n m q) := (ann _).trans (Route.pa _ _ _)
  have dn := dp
  apply le_of_mul_le_mul_left _ (pow_pos dp (n+2))
  have a := reduce_pow (y:=y) (a:=(D:ℝ)^(n+2)*Route.P s j (Fifth.move s j (applyWord s n m q)))
    (b:=(base:ℝ)*((D:ℝ)^(n+1)*Route.P s (m%5) (applyWord s n m q))) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg dp.le _) v))
    (by rw [← mul_assoc ((cube y:ℝ)^64)]; exact z)
  apply a.trans
  unfold val
  apply le_of_eq
  have w := dp.ne'
  rw [show n+2=n+1+1 by omega,pow_succ (D:ℝ) (n+1)]
  field_simp
  <;> ring

lemma large_le (e : Fits l h s) (hj : j < 5) (q : V)
    (test : large l h n m j y base = true) :
    val base*Route.P s (m%5) (applyWord s n m q) ≤ exp (unbias y)*Route.P s j (Fifth.move s j (applyWord s n m q)) := by
  have t := row_le test q
  push_cast at t
  have dn := dp
  have z := (mul_le_mul_of_nonneg_left (forms e n m (m%5) q).2
    (mul_nonneg (pow_nonneg scale_pos.le 64) (Nat.cast_nonneg base))).trans
    (t.trans (mul_le_mul_of_nonneg_left (next_forms e n m j q hj).1 (pow_nonneg (Nat.cast_nonneg (cube y)) 64)))
  have v : 0 ≤ Route.P s j (Fifth.move s j (applyWord s n m q)) := (ann _).trans (Route.pa _ _ _)
  rw [mul_assoc ((scale:ℝ)^64)] at z
  have a := reduce_pow (y:=y) (mul_nonneg (pow_nonneg dp.le _) v) z
  apply le_of_mul_le_mul_left _ (pow_pos dp (n+2))
  calc
    _ = (base:ℝ)*((D:ℝ)^(n+1)*Route.P s (m%5) (applyWord s n m q)) := by
      unfold val
      have w := dp.ne'
      rw [show n+2=n+1+1 by omega,pow_succ (D:ℝ) (n+1)]
      field_simp <;> ring
    _ ≤ _ := a.trans (le_of_eq (by ring))


end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
