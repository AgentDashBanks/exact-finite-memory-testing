import RelaxMagnitude
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair

lemma cost {x : ℝ} (l : 2 ≤ x) (h : x ≤ 3) (h1 : 1 < x) (q : Bridge.V)
    (qp : 0 < Bridge.A q) (m j : ℕ) :
    |Bridge.reward (Bridge.Xside h1) q m j (L x 2)| ≤ 4 := by
  let s := Bridge.Xside h1
  have xp := zero_lt_one.trans h1
  obtain ⟨lo,hi⟩ := bracketL xp (k:=2) (by decide) (by norm_num;exact l) (by norm_num;exact h)
  have hi' : L x 3 ≤ 3 := by simpa using upperL xp (by decide) hi
  have x2 : x^2 ≤ 9 := by nlinarith
  have x3 : x^3 ≤ 27 := by nlinarith [mul_le_mul x2 h xp.le (by norm_num : (0:ℝ) ≤ 9)]
  have up : 1 ≤ U x := (spec xp).1.le
  have up' : x^2/U x ≤ 9 := (div_le_self (sq_nonneg _) up).trans x2
  rw [Middle.cubic_root xp] at hi'
  have rp : R x ≤ 3 := by rw [←L_two xp]; exact lo.trans h
  have bound (v : Bridge.V) (i : ℕ) (b : Bridge.B v ≤ Bridge.A q) :
      Bridge.P s i v ≤ Bridge.A v + 11*Bridge.A q := by
    have c := (Bridge.cba v).1.trans b
    have d := mul_le_mul up' c (Bridge.cnn _) (by norm_num)
    simp only [Bridge.P,Bridge.extra3,s,Bridge.Xside]
    split
    · linarith only [d,mul_le_mul_of_nonneg_right hi' (Bridge.bnn v),b]
    linarith only [qp,b,mul_le_mul_of_nonneg_right rp (Bridge.bnn v)]
  have b := (Bridge.cba q).2
  have c := (Bridge.cba q).1.trans b
  have last : q.d ≤ Bridge.A q := (le_add_of_nonneg_left q.hc).trans c
  have a : Bridge.A (Bridge.move s j q) ≤ 40*Bridge.A q := by
    simp only [Bridge.ma,Bridge.digit,s,Bridge.Xside,Bridge.extra,sub_zero,div_one]
    linarith only [clipped (1 ≤ j) xp.le h (Bridge.bnn q) b,
      clipped (2 ≤ j) (sq_nonneg _) x2 (Bridge.cnn q) c,
      clipped (3 ≤ j) (by positivity) x3 q.hd last]
  have ma : Bridge.A q ≤ Bridge.A (Bridge.move s j q) := by
    rw [Bridge.ma]
    exact le_add_of_nonneg_left (Bridge.move s j q).ha
  have y := bound (Bridge.move s j q) j (by rw [Bridge.mb])
  have z := bound q (m%4) b
  apply log_ratio (M:=51) (C:=12) qp (ma.trans (Bridge.pa s j _)) (by linarith only [a,y,qp])
    (Bridge.pa s (m%4) q) (by linarith only [z]) (specL xp (k:=2) (by decide)).1 (lo.trans h) (by norm_num)
  have d := power_lb 4
  norm_num at d
  linarith

end Pair

namespace Triple

lemma cost {x : ℝ} (l : 3 ≤ x) (h : x ≤ 4) (h1 : 1 < x) (q : Fifth.V)
    (qp : 0 < Fifth.A q) (m j : ℕ) :
    |Route.reward (Fifth.Xside h1) q m j (L x 3)| ≤ 7 := by
  let s := Fifth.Xside h1
  have xp := zero_lt_one.trans h1
  obtain ⟨lo,hi⟩ := bracketL xp (k:=3) (by decide) (by norm_num;exact l) (by norm_num;exact h)
  have hi' : L x 4 ≤ 4 := by simpa using upperL xp (by decide) hi
  have x2 : x^2 ≤ 16 := by nlinarith
  have x3 : x^3 ≤ 64 := by nlinarith [mul_le_mul x2 h xp.le (by norm_num : (0:ℝ) ≤ 16)]
  have x4 : x^4 ≤ 256 := by nlinarith [mul_le_mul x2 x2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 16)]
  have up : 1 ≤ U x := (spec xp).1.le
  have up' : x^2/U x ≤ 16 := (div_le_self (sq_nonneg _) up).trans x2
  have uu : U x ≤ 4 := by rw [←Middle.cubic_root xp]; exact lo.trans h
  have wp : 1 ≤ Fifth.W x := Fifth.w1 xp
  have w2 : x^2/Fifth.W x ≤ 16 := (div_le_self (sq_nonneg _) wp).trans x2
  have w3 : x^3/Fifth.W x ≤ 64 := (div_le_self (by positivity) wp).trans x3
  have w4 : x^3/Fifth.W x^2 ≤ 64 := (div_le_self (by positivity) (one_le_pow₀ wp)).trans x3
  have ww : Fifth.W x ≤ 4 := hi'
  have bound (v : Fifth.V) (i : ℕ) (b : Fifth.B v ≤ Fifth.A q) :
      Route.P s i v ≤ Fifth.A v + 147*Fifth.A q := by
    have c := (Fifth.cba v).1.trans b
    have d := mul_le_mul up' c (Fifth.cnn _) (by norm_num)
    simp only [Route.P,Fifth.P,Fifth.more4,Fifth.last4,s,Fifth.Xside]
    split
    · have e := (Fifth.ec v).trans c
      have f : x^2/Fifth.W x+x^3/Fifth.W x^2 ≤ 80 := by linarith
      linarith only [mul_le_mul w3 e (Fifth.enn v) (by norm_num),
        mul_le_mul f c (Fifth.cnn v) (by norm_num),mul_le_mul_of_nonneg_right ww (Fifth.bnn v),b]
    linarith only [qp,b,d,mul_le_mul_of_nonneg_right uu (Fifth.bnn v)]
  have b := (Fifth.cba q).2
  have c := (Fifth.cba q).1.trans b
  have e := (Fifth.ec q).trans c
  have last : q.e ≤ Fifth.A q := (le_add_of_nonneg_left q.hd).trans e
  have a : Fifth.A (Fifth.move s j q) ≤ 341*Fifth.A q := by
    simp only [Fifth.ma,Fifth.digit,s,Fifth.Xside,Fifth.extra,sub_zero,div_one]
    linarith only [clipped (1 ≤ j) xp.le h (Fifth.bnn q) b,
      clipped (2 ≤ j) (sq_nonneg _) x2 (Fifth.cnn q) c,
      clipped (3 ≤ j) (by positivity) x3 (Fifth.enn q) e,
      clipped (4 ≤ j) (by positivity) x4 q.he last]
  have ma : Fifth.A q ≤ Fifth.A (Fifth.move s j q) := by
    rw [Fifth.ma]
    exact le_add_of_nonneg_left (Fifth.move s j q).ha
  have y := bound (Fifth.move s j q) j (by rw [Fifth.mb])
  have z := bound q (m%5) b
  apply log_ratio (M:=600) (C:=148) qp (ma.trans (Route.pa s j _)) (by linarith only [a,y,qp])
    (Route.pa s (m%5) q) (by linarith only [z]) (specL xp (k:=3) (by decide)).1 (lo.trans h) (by norm_num)
  have d := power_lb 7
  norm_num at d
  linarith

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
