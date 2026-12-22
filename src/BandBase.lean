import BandSeed
import BandBox
import ShiftWeight
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

open Middle
lemma mass_eq (a k : ℕ) : rawMass a k = digitMass a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rawMass,digitMass,ih];rfl

lemma root_eq (k i a : ℕ) : root k i a = testRoot k i a := by
  simp only [root,testRoot,mass_eq,scale18]

lemma probe_box {p q : ℕ} (l : probe p ≤ x) (u : x ≤ probe q) :
    Holds (bind p q) x := by
  have z : (0:ℝ)<scale18 := by norm_num [scale18]
  have h : (D:ℝ) = scale18 := by norm_num [D,scale18]
  simp only [Holds,bind,Int.cast_natCast,h]
  exact ⟨(div_le_iff₀ z).mp l,(le_div_iff₀ z).mp u⟩
lemma probe_exact (p : ℕ) : Holds (bind p p) (probe p) := probe_box le_rfl le_rfl

lemma one : Holds (pt 1) 1 := by simpa using point 1
lemma two : Holds (pt 2) 2 := by simpa using point 2
lemma three : Holds (pt 3) 3 := by simpa using point 3
lemma four : Holds (pt 4) 4 := by simpa using point 4
lemma third_ok (h : Holds a x) : Holds a.third (cubic x) := by
  have q := (h.sub ((h.mul h).div two (by decide))).add (((h.mul h).mul h).div three (by decide))
  simpa only [cubic,pow_succ,pow_zero,one_mul] using q

lemma fourth_ok (h : Holds a x) : Holds a.fourth (cubic x-x^4/4) := by
  rw [show x^4=(x*x)*(x*x) by ring]
  exact (third_ok h).sub (((h.mul h).mul (h.mul h)).div four (by decide))

lemma ratio_band {t d : ℝ} (p : 0 ≤ t) (u : t ≤ 1) (e : d = log (1+t)) (q : 0 < d) :
    - (t*t) ≤ t/d-(1+t/2) ∧ t/d-(1+t/2) ≤ t*t := by
  have r := log_bracket p
  rw [←e] at r
  have p2 := sq_nonneg t
  have p3 : 0 ≤ t^3 := by positivity
  have p4 : 0 ≤ t^4 := by positivity
  have h : t^4 ≤ t^3 := pow_le_pow_of_le_one p u (by decide)
  have m : t-t^2/2 ≤ d := by unfold cubic at r;linarith only [r.1,h,p3]
  have n : 0 ≤ -(t*t)+(1+t/2) := by nlinarith
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ q]
    have a := mul_le_mul_of_nonneg_left r.2 n
    unfold cubic at a
    linarith only [a,p3,h,show 0 ≤ t^5 by positivity]
  rw [sub_le_iff_le_add,div_le_iff₀ q]
  linarith only [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ t*t+(1+t/2)),h,p3]

lemma half_ok {d : ℝ} (h : Holds a x) (p : 0 ≤ x) (u : x ≤ 1) (e : d = log (1+x)) (q : 0 < d) :
    Holds a.half (x/d) := by
  have t := ratio_band p u e q
  have z := (h.mul h).2
  have s : Holds (a.mul a).symm (x/d-(1+x/2)) := by
    simp only [Holds,Box.symm,Int.cast_neg]
    refine ⟨?_,(mul_le_mul_of_nonneg_right t.2 dp.le).trans z⟩
    have w := mul_le_mul_of_nonneg_right t.1 dp.le
    rw [neg_mul] at w
    exact (neg_le_neg z).trans w
  have w := (one.add (h.div two (by decide))).add s
  rwa [show 1+x/2+(x/d-(1+x/2)) = x/d by ring] at w

def Fit (u : Data) (k : ℕ) (x : ℝ) :=
  let T := x/L x k
  let S := x/L x (k+1)
  Holds u.t T ∧ Holds u.s S ∧ Holds u.d (dg x k) ∧
  Holds u.z ((T-S)/dg x k) ∧ Holds u.lam (1-Shift.discount k/3)

lemma price_ok (hk : 0 < k) :
    Holds ((pt 1).sub ((pt (if k=11 then 27 else 31)).div (pt (15*k)))) (1-Shift.discount k/3) := by
  have p : (pt (15*k)).pos = true := by
    simp only [Box.pos,pt,decide_eq_true_eq,D]
    positivity
  have h := one.sub ((point (if k=11 then 27 else 31)).div (point (15*k)) p)
  convert h using 1
  have kp : (0:ℝ)<k := by positivity
  unfold Shift.discount
  split_ifs <;> push_cast <;> first | subst k; norm_num | norm_num;field_simp;ring
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
