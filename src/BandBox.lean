import BandRaw
import SupportCubic
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

def Holds (a : Box) (x : ℝ) := (a.lo:ℝ) ≤ x*D ∧ x*D ≤ (a.hi:ℝ)
lemma dp : 0 < (D:ℝ) := by norm_num [D]
lemma point (n : ℕ) : Holds (pt n) n := by simp [Holds,pt]
lemma Holds.add (p : Holds a x) (q : Holds b y) : Holds (a.add b) (x+y) := by
  simp only [Holds,Box.add,Int.cast_add,add_mul]
  exact ⟨add_le_add p.1 q.1,add_le_add p.2 q.2⟩
lemma Holds.sub (p : Holds a x) (q : Holds b y) : Holds (a.sub b) (x-y) := by
  simp only [Holds,Box.sub,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub p.1 q.2,sub_le_sub p.2 q.1⟩
lemma Holds.smul (p : Holds a x) (n : ℕ) : Holds (a.smul n) (x*n) := by
  simp only [Holds,Box.smul,Int.cast_mul,Int.cast_natCast,mul_right_comm x (n:ℝ) (D:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_right p.1 (by positivity),mul_le_mul_of_nonneg_right p.2 (by positivity)⟩
lemma Holds.nn (p : Holds a x) (ok : a.nn = true) : 0 ≤ x := by
  have e : 0 ≤ a.lo := of_decide_eq_true ok
  exact nonneg_of_mul_nonneg_left ((Int.cast_nonneg.mpr e).trans p.1) dp
lemma Holds.pos (p : Holds a x) (ok : a.pos = true) : 0 < x := by
  have e : 0 < a.lo := of_decide_eq_true ok
  exact pos_of_mul_pos_left ((Int.cast_pos.mpr e).trans_le p.1) dp.le
lemma floor_le (m n : ℤ) (h : 0 < n) : ((m/n:ℤ):ℝ)*n ≤ m := by
  have z : m/n*n ≤ m := by
    have := Int.emod_nonneg m h.ne'
    have e := Int.ediv_add_emod m n
    rw [mul_comm n] at e
    linarith
  exact_mod_cast z
lemma ceil_ge (m n : ℤ) (h : 0 < n) : (m:ℝ) ≤ ((-((-m)/n):ℤ):ℝ)*n := by
  rw [Int.cast_neg,neg_mul,le_neg]
  simpa only [Int.cast_neg] using floor_le (-m) n h

lemma endpoint {l u z t A B : ℝ} (p : l ≤ z) (q : z ≤ u)
    (a : A ≤ t*l ∧ t*l ≤ B) (b : A ≤ t*u ∧ t*u ≤ B) :
    A ≤ t*z ∧ t*z ≤ B := by
  rcases le_total 0 t with h|h
  · exact ⟨a.1.trans (mul_le_mul_of_nonneg_left p h),(mul_le_mul_of_nonneg_left q h).trans b.2⟩
  exact ⟨b.1.trans (mul_le_mul_of_nonpos_left q h),(mul_le_mul_of_nonpos_left p h).trans a.2⟩

lemma Holds.mul (p : Holds a x) (q : Holds b y) : Holds (a.mul b) (x*y) := by
  let m := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let n := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have h : (m:ℝ) ≤ (y*D)*(x*D) ∧ (y*D)*(x*D) ≤ (n:ℝ) := by
    apply endpoint p.1 p.2
    · rw [mul_comm]
      apply endpoint q.1 q.2 <;> simp only [m,n,Int.cast_min,Int.cast_max,Int.cast_mul] <;>
        constructor <;> first | exact (min_le_left _ _).trans (min_le_left _ _) | exact (min_le_left _ _).trans (min_le_right _ _) | exact (le_max_left _ _).trans (le_max_left _ _) | exact (le_max_right _ _).trans (le_max_left _ _)
    rw [mul_comm]
    apply endpoint q.1 q.2 <;> simp only [m,n,Int.cast_min,Int.cast_max,Int.cast_mul] <;>
      constructor <;> first | exact (min_le_right _ _).trans (min_le_left _ _) | exact (min_le_right _ _).trans (min_le_right _ _) | exact (le_max_left _ _).trans (le_max_right _ _) | exact (le_max_right _ _).trans (le_max_right _ _)
  have H : 0 < D := Int.cast_pos.mp dp
  constructor
  · apply le_of_mul_le_mul_right _ dp
    exact (floor_le m D H).trans (h.1.trans_eq (by ring))
  apply le_of_mul_le_mul_right _ dp
  exact (show x*y*D*D=y*D*(x*D) by ring).le.trans (h.2.trans (ceil_ge n D H))

lemma Holds.inv (p : Holds a x) (h : a.pos = true) : Holds a.inv x⁻¹ := by
  have u : 0 < a.lo := of_decide_eq_true h
  have v : 0 < a.hi := Int.cast_pos.mp ((Int.cast_pos.mpr u).trans_le (p.1.trans p.2))
  have xp := p.pos h
  constructor
  · apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr v : (0:ℝ)<a.hi)
    apply (floor_le (D^2) a.hi v).trans
    rw [Int.cast_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left p.2 (mul_nonneg (inv_pos.mpr xp).le dp.le))
    apply le_of_eq
    rw [show x⁻¹*(D:ℝ)*(x*D)=(D:ℝ)^2 by rw [mul_mul_mul_comm,inv_mul_cancel₀ xp.ne',one_mul,sq]]
  apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr u : (0:ℝ)<a.lo)
  apply le_trans _ (ceil_ge (D^2) a.lo u)
  rw [Int.cast_pow]
  apply (mul_le_mul_of_nonneg_left p.1 (mul_nonneg (inv_pos.mpr xp).le dp.le)).trans
  rw [mul_mul_mul_comm,inv_mul_cancel₀ xp.ne',one_mul,sq]

lemma Holds.div (p : Holds a x) (q : Holds b y) (h : b.pos = true) :
    Holds (a.div b) (x/y) := by rw [div_eq_mul_inv];exact p.mul (q.inv h)

lemma sum_box {f : ℕ → Box} {g : ℕ → ℝ} (h : ∀ i, i < n → Holds (f i) (g i)) :
    Holds (total f n) (∑ i ∈ range n,g i) := by
  induction n with
  | zero => simpa using point 0
  | succ n ih =>
    rw [sum_range_succ,total]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

lemma every_ok {f : ℕ → Bool} (h : every f n = true) (e : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with z|z
    · exact z.symm ▸ h.2
    exact ih h.1 z
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
