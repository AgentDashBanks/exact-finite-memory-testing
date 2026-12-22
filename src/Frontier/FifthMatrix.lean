import Frontier.FifthExp
noncomputable section
namespace SharpT.Frontier.Nine.Fifth
open Real Grade Filter Topology

structure V where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  he : 0 ≤ e
def E (q : V) := q.d+q.e
def C (q : V) := q.c+E q
lemma enn (q : V) : 0 ≤ E q := add_nonneg q.hd q.he
lemma ec (q : V) : E q ≤ C q := le_add_of_nonneg_left q.hc
def B (q : V) := q.b+C q
def A (q : V) := q.a+B q
lemma cnn (q : V) : 0 ≤ C q := add_nonneg q.hc (enn q)
lemma bnn (q : V) : 0 ≤ B q := add_nonneg q.hb (cnn q)
lemma ann (q : V) : 0 ≤ A q := add_nonneg q.ha (bnn q)
lemma cba (q : V) : C q ≤ B q ∧ B q ≤ A q :=
  ⟨le_add_of_nonneg_left q.hb,le_add_of_nonneg_left q.ha⟩
structure Side where
  v : ℝ
  w : ℝ
  vp : 0 < v
  wp : 0 ≤ w
  wl : w < 1
def extra (s : Side) := s.v^4/(1-s.w)
def last4 (s : Side) := s.v^3/W s.v
def more4 (s : Side) := s.v^2/W s.v+s.v^3/W s.v^2
def digit (j : ℕ) (v u w t : ℝ) (q : V) :=
  (if 1 ≤ j then v else 0)*B q + (if 2 ≤ j then u else 0)*C q +
  (if 3 ≤ j then w else 0)*E q + (if 4 ≤ j then t else 0)*q.e
def move (s : Side) (j : ℕ) (q : V) : V where
  a := digit j s.v (s.v^2) (s.v^3) (extra s) q
  b := q.a
  c := q.b
  d := q.c+s.w*q.d
  e := (1-s.w)*q.d+q.e
  ha := by
    have := s.vp; have := sub_pos.mpr s.wl; have := bnn q
    have := cnn q; have := enn q; have := q.he
    unfold digit extra
    split_ifs <;> positivity
  hb := q.ha
  hc := q.hb
  hd := add_nonneg q.hc (mul_nonneg s.wp q.hd)
  he := add_nonneg (mul_nonneg (sub_nonneg.mpr s.wl.le) q.hd) q.he
lemma me (s : Side) (j : ℕ) (q : V) : E (move s j q) = C q := by
  simp only [E,C,move]; ring
lemma mc (s : Side) (j : ℕ) (q : V) : C (move s j q) = B q := by rw [C,me]; rfl
lemma mb (s : Side) (j : ℕ) (q : V) : B (move s j q) = A q := by rw [B,mc]; rfl
lemma ma (s : Side) (j : ℕ) (q : V) :
    A (move s j q) = digit j s.v (s.v^2) (s.v^3) (extra s) q + A q := by rw [A,mb]; rfl
def P (s : Side) (_j : ℕ) (q : V) :=
  A q + (W s.v-1)*B q + more4 s*C q + last4 s*E q
lemma extra_nn (s : Side) : 0 ≤ more4 s ∧ 0 ≤ last4 s := by
  have := s.vp; have := wp s.vp
  unfold more4 last4; constructor <;> positivity
lemma pa (s : Side) (j : ℕ) (q : V) : A q ≤ P s j q := by
  unfold P
  linarith [mul_nonneg (sub_nonneg.mpr (w1 s.vp)) (bnn q),
    mul_nonneg (extra_nn s).1 (cnn q),mul_nonneg (extra_nn s).2 (enn q)]
lemma p4 (s : Side) (q : V) (j : ℕ) :
    P s 3 (move s 3 q) = W s.v * P s j q := by
  have p := wp s.vp
  simp only [P,ma,mb,mc,me,digit,last4,more4]
  norm_num
  field_simp
  linear_combination - (B q * W s.v ^ 2) * weq s.vp

def dot (r : Row) (q : V) := (r.a:ℝ)*q.a + r.b*q.b + r.c*q.c + r.d*q.d + r.e*q.e
def Inside (l h : Box) (s : Side) :=
  val l.v ≤ s.v ∧ s.v ≤ val h.v ∧ val l.v2 ≤ s.v^2 ∧ s.v^2 ≤ val h.v2 ∧
  val l.v3 ≤ s.v^3 ∧ s.v^3 ≤ val h.v3 ∧
  val l.tail ≤ extra s ∧ extra s ≤ val h.tail ∧ val l.stay ≤ s.w ∧ s.w ≤ val h.stay ∧
  val l.shift ≤ 1-s.w ∧ 1-s.w ≤ val h.shift ∧ val l.r ≤ W s.v ∧ W s.v ≤ val h.r ∧
  val l.more ≤ more4 s ∧ more4 s ≤ val h.more ∧ val l.last ≤ last4 s ∧ last4 s ≤ val h.last
def acct (p : Box) (j : ℕ) (q : V) (r : Row) :=
  (r.a:ℝ)*digit j (val p.v) (val p.v2) (val p.v3) (val p.tail) q +
  r.b*q.a + r.c*q.b + r.d*(q.c + val p.stay*q.d) + r.e*(val p.shift*q.d+q.e)
set_option maxHeartbeats 1000000 in
lemma pull_eq (p : Box) (j : ℕ) (q : V) (r : Row) :
    dot (pull p j r) q = D*acct p j q r := by
  simp only [pull,dot,acct,digit,B,C,E,val,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
  have e := dp.ne'
  split_ifs <;> field_simp <;> ring

lemma step_bounds {l h : Box} {s : Side} (e : Inside l h s) (j : ℕ) (q : V) (r : Row) :
    dot (pull l j r) q ≤ D*dot r (move s j q) ∧
    D*dot r (move s j q) ≤ dot (pull h j r) q := by
  obtain ⟨v,V',u,U',y,Y',t,T',w,W',d,D',_⟩ := e
  have dig {v u y t v' u' y' t' : ℝ} (a : v ≤ v') (b : u ≤ u') (f : y ≤ y') (c : t ≤ t') :
      digit j v u y t q ≤ digit j v' u' y' t' q := by
    have mul {i : ℕ} {n m z : ℝ} (p : n ≤ m) (a : 0 ≤ z) :
        (if i ≤ j then n else 0)*z ≤ (if i ≤ j then m else 0)*z :=
      mul_le_mul_of_nonneg_right (by split; exact p; exact le_rfl) a
    exact add_le_add (add_le_add (add_le_add (mul a (bnn q)) (mul b (cnn q)))
      (mul f (enn q))) (mul c q.he)
  rw [pull_eq,pull_eq]
  constructor
  · apply mul_le_mul_of_nonneg_left _ dp.le
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (dig v u y t) (Nat.cast_nonneg _)) le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right w q.hd)) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right d q.hd) le_rfl) (Nat.cast_nonneg _))
  · apply mul_le_mul_of_nonneg_left _ dp.le
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (dig V' U' Y' T') (Nat.cast_nonneg _)) le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right W' q.hd)) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right D' q.hd) le_rfl) (Nat.cast_nonneg _))
end SharpT.Frontier.Nine.Fifth
