import Frontier.BridgeExp
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

structure V where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
attribute [local simp] V.ha V.hb V.hc V.hd
def C (q : V) := q.c+q.d
def B (q : V) := q.b+C q
def A (q : V) := q.a+B q
lemma cnn (q : V) : 0 ≤ C q := add_nonneg q.hc q.hd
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
def extra (s : Side) := s.v^3/(1-s.w)
def extra3 (s : Side) := s.v^2/U s.v
def digit (j : ℕ) (v u t : ℝ) (q : V) :=
  (if 1 ≤ j then v else 0)*B q + (if 2 ≤ j then u else 0)*C q +
  (if 3 ≤ j then t else 0)*q.d
def move (s : Side) (j : ℕ) (q : V) : V where
  a := digit j s.v (s.v^2) (extra s) q
  b := q.a
  c := q.b+s.w*q.c
  d := (1-s.w)*q.c+q.d
  ha := by
    have := s.vp
    have d := sub_pos.mpr s.wl
    have := bnn q
    have := cnn q
    have := q.hd
    unfold digit extra
    split_ifs <;> positivity
  hb := q.ha
  hc := add_nonneg q.hb (mul_nonneg s.wp q.hc)
  hd := add_nonneg (mul_nonneg (sub_nonneg.mpr s.wl.le) q.hc) q.hd
lemma mc (s : Side) (j : ℕ) (q : V) : C (move s j q) = B q := by
  simp only [C,B,move]; ring
lemma mb (s : Side) (j : ℕ) (q : V) : B (move s j q) = A q := by
  rw [B,mc]; rfl
lemma ma (s : Side) (j : ℕ) (q : V) :
    A (move s j q) = digit j s.v (s.v^2) (extra s) q + A q := by rw [A,mb]; rfl
def P (s : Side) (j : ℕ) (q : V) :=
  if j=2 then A q + (U s.v-1)*B q + extra3 s*C q else A q + (R s.v-1)*B q
lemma pa (s : Side) (j : ℕ) (q : V) : A q ≤ P s j q := by
  have h := mul_nonneg (sub_nonneg.mpr (spec s.vp).1.le) (bnn q)
  have k := mul_nonneg (div_nonneg (sq_nonneg s.v) (Upos s.vp).le) (cnn q)
  have u := mul_nonneg (sub_nonneg.mpr (R_gt s.vp).le) (bnn q)
  unfold P extra3; split <;> linarith
lemma p2 (s : Side) (q : V) {j : ℕ} (h : j ≠ 2) :
    P s 1 (move s 1 q) = R s.v * P s j q := by
  simp only [P,if_neg h,show (1:ℕ) ≠ 2 by decide,if_false,ma,mb,digit]
  norm_num
  linear_combination - B q * R_eq s.vp
lemma p3 (s : Side) (q : V) :
    P s 2 (move s 2 q) = U s.v * P s 2 q := by
  have p := Upos s.vp
  have e : U s.v ^ 3 = U s.v ^ 2 + s.v*U s.v + s.v^2 := by
    simpa [root] using characteristic (k:=3) s.vp
  simp only [P,if_true,ma,mb,mc,digit,extra3]
  norm_num
  field_simp
  linear_combination - B q * e

def dot (r : Row) (q : V) := (r.a:ℝ)*q.a + r.b*q.b + r.c*q.c + r.d*q.d
lemma dot_nn (r : Row) (q : V) : 0 ≤ dot r q := by
  unfold dot
  have := q.ha; have := q.hb; have := q.hc; have := q.hd
  positivity
def Inside (l h : Box) (s : Side) :=
  val l.v ≤ s.v ∧ s.v ≤ val h.v ∧
  val l.v2 ≤ s.v^2 ∧ s.v^2 ≤ val h.v2 ∧
  val l.tail ≤ extra s ∧ extra s ≤ val h.tail ∧
  val l.stay ≤ s.w ∧ s.w ≤ val h.stay ∧
  val l.shift ≤ 1-s.w ∧ 1-s.w ≤ val h.shift ∧
  val l.r ≤ R s.v ∧ R s.v ≤ val h.r ∧
  val l.u ≤ U s.v ∧ U s.v ≤ val h.u ∧
  val l.more ≤ extra3 s ∧ extra3 s ≤ val h.more

def acct (p : Box) (j : ℕ) (q : V) (r : Row) :=
  (r.a:ℝ)*digit j (val p.v) (val p.v2) (val p.tail) q +
  r.b*q.a + r.c*(q.b + val p.stay*q.c) + r.d*(val p.shift*q.c+q.d)
lemma pull_eq (p : Box) (j : ℕ) (q : V) (r : Row) :
    dot (pull p j r) q = D*acct p j q r := by
  simp only [pull,dot,acct,digit,B,C,val,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
  have e := dp.ne'
  split_ifs <;> field_simp <;> ring

lemma step_bounds {l h : Box} {s : Side} (e : Inside l h s) (j : ℕ) (q : V) (r : Row) :
    dot (pull l j r) q ≤ D*dot r (move s j q) ∧
    D*dot r (move s j q) ≤ dot (pull h j r) q := by
  obtain ⟨v,V',u,U',t,T',w,W',d,D',_⟩ := e
  have dig {v u t v' u' t' : ℝ} (a : v ≤ v') (b : u ≤ u') (c : t ≤ t') :
      digit j v u t q ≤ digit j v' u' t' q :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by split <;> first | assumption | exact le_rfl) (bnn q))
      (mul_le_mul_of_nonneg_right (by split <;> first | assumption | exact le_rfl) (cnn q)))
      (mul_le_mul_of_nonneg_right (by split <;> first | assumption | exact le_rfl) q.hd)
  rw [pull_eq,pull_eq]
  constructor
  · apply mul_le_mul_of_nonneg_left _ dp.le
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (dig v u t) (Nat.cast_nonneg _)) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right w q.hc)) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right d q.hc) le_rfl) (Nat.cast_nonneg _))
  · apply mul_le_mul_of_nonneg_left _ dp.le
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (dig V' U' T') (Nat.cast_nonneg _)) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right W' q.hc)) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right D' q.hc) le_rfl) (Nat.cast_nonneg _))

end SharpT.Frontier.Nine.Bridge
