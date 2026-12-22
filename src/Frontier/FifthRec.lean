import Frontier.FifthMatrix
noncomputable section
namespace SharpT.Frontier.Nine.Fifth
open Real Grade Filter Topology

def seed : V := ⟨1,0,0,0,0,by norm_num,le_rfl,le_rfl,le_rfl,le_rfl⟩
def letter (s : Word) (i : ℕ) := min (s (i+1)-1) 4
def state (s : Word) (v : Side) : ℕ → V
  | 0 => seed
  | i+1 => move v (letter s i) (state s v i)

def rest (s : Side) (q : V) : ℕ → ℝ
  | 0 => 0
  | 1 => B q
  | 2 => B q+s.v*C q
  | 3 => B q+s.v*C q+s.v^2*E q
  | _+4 => B q+s.v*C q+s.v^2*E q+s.v^3/(1-s.w)*q.e
lemma rest_nn (s : Side) (q : V) (k : ℕ) : 0 ≤ rest s q k := by
  have b := bnn q; have c := cnn q; have d := q.he; have := enn q
  have p := s.vp; have u := sub_pos.mpr s.wl
  match k with
  | 0 => exact le_rfl
  | 1 => exact b
  | 2 => rw [rest]; positivity
  | 3 => rw [rest]; positivity
  | _+4 => rw [rest]; positivity
lemma extend (s : Side) (q : V) (j k : ℕ) :
    rest s (move s j q) (k+4) =
      A q+s.v*(B q+s.v*C q+s.v^2*E q + s.w*s.v^2/(1-s.w)*q.e) := by
  rw [rest,mb,mc,me]
  change A q+s.v*B q+s.v^2*C q+s.v^3/(1-s.w)*((1-s.w)*q.d+q.e) = _
  have d := (sub_pos.mpr s.wl).ne'
  unfold E
  field_simp
  ring
lemma head (s : Side) (q : V) (k : ℕ) :
    A (move s (min k 4) q) = A q+s.v*rest s q k := by
  rw [ma]
  have d := (sub_pos.mpr s.wl).ne'
  match k with
  | 0 => norm_num [digit,rest]
  | 1 => norm_num [digit,rest]; ring
  | 2 => norm_num [digit,rest]; ring
  | 3 => norm_num [digit,rest]; ring
  | n+4 =>
    rw [min_eq_right (by omega : 4 ≤ n+4)]
    norm_num [digit,rest,extra]; field_simp; ring

variable {s : Word} {v : Side} {n : ℕ}
lemma rec_head (v : Side) (h : 0 < s (n+1)) :
    Z s v.v (n+1) = Z s v.v n + v.v*part s v.v n (s (n+1)-1) := by
  rw [recur v.v (by omega : 0 < n+1),show s (n+1)=s (n+1)-1+1 by omega,next]
  simp

theorem high (h : Live s n) (e : v.w=v.v) :
    Z s v.v n ≤ A (state s v n) ∧ ∀ k, part s v.v n k ≤ rest v (state s v n) k := by
  induction n with
  | zero =>
    constructor
    · norm_num [state,A,B,C,E,seed]
    intro k; rw [zero_part]; exact rest_nn _ _ _
  | succ n ih =>
    obtain ⟨a,r⟩ := ih (live_le h (by omega))
    rw [state]
    constructor
    · rw [rec_head v (h _ (by omega) le_rfl),letter,head]
      exact add_le_add a (mul_le_mul_of_nonneg_left (r _) v.vp.le)
    intro k
    match k with
    | 0 => simp [rest]
    | 1 => rw [next,rest,part0,mul_zero,add_zero,mb]; exact a
    | 2 =>
      rw [next,rest,mb,mc]
      exact add_le_add a (mul_le_mul_of_nonneg_left (r 1) v.vp.le)
    | 3 =>
      have d := mul_le_mul_of_nonneg_left (r 2) v.vp.le
      rw [rest] at d
      rw [next,rest,mb,mc,me]
      linarith only [d,a]
    | i+4 =>
      rw [next,extend]
      apply add_le_add a (mul_le_mul_of_nonneg_left _ v.vp.le)
      apply (r _).trans
      rw [e,show v.v*v.v^2=v.v^3 by ring]
      cases i with
      | zero =>
        rw [rest]
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (pow_nonneg v.vp.le 3)
          (sub_nonneg.mpr (e ▸ v.wl.le))) (state s v n).he)
      | succ i => rw [rest,e]

theorem low (h : Live s n) (e : v.w=0) :
    A (state s v n) ≤ Z s v.v n ∧ ∀ k, rest v (state s v n) k ≤ part s v.v n k := by
  induction n with
  | zero =>
    constructor
    · norm_num [state,A,B,C,E,seed]
    intro k
    match k with
    | 0 | 1 | 2 | 3 | _+4 => simp [rest,state,B,C,E,seed]
  | succ n ih =>
    obtain ⟨a,r⟩ := ih (live_le h (by omega))
    rw [state]
    constructor
    · rw [rec_head v (h _ (by omega) le_rfl),letter,head]
      exact add_le_add a (mul_le_mul_of_nonneg_left (r _) v.vp.le)
    intro k
    match k with
    | 0 => simp [rest]
    | 1 => rw [next,rest,part0,mul_zero,add_zero,mb]; exact a
    | 2 =>
      rw [next,rest,mb,mc]
      exact add_le_add a (mul_le_mul_of_nonneg_left (r 1) v.vp.le)
    | 3 =>
      have d := mul_le_mul_of_nonneg_left (r 2) v.vp.le
      rw [rest] at d
      rw [next,rest,mb,mc,me]
      linarith only [d,a]
    | i+4 =>
      rw [next,extend,e,zero_mul,zero_div,zero_mul,add_zero]
      apply add_le_add a (mul_le_mul_of_nonneg_left _ v.vp.le)
      apply le_trans _ (r _)
      cases i with
      | zero => exact le_rfl
      | succ i =>
        rw [rest,e,sub_zero,div_one]
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg v.vp.le 3) (state s v n).he)

lemma state_pos (s : Word) (v : Side) (n : ℕ) : 0 < A (state s v n) := by
  induction n with
  | zero => norm_num [A,B,C,E,state,seed]
  | succ n ih =>
    rw [state,ma]
    exact add_pos_of_nonneg_of_pos (move v (letter s n) (state s v n)).ha ih

end SharpT.Frontier.Nine.Fifth
