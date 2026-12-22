import SharpT.Entropy
/-! The increment profiles for a two-zone counter. The correct side has a
geometric subsolution. The wrong side has a linearly inflated supersolution. -/
noncomputable section
namespace SharpT.Grade

def down (m i : ℕ) := if i ≤ m then i-2 else i-1
def back (m : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if 0 < i then f (i-1) else 0) + (if 2 ≤ i ∧ i ≤ m then f (i-2) else 0)

def wave (m : ℕ) (z a : ℝ) (i : ℕ) := a^(min i m) * z^(i-m)
def high (m : ℕ) (z a : ℝ) (i : ℕ) := wave m z a i + if i ≤ m then 0 else 1
def slow (m : ℕ) (z a : ℝ) (i : ℕ) := ((i:ℝ)+1) * high m z a i

variable {p q z a : ℝ} {m i : ℕ}

lemma wave_pos (hz : 0 < z) (ha : 0 < a) (m i : ℕ) : 0 < wave m z a i := by
  unfold wave; positivity

lemma early (z a : ℝ) (h : i ≤ m) : wave m z a i = a^i := by
  simp [wave, min_eq_left h, Nat.sub_eq_zero_of_le h]

lemma late (z a : ℝ) (h : m < i+1) : wave m z a (i+1) = z * wave m z a i := by
  unfold wave
  rw [min_eq_right (show m ≤ i+1 by omega), min_eq_right (show m ≤ i by omega),
      show i+1-m = i-m+1 by omega, pow_succ]
  ring

lemma dbl (hz : q*a^2 = p*(a+1)) (h : i+2 ≤ m) :
    q * wave m z a (i+2) = p * (wave m z a (i+1) + wave m z a i) := by
  rw [early z a h, early z a (show i+1 ≤ m by omega), early z a (show i ≤ m by omega),
    pow_add, pow_succ]
  linear_combination (a^i)*hz

theorem right_profile (hp : 0 < p) (hq' : q ≤ 1)
    (ha : 1 ≤ a) (hz : q*z=p) (he : q*a^2=p*(a+1)) (m i : ℕ) :
    q * wave m z a i - p * back m (wave m z a) i ≤ a := by
  cases i with
  | zero => simp [back, wave]; linarith
  | succ i =>
    by_cases h : i+1 ≤ m
    · cases i with
      | zero =>
        simp only [back, early z a h, show 0 < 0+1 by decide, if_true,
          show ¬(2 ≤ 0+1 ∧ 0+1 ≤ m) by omega, if_neg, add_zero, pow_one]
        simp [wave]
        nlinarith
      | succ k =>
        have hd := dbl (z:=z) he h
        simp [back,h]
        linarith
    · have hh := late z a (lt_of_not_ge h)
      simp [back,h,hh]
      linarith [congrArg (· * wave m z a i) hz]

lemma high_ge (hz : 0 < z) (ha : 1 ≤ a) (m i : ℕ) : 1 ≤ high m z a i := by
  unfold high
  split
  next h => rw [early z a h, add_zero]; exact one_le_pow₀ ha
  next => linarith [wave_pos hz (show 0 < a by linarith) m i]

lemma high_profile (hp : 0 < p) (hle : q ≤ p)
    (ha : 1 ≤ a) (hz : p*z=q) (he : p*a^2=q*(a+1)) (m i : ℕ) :
    q * back m (high m z a) i ≤ p * high m z a i := by
  cases i with
  | zero => simp [back,high,wave,hp.le]
  | succ i =>
    by_cases h : i+1 ≤ m
    · cases i with
      | zero =>
        simp [back,high,h, early z a h, wave]
        nlinarith
      | succ k =>
        have hd := dbl (z:=z) he h
        simp [back,high,h,show k+1 ≤ m by omega,show k ≤ m by omega]
        linarith
    · have hh := late z a (lt_of_not_ge h)
      simp [back,high,h,hh]
      split <;> linarith [congrArg (· * wave m z a i) hz]

theorem wrong_profile (hp : 0 < p) (hq : 0 < q) (hle : q ≤ p) (hz0 : 0 < z)
    (ha : 1 ≤ a) (hz : p*z=q) (he : p*a^2=q*(a+1)) (m i : ℕ) :
    p ≤ p * slow m z a i - q * back m (slow m z a) i := by
  have hg := high_ge hz0 ha m
  have hb : back m (slow m z a) i ≤ (i:ℝ)*back m (high m z a) i := by
    unfold back slow
    rw [mul_add]
    apply add_le_add
    · split
      next h =>
        rw [Nat.cast_sub h, Nat.cast_one,sub_add_cancel]
      next => simp
    · split
      next h =>
        apply mul_le_mul_of_nonneg_right _ (by linarith [hg (i-2)])
        rw [Nat.cast_sub h.1]; norm_num; linarith
      next => simp
  have h := mul_le_mul_of_nonneg_left (high_profile hp hle ha hz he m i) (Nat.cast_nonneg i : (0:ℝ) ≤ i)
  rw [slow]
  linarith [mul_le_mul_of_nonneg_left hb hq.le, mul_le_mul_of_nonneg_left (hg i) hp.le]

end SharpT.Grade
