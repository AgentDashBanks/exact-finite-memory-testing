import Frontier.Law
noncomputable section
namespace SharpT.Frontier
open Real
def crop (s : Word) (n i : ℕ) := min i (s (n+i))
lemma crop_lad (s : Word) (n : ℕ) : Lad (crop s n) := fun _ => min_le_left _ _
lemma crop_live {s : Word} {n i : ℕ} (h : Live s (n+i)) : Live (crop s n) i :=
  fun j hj hji => lt_min hj (h _ (by omega) (by omega))

lemma slice_bound {n : ℕ} {s : Word} {v w a b : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (first : ∀ k, a*part (crop s n) v 1 (min 1 k) ≤ part s v (n+1) k ∧
      part s w (n+1) k ≤ b*part (crop s n) w 1 (min 1 k))
    (i : ℕ) (hi : 0 < i) (k : ℕ) :
    a*part (crop s n) v i (min i k) ≤ part s v (n+i) k ∧
    part s w (n+i) k ≤ b*part (crop s n) w i (min i k) := by
  induction i generalizing k with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with e|p
    · subst i; exact first k
    cases k with
    | zero => simp
    | succ k =>
      have t := ih p (s (n+i))
      have u := ih p k
      rw [show min (i+1) (k+1)=min i k+1 by omega,← Nat.add_assoc,next,next,next,next,
        recur v p,recur w p,recur v (by omega : 0 < n+i),recur w (by omega : 0 < n+i)]
      unfold crop at *
      constructor
      · linarith only [t.1,mul_le_mul_of_nonneg_left u.1 hv]
      · linarith only [t.2,mul_le_mul_of_nonneg_left u.2 hw]

lemma cut {n i : ℕ} {s : Word} {x z : ℝ} (xp : 0 < x) (zp : 0 < z) (zh : z ≤ 1/2)
    (hi : 0 < i) (h : Live s n) :
    Z s x n * Z (crop s n) x i ≤ Z s x (n+i) ∧
    Z s z (n+i) ≤ (Z s z n / (1-z)) * Z (crop s n) z i := by
  have t (k : ℕ) : Z s x n*part (crop s n) x 1 (min 1 k) ≤ part s x (n+1) k ∧
      part s z (n+1) k ≤ Z s z n/(1-z)*part (crop s n) z 1 (min 1 k) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [min_eq_left (by omega : 1 ≤ k+1)]
      simp only [next,part0,mul_zero,add_zero,Z0,mul_one]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg xp.le (part_nn xp.le))
      · rw [le_div_iff₀ (by linarith : 0 < 1-z),mul_comm,← next]
        exact tail_cap h zp.le zh _
  rw [recur x hi,recur z hi,recur x (by omega : 0 < n+i),recur z (by omega : 0 < n+i)]
  exact slice_bound xp.le zp.le t i hi (s (n+i))
end SharpT.Frontier
