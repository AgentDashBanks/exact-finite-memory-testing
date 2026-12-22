import Frontier.IntMass
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {p q a r c D : ℝ} {w : Word}

def deficit (M : ℕ → ℝ) (D : ℝ) (i : ℕ) := max 0 (D-dropLog M i)
def past (h : ℕ → ℝ) (k i : ℕ) := ∑ j ∈ range k, if j < i then h (i-1-j) else 0
lemma past_sum (h : ℕ → ℝ) (hp : ∀ i, 0≤h i) (k n : ℕ) :
    ∑ i ∈ range n, past h k (i+1) ≤ (k:ℝ) * ∑ i ∈ range (n+1), h i := by
  unfold past
  rw [sum_comm]
  apply le_trans (b:=∑ _j ∈ range k, ∑ i ∈ range (n+1), h i)
  · apply sum_le_sum
    intro j hj
    clear hj
    induction n generalizing j with
    | zero => simp [hp]
    | succ n ih =>
      cases j with
      | zero =>
        simp only [Nat.add_sub_cancel,tsub_zero, Nat.succ_pos,if_true]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hp i)
      | succ j =>
        rw [sum_range_succ']
        simp only [Nat.succ_lt_succ_iff,lt_self_iff_false,not_lt_zero',if_false,add_zero,
          Nat.add_sub_cancel,Nat.add_sub_add_right] at *
        exact (ih j).trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hp i))
  simp

lemma logPast (M : ℕ → ℝ) (D : ℝ) (hi : k ≤ i) :
    (k:ℝ)*D-(log (M (i-k))-log (M i)) ≤ past (deficit M D) k i := by
  induction k with
  | zero => simp [past]
  | succ k ih =>
    specialize ih (by omega)
    unfold past at *
    rw [sum_range_succ,if_pos (by omega : k < i)]
    have v := le_max_right (0:ℝ) (D-dropLog M (i-1-k))
    unfold dropLog at v
    rw [show i-1-k+1=i-k by omega] at v
    rw [show i-(k+1)=i-1-k by omega,Nat.cast_succ]
    have l :
       (↑k+1)*D-(log (M (i-1-k))-log (M i)) ≤ (∑ j ∈ range k, (if j < i then deficit M D (i-1-j) else 0)) +
         (D-(log (M (i-1-k))-log (M (i-k)))) := by linarith only [ih]
    apply l.trans
    apply add_le_add le_rfl
    unfold deficit dropLog
    rw [show i-1-k+1=i-k by omega]; exact v

def center (k : ℕ) (p q r : ℝ) := -log r + ((1-r)/r)/(1-k*((1-r)/r))*
    (log (p*q^k) - (log (1-r)+k*log r))

lemma drop_bound (hp : 0<p) (hq : 0<q) (hr : 0<r) (hl : r<1)
    (cl : (k:ℝ)*((1-r)/r)<1)
    (M : ℕ → ℝ) (pos : ∀ i, 0<M i)
    (eq : M (i+1) + p*q^k*M (i-k) = M i) (hi : k ≤ i) :
    deficit M (center k p q r) i ≤ (1-r)/r * past (deficit M (center k p q r)) k i := by
  have cp := div_pos (sub_pos.mpr hl) hr
  have l := tangent hr (sub_pos.mpr hl) (div_pos (pos (i+1)) (pos i))
    (div_pos (mul_pos (mul_pos hp (pow_pos hq k)) (pos (i-k))) (pos i))
    (by ring) (by rw [←add_div,eq,div_self (pos i).ne'])
  rw [log_div (pos _).ne' (pos _).ne',log_div (mul_pos (mul_pos hp (pow_pos hq k)) (pos (i-k))).ne' (pos _).ne',
    log_mul (by positivity) (pos _).ne'] at l
  let D := center k p q r
  have e : (1-k*((1-r)/r))*(D+log r) = ((1-r)/r)*(log (p*q^k)-(log (1-r)+k*log r)) := by
    dsimp [D,center]
    have hl' := (sub_pos.mpr cl).ne'
    rw [add_right_comm,neg_add_cancel,zero_add,←mul_assoc,mul_div_cancel₀ _ hl']
  apply max_le
  · apply mul_nonneg cp.le
    exact sum_nonneg fun j _ => by split; exact le_max_left _ _;exact le_rfl
  unfold dropLog
  change D-_ ≤ _ * past (deficit M D) k i
  linarith only [l,e,mul_le_mul_of_nonneg_left (logPast M D hi) cp.le]

end SharpT.Frontier.Integers
