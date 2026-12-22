import Frontier.General
noncomputable section
namespace SharpT.Frontier
open Real Finset Grade
variable {s t : Word} {v : ℝ} {n k : ℕ}
def gain (s : Word) (v : ℝ) (n : ℕ) := v^n*Z s v⁻¹ n
def tailSum (A : ℕ → ℝ) (n k : ℕ) := acc A n - acc A (n-k)
@[simp] lemma gain0 : gain s v 0=1 := by simp [gain]
@[simp] lemma tail0 (A : ℕ → ℝ) (n : ℕ) : tailSum A n 0=0 := by simp [tailSum]
lemma tail_next (A : ℕ → ℝ) (n k : ℕ) :
    tailSum A (n+1) (k+1)=A n+tailSum A n k := by
  unfold tailSum
  rw [acc_next,Nat.succ_sub_succ]; ring
lemma tail_mono {A B : ℕ → ℝ} {h : ℝ} (hk : k ≤ n)
    (e : ∀ j, n-k ≤ j → j < n → A j ≤ h*B j) :
    tailSum A n k ≤ h*tailSum B n k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tail_next,tail_next,mul_add]
      exact add_le_add (e n (by omega) (by omega)) (ih (by omega)
        (fun j hj hj' => e j (by omega) (by omega)))
lemma gain_part (vp : 0 < v) (hk : k ≤ n) :
    v^n * part s v⁻¹ n k = v*tailSum (gain s v) n k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [next,pow_succ,tail_next,mul_add,mul_add v (gain s v n),
        show v^n*v*(v⁻¹*part s v⁻¹ n k)=v^n*part s v⁻¹ n k by field_simp; ring,ih (by omega)]
      unfold gain; ring
lemma gain_eq (vp : 0 < v) (hs : Lad s) (hn : 0 < n) :
    gain s v n = v*tailSum (gain s v) n (s n) := by
  unfold gain
  rw [recur _ hn]
  exact gain_part vp (hs n)
lemma gain_pos (vp : 0 < v) (live : Live s n) : 0 < gain s v n :=
  mul_pos (pow_pos vp _) (Z_pos live (by positivity))
lemma gain_shift {m : ℕ} (vp : 0 < v) (hs : Lad s) (ht : Lad t)
    (e : ∀ i, 0 < i → i ≤ n → t (m+i)=s i) :
    gain t v (m+n)=gain t v m * gain s v n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with z|p
  · simp [z]
  have l := hs n
  have u (j k : ℕ) (h : j ≤ n) (hk : k ≤ j) :
      tailSum (gain t v) (m+j) k = gain t v m * tailSum (gain s v) j k := by
    induction k generalizing j with
    | zero => simp
    | succ k step =>
      cases j with
      | zero => omega
      | succ j =>
        rw [← Nat.add_assoc,tail_next,tail_next,mul_add,
          ih j (by omega) (fun i hi hj => e i hi (by omega)),step j (by omega) (by omega)]
  rw [gain_eq vp ht (by omega : 0 < m+n),gain_eq vp hs p,e n p le_rfl,u n _ le_rfl l]
  ring
end SharpT.Frontier
