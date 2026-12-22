import SupportBand
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset
set_option maxHeartbeats 2400000

def older (y : ℕ → ℝ) (b m : ℕ) := ∑ j ∈ range m, y (b+(j+1))

/-- Only finitely many rows of a positive history are constrained. -/
def Strip (x : ℝ) (k D : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ j, 0 < y j) ∧ ∀ b, b < D →
     x*y b = older y b k ∨ x*y b = older y b (k+1)

variable {n : ℕ} [NeZero n] {x t : ℝ} {k : ℕ}
def reverseHistory (t : ℝ) (v : Fin n → ℝ) (i : Fin n) (b : ℕ) :=
  t^b * v (i-(b:Fin n))

lemma reverse_strip (tp : 0 < t) (v : Fin n → ℝ) (vp : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (law : ∀ i, x*v i = transfer (sizes k u) t v i)
    (D : ℕ) (i : Fin n) : Strip x k D (reverseHistory t v i) := by
  refine ⟨fun j => mul_pos (pow_pos tp _) (vp _),?_⟩
  intro b _
  have e : x*reverseHistory t v i b =
      older (reverseHistory t v i) b (sizes k u (i-b)) := by
    unfold reverseHistory older
    rw [mul_left_comm,law]
    unfold transfer
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change t^b*(t^(j+1)*v (i-(b:Fin n)-((j+1:ℕ):Fin n))) =
      t^(b+(j+1))*v (i-((b+(j+1):ℕ):Fin n))
    rw [pow_add t b,Nat.cast_add b,←sub_sub, mul_assoc]
  unfold sizes at e
  split at e
  · exact Or.inl e
  · exact Or.inr e

def factorY (h : ℕ) (t : ℝ) (v : Fin n → ℝ) (i : Fin n) :=
  t^h/v (-1)/t^(h+(i.val+1))

lemma factorY_pos (h : ℕ) (tp : 0 < t) (v : Fin n → ℝ) (vp : ∀ i, 0 < v i)
    (i : Fin n) : 0 < factorY h t v i :=
  div_pos (div_pos (pow_pos tp _) (vp _)) (pow_pos tp _)

lemma history_entry (h : ℕ) (tp : 0 < t) (v : Fin n → ℝ) (i : Fin n)
    (j : ℕ) (le : j ≤ h) :
    profileY h t v (h+(i.val+1)-j) = factorY h t v i*reverseHistory t v i j := by
  let l := h+(i.val+1)
  have hj : j ≤ l := by unfold l;omega
  have sub : ((l-j:ℕ):Fin n)-(h:Fin n)-1 = i-(j:Fin n) := by
    rw [Nat.cast_sub hj]
    unfold l
    rw [Nat.cast_add,Nat.cast_add,Fin.cast_val_eq_self,Nat.cast_one]
    abel
  have pi : t^l = t^j*t^(l-j) := by rw [←pow_add,Nat.add_sub_of_le hj]
  change t^h/v (-1)*v (((l-j:ℕ):Fin n)-(h:Fin n)-1)/t^(l-j) =
    t^h/v (-1)/t^l*(t^j*v (i-(j:Fin n)))
  rw [sub,div_mul_eq_mul_div (t^h/v (-1)) (t^l),
    div_eq_div_iff (pow_pos tp _).ne' (pow_pos tp _).ne',pi]
  ring

lemma history_window (h : ℕ) (tp : 0 < t) (v : Fin n → ℝ) (i : Fin n)
    (m : ℕ) (le : m ≤ h) :
    window (profileY h t v) (h+(i.val+1)) m =
      factorY h t v i * older (reverseHistory t v i) 0 m := by
  rw [reverse_window _ _ _ (by omega)]
  unfold older
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [zero_add,history_entry h tp v i (j+1) ((mem_range.mp hj).trans_le le)]

lemma history_log (tp : 0 < t) (dp : 0 < dg x k) (v : Fin n → ℝ)
    (vp : ∀ i, 0 < v i) (u : Fin n → ℝ) (bit : ∀ i, u i = 0 ∨ u i = 1)
    (i : Fin n) (j : Fin (k+1)) :
    let y := reverseHistory t v i
    dg x k*(tiltH k x t v i j-len j*u i) =
      log (y 0/y (j.val+1)) + len j*(log x - g x (sizes k u i)) := by
  have eq : g x (sizes k u i) = g x k+dg x k*u i := by
    unfold sizes dg
    rcases bit i with h|h <;> simp [h]
  dsimp only [reverseHistory]
  rw [eq,Nat.cast_zero,sub_zero,pow_zero,one_mul,log_div (vp _).ne'
    (mul_pos (pow_pos tp _) (vp _)).ne',log_mul (pow_pos tp _).ne' (vp _).ne',
    log_pow,Nat.cast_add,Nat.cast_one]
  unfold tiltH len
  rw [mul_sub,mul_div_cancel₀ _ dp.ne']
  have id : back n j.val i = i-((j.val+1:ℕ):Fin n) := rfl
  rw [id,Nat.cast_add,Nat.cast_one]
  ring

end SharpT.Frontier.Nine.Ordering.Support
