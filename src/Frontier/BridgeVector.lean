import Frontier.BridgeMatrix
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

def applyWord (s : Side) : ℕ → ℕ → V → V
  | 0, _, q => q
  | n+1, m, q => move s (m%4) (applyWord s n (m/4) q)

variable {l h : Box} {s : Side}
lemma back_bounds (e : Inside l h s) (n m : ℕ) (q : V) (r : Row) :
    dot (back l n m r) q ≤ D^n*dot r (applyWord s n m q) ∧
    (D:ℝ)^n*dot r (applyWord s n m q) ≤ dot (back h n m r) q := by
  induction n generalizing r m with
  | zero => simp [applyWord,back]
  | succ n ih =>
    have l' := (ih (m/4) (pull l (m%4) r)).1
    have h' := (ih (m/4) (pull h (m%4) r)).2
    have v := step_bounds e (m%4) (applyWord s n (m/4) q) r
    rw [applyWord,back,back,pow_succ,mul_assoc]
    exact ⟨l'.trans (mul_le_mul_of_nonneg_left v.1 (pow_nonneg dp.le _)),
      (mul_le_mul_of_nonneg_left v.2 (pow_nonneg dp.le _)).trans h'⟩

lemma form_eq (p : Box) (j : ℕ) (q : V) :
    dot (form p j) q = D*(if j=2 then A q+(val p.u-1)*B q+val p.more*C q
      else A q+(val p.r-1)*B q) := by
  have d := dp.ne'
  unfold form
  split <;> simp only [dot,A,B,C,val,Nat.cast_add] <;> field_simp <;> ring

lemma form_bounds (e : Inside l h s) (j : ℕ) (q : V) :
    dot (form l j) q ≤ D*P s j q ∧ (D:ℝ)*P s j q ≤ dot (form h j) q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,R',u,U',v,V'⟩ := e
  rw [form_eq,form_eq,P]
  constructor
  · apply mul_le_mul_of_nonneg_left _ dp.le
    split
    · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub u le_rfl) (bnn q)))
        (mul_le_mul_of_nonneg_right v (cnn q))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub r le_rfl) (bnn q))
  · apply mul_le_mul_of_nonneg_left _ dp.le
    split
    · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub U' le_rfl) (bnn q)))
        (mul_le_mul_of_nonneg_right V' (cnn q))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub R' le_rfl) (bnn q))

lemma forms (e : Inside l h s) (n m j : ℕ) (q : V) :
    dot (back l n m (form l j)) q ≤ (D:ℝ)^(n+1)*P s j (applyWord s n m q) ∧
    (D:ℝ)^(n+1)*P s j (applyWord s n m q) ≤ dot (back h n m (form h j)) q := by
  rw [pow_succ,mul_assoc]
  have v := form_bounds e j (applyWord s n m q)
  exact ⟨(back_bounds e n m q (form l j)).1.trans
    (mul_le_mul_of_nonneg_left v.1 (pow_nonneg dp.le _)),
    (mul_le_mul_of_nonneg_left v.2 (pow_nonneg dp.le _)).trans
      (back_bounds e n m q (form h j)).2⟩

lemma next_forms (e : Inside l h s) (n m j : ℕ) (q : V) (hj : j < 4) :
    dot (back l n m (pull l j (form l j))) q ≤ (D:ℝ)^(n+2)*P s j (move s j (applyWord s n m q)) ∧
    (D:ℝ)^(n+2)*P s j (move s j (applyWord s n m q)) ≤ dot (back h n m (pull h j (form h j))) q := by
  have v := forms e (n+1) (m*4+j) j q
  rw [back,back,applyWord,show (m*4+j)/4=m by omega,show (m*4+j)%4=j by omega] at v
  exact v

lemma row_le {a b : Row} {L R' : ℕ} (e : leRows a b L R'=true) (q : V) :
    (L:ℝ)*dot a q ≤ R'*dot b q := by
  simp only [leRows,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨f,g⟩,h⟩,k⟩ := e
  have go {x y : ℕ} {u : ℝ} (z : L*x ≤ R'*y) (hu : 0 ≤ u) :
      (L:ℝ)*x*u ≤ R'*y*u := mul_le_mul_of_nonneg_right (by exact_mod_cast z) hu
  unfold dot
  linarith only [go f q.ha,go g q.hb,go h q.hc,go k q.hd]

end SharpT.Frontier.Nine.Bridge
