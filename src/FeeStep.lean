import FeeRaw
import ShiftFour
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
open Real Grade AnyWindow Packed Shift
set_option maxHeartbeats 4000000
variable {k j v d b m r t e l u w h : ℕ} {x : ℝ}
variable {n : ℕ}
def val (k m r n t e v b i : ℕ) : ℝ :=
  (credit k m r e v b i : ℝ) - debit k n t v (b+i)
def delta (v b : ℕ) : ℝ := (S v (b+1) : ℝ) - S v b

lemma head_bound (lo : (l:ℝ) ≤ 4*x) (hi : 4*x ≤ (u:ℝ)) (xp : 0 < x)
    (ok : step k l u m r n t e v b = true) :
    delta v b ≤ val k m r n t e v b 0 / x := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a : 4*(debit k n t v b:ℝ)+l*(S v (b+1):ℝ) ≤ 4*(credit k m r e v b 0:ℝ)+(l:ℝ)*S v b :=
    by exact_mod_cast ok.1
  have z : 4*(debit k n t v b:ℝ)+u*(S v (b+1):ℝ) ≤ 4*(credit k m r e v b 0:ℝ)+(u:ℝ)*S v b :=
    by exact_mod_cast ok.2
  rw [le_div_iff₀ xp]
  unfold val delta
  simp only [Nat.add_zero]
  rcases le_total (S v b : ℝ) (S v (b+1) : ℝ) with h|h
  · linarith only [z,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h)]
  linarith only [a,mul_le_mul_of_nonpos_left lo (sub_nonpos.mpr h)]

lemma shift (i : ℕ) : val k m r n t e v (b+1) i = val k m r n t e v b (i+1) + delta v b := by
  simp only [val,credit,delta,show b+1+i=b+(i+1) by omega,Nat.cast_add]
  ring

lemma tail (hm : m ≤ k) :
    val k m r n t e v (b+1) k ≤ (if b=0 then (e:ℝ) else 0) + min 0 (delta v b) := by
  simp only [val,credit,debit,delta,if_neg (show ¬b+1+k<m by omega),
    if_neg (show ¬b+1+k≤k by omega),show b+1+k=k+1 ↔ b=0 by omega,
    Nat.add_zero,show b+1+k-(k+1)=b by omega,show b+1+k-k=b+1 by omega,
    Nat.cast_add,Nat.cast_max,apply_ite Nat.cast,Nat.cast_zero]
  rw [←sub_le_iff_le_add']
  apply le_min
  · linarith only [le_max_right (S v b : ℝ) (S v (b+1) : ℝ)]
  linarith only [le_max_left (S v b : ℝ) (S v (b+1) : ℝ)]

def Enc (k m r n t e v b : ℕ) (f : ℕ → ℝ) :=
  (∀ i, i ≤ k → val k m r n t e v b i ≤ (D:ℝ)*f i) ∧
    (if b=0 then (e:ℝ) else 0) ≤ (D:ℝ)*f (k+1)

lemma go {f : ℕ → ℝ} (lo : (l:ℝ) ≤ 4*x) (hi : 4*x ≤ (u:ℝ)) (xp : 0 < x)
    (hm : m ≤ k) (ok : step k l u m r n t e v b = true) (a : Enc k m r n t e v b f) :
    Enc k m r n t e v (b+1) (advance x k f) := by
  have w := (head_bound lo hi xp ok).trans (div_le_div_of_nonneg_right (a.1 0 (by omega)) xp.le)
  rw [mul_div_assoc] at w
  refine ⟨?_,by simp [advance]⟩
  intro i h
  rw [advance,if_pos (show i < k+1 by omega),mul_add]
  by_cases z : i < k
  · rw [if_pos z,shift]
    exact add_le_add (a.1 (i+1) z) w
  have ie : i=k := by omega
  subst i
  rw [if_neg (lt_irrefl k)]
  apply (tail hm).trans
  apply add_le_add a.2
  rcases min_choice 0 (f 0 / x) with h|h
  · rw [h,mul_zero]
    exact min_le_left _ _
  rw [h]
  exact (min_le_right _ _).trans w

theorem sound {f : ℕ → ℝ} (kh : k ≤ 59) (lo : (l:ℝ) ≤ 4*x) (hi : 4*x ≤ (u:ℝ))
    (xp : 0 < x) (hm : m ≤ k) (ok : check k l u m r n t e v = true)
    (first : S v 0 = base → Enc k m r n t e v 0 f) :
    RowPass x k (12*(k+1)) f := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have loop (b : ℕ) (hb : b ≤ 12*(k+1)) :
      Enc k m r n t e v b ((advance x k)^[b] f) := by
    induction b with
    | zero => exact first ok.1.1
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      apply go lo hi xp hm _ (ih (by omega))
      have p := scan_sound (i:=0) (d:=10) ok.1.2 (Nat.zero_le b) (show b < 0+2^10 by omega)
      simpa only [if_pos (show b < 12*(k+1) by omega)] using p
  have s := loop (12*(k+1)) le_rfl
  have pos : (0:ℝ) < D := by unfold D; positivity
  intro i hi'
  apply nonneg_of_mul_nonneg_right _ pos
  by_cases ie : i ≤ k
  · have p := scan_sound (i:=0) (d:=6) ok.2 (Nat.zero_le i) (show i < 0+2^6 by omega)
    simp only [if_pos ie,decide_eq_true_eq] at p
    exact (sub_nonneg.mpr (Nat.cast_le.mpr p)).trans (s.1 i ie)
  rw [show i=k+1 by omega]
  exact le_trans (by split <;> positivity) s.2

end SharpT.Frontier.Nine.Ordering.Support.Fee
