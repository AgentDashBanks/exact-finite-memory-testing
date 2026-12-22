import Frontier.IntDrop
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {p q r : ℝ} {w : Word}
def factor (k : ℕ) (r : ℝ) := 1-k*((1-r)/r)
lemma smallLaw (hp : 0<p) (hq : 0<q) (ab : p+q=1) (hx : p*x=q)
    (hr : 0<r) (hl : r<1) (cl : (k:ℝ)*((1-r)/r)<1)
    (R : ℕ → ℝ) (neutral : R k=0)
    (short : ∀ i : ℕ, 0 < i → i<k → center k p q r - p*q^i ≤ R i ∧ R i≤0)
    (long : ∀ i : ℕ, k < i → center k p q r / factor k r ≤ R i ∧ 0 ≤ R i)
    (hw : Lad w) (live : Live w n) :
    log (Z w x n)-n*(-log p-center k p q r) ≤ debit w R n +
        max 0 (center k p q r) / factor k r := by
  obtain ⟨pos,zero,one,up,nn,eq⟩ := smallMass hw hp hq ab hx
  let M := track w p q x
  let D := center k p q r
  let h := deficit M D
  let c := (1-r)/r
  let l := factor k r
  have cp : 0<c := div_pos (sub_pos.mpr hl) hr
  have lp : 0<l := sub_pos.mpr cl
  have ld : l=1-k*c := rfl
  have hn (j : ℕ) : 0 ≤ h j := le_max_left _ _
  have step (j : ℕ) (hj : j ∈ range n) :
      l*(D-dropLog M (j+1)-R (w (j+1))) ≤
        l*h (j+1)-h (j+1)+c*past h k (j+1) := by
    have := mem_range.mp hj
    have posj := live (j+1) (by omega) (by omega)
    have low := le_max_right (0:ℝ) (D-dropLog M (j+1))
    change D-dropLog M (j+1) ≤ h (j+1) at low
    have pp : 0 ≤ c*past h k (j+1) := mul_nonneg cp.le (sum_nonneg fun _ _ => by split; exact hn _;exact le_rfl)
    rcases lt_trichotomy (w (j+1)) k with a|a|a
    · obtain ⟨u,v⟩ := short _ posj a
      change D-_ ≤ _ at u
      have g : p*q^(w (j+1)) ≤ dropLog M (j+1) := (eq _ (by omega)).1
      have z : h (j+1)=0 := max_eq_left (by linarith)
      rw [z]
      linarith only [pp,mul_nonpos_of_nonneg_of_nonpos lp.le (show D-dropLog M (j+1)-R (w (j+1))≤0 by linarith)]
    · rw [a,neutral,sub_zero]
      have y := (eq (j+1) (by omega)).2
      rw [a] at y
      have u : h (j+1) ≤ c * past h k (j+1) :=
        drop_bound hp hq hr hl cl M pos y (a ▸ hw (j+1))
      linarith only [u,mul_le_mul_of_nonneg_left low lp.le]
    · obtain ⟨u,v⟩ := long _ a
      have z : D ≤ R (w (j+1))*l := (div_le_iff₀ lp).mp u
      have z' : 0 ≤ dropLog M (j+1) := nn _
      have g : h (j+1) ≤ R (w (j+1))*l := max_le (mul_nonneg v lp.le) (by linarith)
      linarith only [pp,g,mul_le_mul_of_nonneg_left low lp.le]
  have sum := sum_le_sum step
  rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
    sum_const,card_range,nsmul_eq_mul] at sum
  have e : ∑ j ∈ range n, dropLog M (j+1) = -log (M (n+1)) := by
    clear sum step live
    induction n with
    | zero => simp [M,one]
    | succ n ih =>
      rw [sum_range_succ,ih]
      unfold dropLog;ring
  have z := mul_le_mul_of_nonneg_left (past_sum h hn k n) cp.le
  rw [sum_range_succ',show h 0=max 0 D by simp [h,deficit,dropLog,M,zero,one]] at z
  have zp := Z_pos live (pos_of_mul_pos_right (by rwa [hx] : 0<p*x) hp.le).le
  have y : log (p^n*Z w x n) ≤ log (M (n+1)) := log_le_log (by positivity) (up n)
  rw [log_mul (by positivity) zp.ne',log_pow] at y
  rw [e] at sum
  change log (Z w x n)-n*(-log p-D) ≤ (∑ j ∈ range n, R (w (j+1))) + max 0 D / l
  apply le_of_mul_le_mul_left _ lp
  rw [mul_add,mul_div_cancel₀ _ lp.ne']
  have yy := mul_le_mul_of_nonneg_left y lp.le
  rw [ld] at sum yy ⊢
  linarith only [sum,z,yy,mul_nonneg (show 0≤1-k*c from lp.le) (le_max_left (0:ℝ) D)]

end SharpT.Frontier.Integers
