import SupportLoss
import Frontier.IntRoot
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 1800000

/-- A monotone self-map of a real box has a fixed point. We take the
    pointwise supremum of its postfixed vectors. -/
theorem box_fixed {ι : Type} (U : ι → ℝ) (F : (ι → ℝ) → ι → ℝ)
    (up : ∀ i, 0 ≤ U i)
    (maps : ∀ v, (∀ i, 0 ≤ v i ∧ v i ≤ U i) → ∀ i, 0 ≤ F v i ∧ F v i ≤ U i)
    (mono : ∀ v w, (∀ i, 0 ≤ v i ∧ v i ≤ U i) → (∀ i, 0 ≤ w i ∧ w i ≤ U i) →
      (∀ i, v i ≤ w i) → ∀ i, F v i ≤ F w i) :
    ∃ v, (∀ i, 0 ≤ v i ∧ v i ≤ U i) ∧ ∀ i, F v i = v i := by
  let S := {v : ι → ℝ | (∀ i, 0 ≤ v i ∧ v i ≤ U i) ∧ ∀ i, v i ≤ F v i}
  have z : (fun _ => 0) ∈ S := by
    have h (i : ι) : (0:ℝ) ≤ 0 ∧ 0 ≤ U i := ⟨le_rfl,up i⟩
    exact ⟨h,fun i => (maps _ h i).1⟩
  let T (i : ι) := (fun v : ι → ℝ => v i) '' S
  have bound (i : ι) : ∀ x ∈ T i, x ≤ U i := by
    rintro _ ⟨v,hv,rfl⟩
    exact (hv.1 i).2
  have ne (i : ι) : (T i).Nonempty := ⟨_,_,z,rfl⟩
  let g (i : ι) := sSup (T i)
  have cap (v) (hv : v ∈ S) (i : ι) : v i ≤ g i :=
    le_csSup (show BddAbove (T i) from ⟨U i,bound i⟩) ⟨_,hv,rfl⟩
  have hg (i : ι) : 0 ≤ g i ∧ g i ≤ U i :=
    ⟨cap _ z i,csSup_le (ne i) (bound i)⟩
  have step (i : ι) : g i ≤ F g i := by
    apply csSup_le (ne i)
    rintro _ ⟨v,hv,rfl⟩
    exact (hv.2 i).trans (mono _ _ hv.1 hg (cap _ hv) i)
  have good : F g ∈ S := ⟨maps _ hg,mono _ _ hg (maps _ hg) step⟩
  exact ⟨g,hg,fun i => le_antisymm (cap _ good i) (step i)⟩

theorem box_step {A T : ℝ} (ap : 0 ≤ A) (tp : 0 ≤ T)
    (tiny : T+1.01*A ≤ 0.009) :
    0 < 1-A*exp T ∧ A ≤ -log (1-A*exp T) ∧ -log (1-A*exp T) ≤ 1.01*A := by
  let r := 1.01*A
  have low : A ≤ r * exp (-(T+r)) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(T+r)))
      (show 0 ≤ r by unfold r; positivity)
    apply le_trans _ h
    unfold r
    linarith only [ap,mul_le_mul_of_nonneg_left tiny ap]
  have lo : exp (-r) ≤ 1 - A * exp T := by
    have h := mul_le_mul_of_nonneg_right low (exp_pos T).le
    rw [mul_assoc,←exp_add,show -(T+r)+T = -r by ring] at h
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp r) (exp_pos (-r)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at t
    linarith only [h,t]
  have pos := (exp_pos _).trans_le lo
  refine ⟨pos,?_,?_⟩
  · have p := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr tp) ap
    linarith only [p,log_le_sub_one_of_pos pos]
  · have l := log_le_log (exp_pos _) lo
    rw [log_exp] at l
    unfold r at l
    linarith

/-- Existence of losses solving (3) for arbitrary cyclic shifts. -/
theorem loss_solution {ι : Type} (σ : ℕ → Equiv.Perm ι) (N : ι → ℕ)
    (A : ι → ℝ) (a : ℝ) (L : ℕ) (ap : 0 ≤ a)
    (caps : ∀ i, N i ≤ L) (amp : ∀ i, 0 ≤ A i ∧ A i ≤ a)
    (tiny : ((L:ℝ)+1)*a ≤ 0.008) :
    ∃ v : ι → ℝ, ∀ i, A i ≤ v i ∧ v i ≤ 1.01*A i ∧
      1-exp (-v i) = A i*exp (past σ (N i) v i) := by
  let U (i : ι) := 1.01*A i
  let F (v : ι → ℝ) (i : ι) := -log (1-A i*exp (past σ (N i) v i))
  have step (v : ι → ℝ) (h : ∀ i, 0 ≤ v i ∧ v i ≤ U i) (i : ι) :
      0 < 1-A i*exp (past σ (N i) v i) ∧ A i ≤ F v i ∧ F v i ≤ U i := by
    have p : 0 ≤ past σ (N i) v i := sum_nonneg fun _ _ => (h _).1
    have b : past σ (N i) v i ≤ (L:ℝ)*(1.01*a) := by
      calc
        _ ≤ ∑ _j ∈ range (N i), 1.01*a := by
          apply sum_le_sum
          intro j _
          exact (h _).2.trans (mul_le_mul_of_nonneg_left (amp _).2 (by norm_num))
        _ = (N i:ℝ)*(1.01*a) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast caps i) (by positivity)
    exact box_step (amp i).1 p (by linarith only [b,tiny,(amp i).2])
  have maps (v) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ U i) (i) : 0 ≤ F v i ∧ F v i ≤ U i :=
    ⟨(amp i).1.trans (step v hv i).2.1,(step v hv i).2.2⟩
  have inc (v w) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ U i) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ U i)
      (le : ∀ i, v i ≤ w i) (i) : F v i ≤ F w i := by
    apply neg_le_neg
    apply log_le_log (step _ hw i).1
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sum_le_sum fun _ _ => le _)) (amp i).1)
  obtain ⟨v,hv,eq⟩ := box_fixed U F
    (fun i => mul_nonneg (by norm_num) (amp i).1) maps inc
  refine ⟨v,fun i => ?_⟩
  have ⟨p,l,h⟩ := step v hv i
  rw [eq] at l h
  refine ⟨l,h,?_⟩
  have e : -v i = log (1-A i*exp (past σ (N i) v i)) := by
    have := eq i
    unfold F at this
    linarith only [this]
  rw [e,exp_log p]
  ring
lemma uniform_small (k : ℕ) (q : ℝ) (hk : 4 ≤ k) (qp : 0 ≤ q) (qh : q ≤ 1/5) :
    ((k:ℝ)+2)*((1-q)*q^k) ≤ 0.008 := by
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num
    have b : (1-q)*q ≤ (0.16:ℝ) := by nlinarith
    have c := pow_le_pow_left₀ qp qh 3
    linarith only [mul_le_mul b c (by positivity) (by norm_num)]
  | succ k _ ih =>
    rw [pow_succ,Nat.cast_succ]
    have h : ((k:ℝ)+1+2)*q ≤ (k:ℝ)+2 := by
      have kp : (0:ℝ) ≤ k := by positivity
      linarith only [kp,mul_le_mul_of_nonneg_left qh (show (0:ℝ) ≤ k+1+2 by positivity)]
    linarith only [ih,mul_le_mul_of_nonneg_right h
      (mul_nonneg (show 0 ≤ 1-q by linarith) (pow_nonneg qp k))]

/-- The fixed point on a single site is the actual logarithmic root
    from the adjacent-window prediction. -/
theorem pure_loss (k : ℕ) (p q z : ℝ) (hk : 0 < k) (hp : 0 < p) (hq : 0 < q)
    (one : p+q=1) (hz : p*z=q) (qh : q ≤ 1/5)
    (tiny : ((k:ℝ)+1)*(p*q^k) ≤ 0.008) :
    let r := -log p-log (L z k)
    p*q^k ≤ r ∧ r ≤ 1.01*(p*q^k) ∧
    1-exp (-r) = p*q^k*exp ((k:ℝ)*r) := by
  let a := p*q^k
  have pa : 0 ≤ a := by unfold a; positivity
  obtain ⟨v,h⟩ := loss_solution (ι:=Unit) (fun _ => Equiv.refl Unit) (fun _ => k)
    (fun _ => a) a k pa (fun _ => le_rfl) (fun _ => ⟨pa,le_rfl⟩) tiny
  obtain ⟨lo,hi,eq⟩ := h ()
  have e : 1-exp (-v ()) = p*q^k*exp ((k:ℝ)*v ()) := by
    simpa [past,a] using eq
  have sm : a ≤ 0.008 := by
    change ((k:ℝ)+1)*a ≤ 0.008 at tiny
    linarith only [tiny,mul_nonneg (show 0 ≤ (k:ℝ) by positivity) pa]
  have lb : q < exp (-v ()) := by linarith only [qh,add_one_le_exp (-v ()),hi,sm]
  have rt : (1-exp (-v ()))*exp (-v ())^k = p*q^k := by
    rw [e,←exp_nat_mul,mul_assoc,←exp_add,mul_neg,add_neg_cancel,exp_zero,mul_one]
  have id := Integers.root_fit hk hp hq one hz lb rt
  have zp : 0 < z := pos_of_mul_pos_right (hz.symm ▸ hq : 0 < p*z) hp.le
  have id' := congrArg log id
  rw [log_mul hp.ne' (lp zp hk).ne',log_exp] at id'
  dsimp only
  rw [show -log p-log (L z k)=v () by linarith only [id']]
  exact ⟨lo,hi,e⟩

end SharpT.Frontier.Nine.Ordering.Support
