import SupportExistence
import SupportBridge
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 1800000

/-- For *every* pattern, existence on the small side and the one-sided
    price in (9) with the actual pure growth rates. No graph premises. -/
theorem small_side {ι : Type} [Fintype ι] (σ : ℕ → Equiv.Perm ι) (u : ι → ℝ)
    (bit : ∀ i, u i = 0 ∨ u i = 1) (k : ℕ) (hk : 4 ≤ k)
    (x : ℝ) (xl : (k:ℝ) ≤ x) :
    let q := 1/(1+x)
    let p := 1-q
    let a := p*q^k
    let r := -log p-f x k
    ∃ ℓ : ι → ℝ, (∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1.01*a) ∧
      (∀ i, u i = 0 → 1-exp (-ℓ i) = a*exp (past σ k ℓ i)) ∧
      (∀ i, u i = 1 → ℓ i ≤ 1.01*(a*q) ∧
        1-exp (-ℓ i) = a*q*exp (past σ (k+1) ℓ i)) ∧
      (∑ i, (r-ℓ i)/df x k) - ∑ i, u i ≤ a*(1.04-q)*changes σ k u := by
  let q := 1/(1+x)
  let p := 1-q
  let a := p*q^k
  let r := -log p-f x k
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have qp : 0 < q := by unfold q; positivity
  have qh : q ≤ 1/5 := (div_le_div_iff₀ (by positivity : 0 < 1+x) (by norm_num : (0:ℝ)<5)).mpr
    (by linarith)
  have hp : 0 < p := by unfold p; linarith
  have ap : 0 ≤ a := by unfold a; positivity
  have ab : p+q=1 := by unfold p;ring
  have hz : p*x⁻¹=q := by unfold p q;field_simp;ring
  have sm : ((k:ℝ)+2)*a ≤ 0.008 := uniform_small k q hk qp.le qh
  have tiny : a ≤ 1/500 := by linarith only [sm,mul_le_mul_of_nonneg_right k4 ap]
  have p0 := pure_loss k p q x⁻¹ (by omega) hp qp ab hz qh (by
    change ((k:ℝ)+1)*a ≤ 0.008;linarith)
  have qa : a*q ≤ a := mul_le_of_le_one_right ap (by linarith)
  have p1 := pure_loss (k+1) p q x⁻¹ (by omega) hp qp ab hz qh (by
    rw [Nat.cast_succ,pow_succ,←mul_assoc p]
    change ((k:ℝ)+1+1)*(a*q) ≤ 0.008
    linarith only [sm,mul_le_mul_of_nonneg_left qa (show 0 ≤ (k:ℝ)+2 by positivity)])
  dsimp only at p0 p1
  rw [show -log p-log (L x⁻¹ (k+1)) = r-df x k by unfold r df f;ring,
    pow_succ,←mul_assoc p,Nat.cast_succ] at p1
  let N (i : ι) := if u i = 0 then k else k+1
  let A (i : ι) := if u i = 0 then a else a*q
  have amp (i : ι) : 0 ≤ A i ∧ A i ≤ a := by
    unfold A
    split
    · exact ⟨ap,le_rfl⟩
    · exact ⟨mul_nonneg ap qp.le,qa⟩
  obtain ⟨ℓ,h⟩ := loss_solution σ N A a (k+1) ap
    (fun i => by unfold N;split <;> omega) amp (by rw [Nat.cast_succ];linarith)
  have l0 (i : ι) (hi : u i = 0) :
      1-exp (-ℓ i) = a*exp (past σ k ℓ i) := by
    simpa [A,N,hi] using (h i).2.2
  have l1 (i : ι) (hi : u i = 1) :
      ℓ i ≤ 1.01*(a*q) ∧ 1-exp (-ℓ i) = a*q*exp (past σ (k+1) ℓ i) := by
    simpa [A,N,hi] using (h i).2
  have dp : 0 < df x k :=
    sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) (by omega)) (grow (inv_pos.mpr xp) (by omega)))
  refine ⟨ℓ,fun i => ⟨(amp i).1.trans (h i).1,
    (h i).2.1.trans (mul_le_mul_of_nonneg_left (amp i).2 (by norm_num))⟩,l0,l1,?_⟩
  exact periodic_loss σ k u ℓ a q r (df x k) ap qp.le (by linarith) tiny
    (by linarith) dp bit p0.1 p0.2.1 p1.1 p1.2.1 p0.2.2 p1.2.2 l0 (fun i hi => (l1 i hi).2)

theorem price_tail (x q a : ℝ) (k : ℕ) (hk : 11 ≤ k) (xl : (k:ℝ) ≤ x)
    (defq : q = 1/(1+x)) (defa : a = (1-q)*q^k) :
    120000*(k:ℝ)^2*(a*(1.04-q)) ≤ 1 := by
  have kh : (11:ℝ) ≤ k := by exact_mod_cast hk
  have xp : 0 < x := by linarith
  have qp : 0 ≤ q := by rw [defq];positivity
  have qh : q ≤ 1/12 := by
    rw [defq,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<12)];linarith
  have h : (k:ℝ)*q ≤ 1 := by
    rw [defq,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have e : q^(k-2) ≤ (1/12:ℝ)^9 :=
    (pow_le_pow_of_le_one qp (by linarith) (show 9 ≤ k-2 by omega)).trans
      (pow_le_pow_left₀ qp qh _)
  have l : a ≤ q^2*q^(k-2) := by
    rw [defa,←pow_add,show 2+(k-2)=k by omega]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have z : (k:ℝ)^2*a ≤ (1/12:ℝ)^9 := by
    apply (mul_le_mul_of_nonneg_left l (sq_nonneg _)).trans
    rw [←mul_assoc,←mul_pow]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h)).trans e
  have ap : 0 ≤ a := by rw [defa]; exact mul_nonneg (by linarith) (by positivity)
  linarith only [z,mul_nonneg (mul_nonneg (sq_nonneg (k:ℝ)) ap) qp]
end SharpT.Frontier.Nine.Ordering.Support
