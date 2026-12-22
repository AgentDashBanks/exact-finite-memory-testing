import SupportFinite
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade AnyWindow
set_option maxHeartbeats 3000000

variable {n : ℕ} [NeZero n]

def back (n : ℕ) [NeZero n] (j : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.subRight ((j+1:ℕ) : Fin n)

def bitAt (s : Word) (k : ℕ) (i : Fin n) : ℝ :=
  if k < s (i.val+1) then 1 else 0

def extendLoss (ℓ : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : 0 < i ∧ i ≤ n then ℓ ⟨i-1,by omega⟩ else 0

omit [NeZero n] in
lemma extend_succ (ℓ : Fin n → ℝ) (i : Fin n) :
    extendLoss ℓ (i.val+1) = ℓ i := by
  unfold extendLoss
  rw [dif_pos (by omega)]
  congr

lemma align (ℓ : Fin n → ℝ) (i : Fin n) (m : ℕ) (hm : m ≤ i.val) :
    Integers.past (extendLoss ℓ) m (i.val+1) = past (back n) m ℓ i := by
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [if_pos (by omega : j < i.val+1),extendLoss,dif_pos (by omega)]
  congr 1
  apply Fin.ext
  have v : (((j+1:ℕ) : Fin n)).val = j+1 := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have le : ((j+1:ℕ) : Fin n) ≤ i := Fin.le_def.mpr (by omega)
  change _ = (i - ((j+1:ℕ) : Fin n)).val
  rw [Fin.sub_val_of_le le,v]
  change i.val+1-1-j-1 = i.val-(j+1)
  omega

def bill (s : Word) (n k : ℕ) (p q a : ℝ) :=
  ∑ i ∈ range n, (1.03*credit q a k (s (i+1))-fee p q a k (s (i+1)))
def baseScore (s : Word) (n k : ℕ) [NeZero n] (a q : ℝ) :=
  (∑ i : Fin n, bitAt s k i) + a*(1.04-q)*changes (back n) k (bitAt s k)

/-- The complete small-side envelope for the original endpoint polynomial.
    There is no certification or cycle assumption. -/
theorem small_envelope (s : Word) (k : ℕ) (hk : 4 ≤ k)
    (hs : Lad s) (live : Live s n) (x : ℝ) (xl : (k:ℝ) ≤ x) :
    let q := 1/(1+x)
    let p := 1-q
    let a := p*q^k
    log (Z s x⁻¹ n) - n*f x k ≤
      df x k*baseScore s n k a q + 1.03*((k:ℝ)+1)*a + bill s n k p q a := by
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
  have bit (i : Fin n) : bitAt s k i = 0 ∨ bitAt s k i = 1 := by
    unfold bitAt; split <;> simp
  obtain ⟨ℓ,box,h0,h1,price⟩ := small_side (back n) (bitAt s k) bit k hk x xl
  let v := extendLoss ℓ
  have cap (i : ℕ) (hi : i ≤ n) : 0 ≤ v i ∧ v i ≤ 1.01*a := by
    unfold v extendLoss
    split
    · exact box _
    · exact ⟨le_rfl,by positivity⟩
  have long (i : ℕ) (hi : i ≤ n) (b : k+1 < s i) : v i ≤ 1.01*(a*q) := by
    have li := hs i
    let j : Fin n := ⟨i-1, by omega⟩
    have e : j.val+1=i := by dsimp [j];omega
    have u : bitAt s k j = 1 := by unfold bitAt; rw [e,if_pos (by omega)]
    rw [←e,show v (j.val+1) = ℓ j from extend_succ _ _]
    exact (h1 j u).1
  have same (i : ℕ) (hi : i ≤ n) (bi : k+1 < i) (l : k ≤ s i) (h : s i ≤ k+1) :
      1-exp (-v i) = p*q^(s i)*exp (Integers.past v (s i) i) := by
    let j : Fin n := ⟨i-1, by omega⟩
    have e : j.val+1=i := by dsimp [j];omega
    have ev : v i = ℓ j := by rw [←e];exact extend_succ _ _
    have em : Integers.past v (s i) i = past (back n) (s i) ℓ j := by
      conv => lhs; arg 3; rw [←e]
      exact align ℓ j _ (by omega)
    rw [ev,em]
    rcases l.eq_or_lt with c|c
    · have u : bitAt s k j = 0 := by unfold bitAt;rw [e,if_neg (by omega)]
      rw [←c];exact h0 j u
    · have u : bitAt s k j = 1 := by unfold bitAt;rw [e,if_pos c]
      rw [show s i=k+1 by omega,pow_succ,←mul_assoc]
      exact (h1 j u).2
  have est := finite_loss s n k p q x⁻¹ a v hs live hp qp qh ab hz rfl tiny
    (by rw [Nat.cast_succ];linarith) (by simp [v,extendLoss]) cap long same
  have dp : 0 < df x k :=
    sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) (by omega)) (grow (inv_pos.mpr xp) (by omega)))
  have cost : (∑ i : Fin n, (r-ℓ i)/df x k) ≤ baseScore s n k a q := by
    unfold baseScore
    rw [add_comm]
    exact sub_le_iff_le_add.mp price
  rw [←sum_div,div_le_iff₀ dp,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cost
  have ve : ∑ i ∈ range n, v (i+1) = ∑ i, ℓ i := by
    rw [←Fin.sum_univ_eq_sum_range (fun i => v (i+1)) n]
    exact sum_congr rfl (fun i _ => extend_succ _ i)
  rw [ve] at est
  change log (Z s x⁻¹ n) + n*log p + (∑ i, ℓ i) ≤ 1.03*((k:ℝ)+1)*a + bill s n k p q a at est
  change log (Z s x⁻¹ n) - n*f x k ≤
      df x k*baseScore s n k a q + 1.03*((k:ℝ)+1)*a + bill s n k p q a
  unfold r at cost
  linarith only [est,cost]

end SharpT.Frontier.Nine.Ordering.Support
