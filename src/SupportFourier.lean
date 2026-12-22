import SupportSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real
set_option maxHeartbeats 2500000
variable {n : ℕ} [NeZero n]

def omegaF (r : Fin n) : ℝ := (r.val:ℝ)*(2*π)/(n:ℝ)
def phase (r i : Fin n) : ℝ := (i.val:ℝ)*omegaF r

lemma period_pos (n : ℕ) [NeZero n] : (0:ℝ) < n := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

omit [NeZero n] in
lemma phase_comm (i j : Fin n) : phase i j = phase j i := by unfold phase omegaF; ring

lemma angles (r : Fin n) (h : r ≠ 0) :
    0 < omegaF r ∧ omegaF r < 2*π := by
  have v : 0 < r.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  have p := period_pos n
  have g : (r.val:ℝ) < n := by exact_mod_cast r.isLt
  unfold omegaF
  exact ⟨by positivity, (div_lt_iff₀ p).mpr (by nlinarith [pi_pos])⟩

lemma cos_strict {t : ℝ} (hp : 0 < t) (hu : t < 2*π) : cos t < 1 := by
  apply lt_of_le_of_ne (cos_le_one _) 
  intro e
  obtain ⟨z,h⟩ := (cos_eq_one_iff _).mp e
  have z0 : (0:ℝ) < z := pos_of_mul_pos_left (by linarith : 0 < (z:ℝ)*(2*π)) (by positivity)
  have z1 : (1:ℤ) ≤ z := by have l : (0:ℤ) < z := by exact_mod_cast z0
                            omega
  have z2 : (1:ℝ) ≤ z := by exact_mod_cast z1
  linarith only [h,hu,mul_le_mul_of_nonneg_right z2 (show 0 ≤ 2*π by positivity)]

lemma phase_cast (r : Fin n) (j : ℕ) :
    cos (phase r (j:Fin n)) = cos ((j:ℝ)*omegaF r) ∧
    sin (phase r (j:Fin n)) = sin ((j:ℝ)*omegaF r) := by
  have e : (j:ℝ)*omegaF r = phase r (j:Fin n) + ((j/n*r.val:ℕ):ℝ)*(2*π) := by
    have eq : ((j%n:ℕ):ℝ)+(n:ℝ)*((j/n:ℕ):ℝ)=j := by exact_mod_cast Nat.mod_add_div j n
    have p := period_pos n
    unfold phase omegaF
    rw [Fin.val_natCast,Nat.cast_mul]
    field_simp
    linear_combination -2*r.val*π*eq
  rw [e,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]
  exact ⟨rfl,rfl⟩

lemma phase_add (r i : Fin n) (j : ℕ) :
    cos (phase r (i+j)) = cos (phase r i + (j:ℝ)*omegaF r) ∧
    sin (phase r (i+j)) = sin (phase r i + (j:ℝ)*omegaF r) := by
  have e : i + (j:Fin n) = ((i.val+j:ℕ):Fin n) := by rw [Nat.cast_add,Fin.cast_val_eq_self]
  rw [e,(phase_cast r _).1,(phase_cast r _).2,Nat.cast_add,add_mul]
  exact ⟨rfl,rfl⟩

lemma rotating_sums (r : Fin n) (h : r ≠ 0) :
    (∑ i, cos (phase r i)) = 0 ∧ (∑ i, sin (phase r i)) = 0 := by
  let a := ∑ i, cos (phase r i)
  let b := ∑ i, sin (phase r i)
  let t := omegaF r
  have c : a = a*cos t - b*sin t := by
    have e := Equiv.sum_comp (Equiv.addRight ((1:ℕ):Fin n)) (fun i => cos (phase r i))
    change (∑ i, cos (phase r (i+((1:ℕ):Fin n)))) = a at e
    simp_rw [(phase_add r _ 1).1,Nat.cast_one,one_mul,cos_add,sum_sub_distrib,←sum_mul] at e
    exact e.symm
  have s : b = b*cos t + a*sin t := by
    have e := Equiv.sum_comp (Equiv.addRight ((1:ℕ):Fin n)) (fun i => sin (phase r i))
    change (∑ i, sin (phase r (i+((1:ℕ):Fin n)))) = b at e
    simp_rw [(phase_add r _ 1).2,Nat.cast_one,one_mul,sin_add,sum_add_distrib,←sum_mul] at e
    exact e.symm
  have lt : cos t < 1 := cos_strict (angles r h).1 (angles r h).2
  have z : (1-cos t)*(a^2+b^2)=0 := by linear_combination a*c+b*s
  have both := (mul_eq_zero.mp z).resolve_left (sub_pos.mpr lt).ne'
  change a=0 ∧ b=0
  constructor <;> nlinarith only [both,sq_nonneg a,sq_nonneg b]

lemma orthogonal (i j : Fin n) :
    (∑ r, (cos (phase r i)*cos (phase r j)+sin (phase r i)*sin (phase r j))) =
      if i=j then (n:ℝ) else 0 := by
  have pt (r : Fin n) :
      cos (phase r i)*cos (phase r j)+sin (phase r i)*sin (phase r j) =
      cos (phase (i-j) r) := by
    have a := phase_add r (i-j) j.val
    rw [Fin.cast_val_eq_self,sub_add_cancel] at a
    rw [phase_comm (i-j),a.1,a.2,←cos_sub]
    unfold phase
    rw [add_sub_cancel_right]
  simp_rw [pt]
  split
  · next eq => simp [eq,phase,omegaF]
  · next ne => exact (rotating_sums _ (sub_ne_zero.mpr ne)).1

def four (f : ℝ → ℝ) (a : Fin n → ℝ) (r : Fin n) :=
  (∑ i, a i * f (phase r i)) / √(n:ℝ)
def fc (a : Fin n → ℝ) (r : Fin n) := four cos a r
def fs (a : Fin n → ℝ) (r : Fin n) := four sin a r

lemma parseval (a b : Fin n → ℝ) :
    (∑ r, (fc a r*fc b r+fs a r*fs b r)) = ∑ i, a i*b i := by
  have h := period_pos n
  let P (r i j : Fin n) :=
    (a i*b j)*(cos (phase r i)*cos (phase r j)+sin (phase r i)*sin (phase r j))
  have id (r : Fin n) : fc a r*fc b r+fs a r*fs b r = (∑ i, ∑ j, P r i j) / n := by
    unfold fc fs four
    rw [div_mul_div_comm,div_mul_div_comm,←add_div,←sq,sq_sqrt h.le]
    congr 1
    rw [sum_mul_sum,sum_mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold P
    ring
  simp_rw [id]
  rw [←sum_div,div_eq_iff h.ne',sum_comm,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  unfold P
  simp_rw [←mul_sum,orthogonal,mul_ite,mul_zero]
  simp

end SharpT.Frontier.Nine.Ordering.Support
