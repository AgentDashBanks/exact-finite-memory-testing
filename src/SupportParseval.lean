import SupportTransform
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real
set_option maxHeartbeats 3000000
variable {n k : ℕ} [NeZero n] {J : Type} [Fintype J]

def freqTerm (w E L : J → ℝ) (u : Fin n → ℝ) (H : Fin n → J → ℝ) (r : Fin n) :=
  ∑ j, let c := fc (fun i => H i j) r
       let s := fs (fun i => H i j) r
       w j*((c-L j*fc u r)^2 + (s-L j*fs u r)^2) -
         2*E j*(c*fc u r+s*fs u r)

lemma energy_sum (w E L : J → ℝ) (u : Fin n → ℝ) (H : Fin n → J → ℝ) :
    energy w E L u H = ∑ r, freqTerm w E L u H r := by
  have step (i : Fin n) :
      (∑ j, w j*(H i j-L j*u i)^2)-2*u i*(∑ j, E j*H i j) =
      ∑ j, (w j*(H i j-L j*u i)^2-2*E j*(H i j*u i)) := by
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  unfold energy freqTerm
  simp_rw [step]
  rw [sum_comm,sum_comm (f:=fun (r : Fin n) (j : J) =>
    w j*((fc (fun i => H i j) r-L j*fc u r)^2 + (fs (fun i => H i j) r-L j*fs u r)^2) -
    2*E j*(fc (fun i => H i j) r*fc u r+fs (fun i => H i j) r*fs u r))]
  apply sum_congr rfl
  intro j _
  have a := parseval (fun i => H i j - L j*u i) (fun i => H i j - L j*u i)
  have b := parseval (fun i => H i j) u
  simp only [fc,fs,four_sub,←sq] at a
  simp only [sum_sub_distrib,←mul_sum]
  rw [←b,←a]
  rfl

lemma tilt_first {x : ℝ} (xp : 0 < x) (kp : 0 < k) :
    ∑ j, tiltE k x j*len j = 0 := by
  unfold tiltE
  simp_rw [div_mul_eq_mul_div,sub_mul]
  rw [←sum_div,sum_sub_distrib,coeff_mean xp (Nat.succ_pos k),coeff_mean xp kp,sub_self,zero_div]

lemma constant_mode {x : ℝ} (xp : 0 < x) (kp : 0 < k) (t : ℝ)
    (v u : Fin n → ℝ) (w : Fin (k+1) → ℝ) (wp : ∀ j, 0 ≤ w j) :
    0 ≤ freqTerm w (tiltE k x) len u (tiltH k x t v) 0 := by
  let m := (n:ℝ)*(log x-log t-g x k)/dg x k/√(n:ℝ)
  have s0 (a : Fin n → ℝ) : fs a 0 = 0 := by simp [fs,four,phase,omegaF]
  have c0 (j : Fin (k+1)) : fc (fun i => tiltH k x t v i j) 0 = len j*m := by
    have lag : ∑ i, log (v (back n j.val i)) = ∑ i, log (v i) :=
      Equiv.sum_comp (back n j.val) (fun i => log (v i))
    simp only [fc,four,phase,omegaF,Fin.val_zero,Nat.cast_zero,zero_mul,
      zero_div,mul_zero,cos_zero,mul_one,tiltH]
    rw [←sum_div,sum_add_distrib,sum_sub_distrib,lag,sub_self,add_zero,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold m
    ring
  have cancel : ∑ j, 2*tiltE k x j*(len j*m*fc u 0) = 0 := by
    calc
      _ = ∑ j, (tiltE k x j*len j)*(2*m*fc u 0) := sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [←sum_mul,tilt_first xp kp,zero_mul]
  simp only [freqTerm,c0,s0,mul_zero,zero_mul,add_zero,sub_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_sub_distrib,cancel]
  exact sum_nonneg fun j _ => mul_nonneg (wp j) (by positivity)

def field (x : ℝ) (k : ℕ) (v : Fin n → ℝ) (i : Fin n) := log (v i) / dg x k

lemma tilt_coordinates (x t : ℝ) (v : Fin n → ℝ) (r : Fin n) (ne : r ≠ 0)
    (j : Fin (k+1)) :
    let a := fc (field x k v) r
    let b := fs (field x k v) r
    let X := realLag (omegaF r) j
    let Y := imagLag (omegaF r) j
    fc (fun i => tiltH k x t v i j) r = X*a-Y*b ∧
    fs (fun i => tiltH k x t v i j) r = Y*a+X*b := by
  let z := field x k v
  let c := len j*(log x-log t-g x k)/dg x k
  have h (i : Fin n) : tiltH k x t v i j = c+(z i-z (back n j.val i)) := by
    simp only [c,z,field,tiltH,add_div,sub_div]
  have m := rotating_sums r ne
  simp_rw [h]
  have co : fc (fun i => c+(z i-z (back n j.val i))) r =
      fc z r-fc (fun i => z (back n j.val i)) r :=
    four_shifted cos z _ c r m.1
  have si : fs (fun i => c+(z i-z (back n j.val i))) r =
      fs z r-fs (fun i => z (back n j.val i)) r :=
    four_shifted sin z _ c r m.2
  rw [co,si,lag_cos,lag_sin]
  simp only [Nat.cast_add,Nat.cast_one,realLag,imagLag,len,z]
  constructor <;> ring

omit [NeZero n] in
theorem actual_energy {x : ℝ} (xp : 0 < x) (kp : 0 < k) (t : ℝ)
    (v u : Fin (n+1) → ℝ) (w : Fin (k+1) → ℝ) (wp : ∀ j, 0 ≤ w j) :
    (∑ r : Fin n, (actualWave k (field x k v) u r.succ).value w (tiltE k x) len)
      ≤ energy w (tiltE k x) len u (tiltH k x t v) := by
  rw [energy_sum,Fin.sum_univ_succ]
  apply le_add_of_nonneg_of_le (constant_mode xp kp t v u w wp)
  apply le_of_eq
  apply sum_congr rfl
  intro r _
  unfold Wave.value mode
  apply sum_congr rfl
  intro j _
  have h := tilt_coordinates x t v r.succ (Fin.succ_ne_zero r) j
  dsimp only [actualWave]
  rw [h.1,h.2]

end SharpT.Frontier.Nine.Ordering.Support
