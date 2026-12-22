import SupportFourier
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real
set_option maxHeartbeats 2600000
variable {k n : ℕ} [NeZero n]

omit [NeZero n] in
lemma four_sub (f : ℝ → ℝ) (a b : Fin n → ℝ) (c : ℝ) (r : Fin n) :
    four f (fun i => a i - c*b i) r = four f a r - c*four f b r := by
  simp only [four,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,sub_div,mul_div_assoc]

omit [NeZero n] in
lemma four_shifted (f : ℝ → ℝ) (a b : Fin n → ℝ) (c : ℝ) (r : Fin n)
    (hz : (∑ i, f (phase r i))=0) :
    four f (fun i => c+(a i-b i)) r = four f a r - four f b r := by
  simp only [four,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,←mul_sum,hz,mul_zero,zero_add,sub_div]

lemma lag_cos (a : Fin n → ℝ) (j : ℕ) (r : Fin n) :
    fc (fun i => a (back n j i)) r =
    cos (((j+1:ℕ):ℝ)*omegaF r)*fc a r - sin (((j+1:ℕ):ℝ)*omegaF r)*fs a r := by
  have e := Equiv.sum_comp (Equiv.addRight ((j+1:ℕ):Fin n))
    (fun i => a (back n j i) * cos (phase r i))
  change (∑ i, a (i+((j+1:ℕ):Fin n)-((j+1:ℕ):Fin n)) *
    cos (phase r (i+((j+1:ℕ):Fin n)))) = _ at e
  unfold fc fs four
  rw [←e]
  simp only [add_sub_cancel_right,(phase_add r _ (j+1)).1,cos_add,mul_sub,←mul_assoc,
    sum_sub_distrib,←sum_mul]
  ring

lemma lag_sin (a : Fin n → ℝ) (j : ℕ) (r : Fin n) :
    fs (fun i => a (back n j i)) r =
    sin (((j+1:ℕ):ℝ)*omegaF r)*fc a r + cos (((j+1:ℕ):ℝ)*omegaF r)*fs a r := by
  have e := Equiv.sum_comp (Equiv.addRight ((j+1:ℕ):Fin n))
    (fun i => a (back n j i) * sin (phase r i))
  change (∑ i, a (i+((j+1:ℕ):Fin n)-((j+1:ℕ):Fin n)) *
    sin (phase r (i+((j+1:ℕ):Fin n)))) = _ at e
  unfold fc fs four
  rw [←e]
  simp only [add_sub_cancel_right,(phase_add r _ (j+1)).2,sin_add,mul_add,←mul_assoc,
    sum_add_distrib,←sum_mul]
  ring

def realLag (θ : ℝ) (j : Fin (k+1)) := 1-cos (len j*θ)
def imagLag (θ : ℝ) (j : Fin (k+1)) := -sin (len j*θ)
def totalLag (k : ℕ) (θ : ℝ) := ∑ j ∈ range k, (1-cos (((j+1:ℕ):ℝ)*θ))

def actualWave (k : ℕ) (a u : Fin n → ℝ) (r : Fin n) : Wave (Fin (k+1)) where
  X := realLag (omegaF r)
  Y := imagLag (omegaF r)
  a := fc a r
  b := fs a r
  u := fc u r
  v := fs u r
  H := totalLag k (omegaF r)

lemma difference_lag (u : Fin n → ℝ) (j : ℕ) :
    (∑ i, u i*(u i-u (back n j i))) =
    ∑ r, (1-cos (((j+1:ℕ):ℝ)*omegaF r))*(fc u r^2+fs u r^2) := by
  rw [←parseval u (fun i => u i-u (back n j i))]
  apply sum_congr rfl
  intro r _
  have sub (f : ℝ → ℝ) : four f (fun i => u i-u (back n j i)) r =
      four f u r - four f (fun i => u (back n j i)) r := by
    simpa only [one_mul] using four_sub f u (fun i => u (back n j i)) 1 r
  change fc u r * four cos _ r + fs u r * four sin _ r = _
  rw [sub,sub]
  change fc u r*(fc u r-fc (fun i => u (back n j i)) r) +
    fs u r*(fs u r-fs (fun i => u (back n j i)) r) = _
  rw [lag_cos,lag_sin]
  ring

lemma total_changes (u : Fin n → ℝ) (bit : ∀ i, u i = 0 ∨ u i = 1) (k : ℕ) :
    changes (back n) k u = ∑ r, totalLag k (omegaF r)*(fc u r^2+fs u r^2) := by
  have e (i : Fin n) : u i*((k:ℝ)-past (back n) k u i) =
      ∑ j ∈ range k, u i*(u i-u (back n j i)) := by
    unfold past
    rw [←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rcases bit i with h|h <;> simp [h]
  unfold changes totalLag
  simp_rw [e,sum_mul]
  rw [sum_comm]
  simp_rw [difference_lag]
  exact sum_comm

omit [NeZero n] in
lemma actual_mass (a u : Fin (n+1) → ℝ) (bit : ∀ i, u i=0 ∨ u i=1) (k : ℕ) :
    (∑ r : Fin n, (actualWave k a u r.succ).mass) = changes (back (n+1)) k u := by
  rw [total_changes u bit k, Fin.sum_univ_succ]
  have zero : totalLag k (omegaF (0 : Fin (n+1))) = 0 := by simp [totalLag,omegaF]
  rw [zero,zero_mul,zero_add]
  rfl

end SharpT.Frontier.Nine.Ordering.Support
