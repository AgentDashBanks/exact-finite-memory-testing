import SupportCertificate
import Mathlib.Algebra.Polynomial.Eval.Defs
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Finset Grade AnyWindow Polynomial
set_option maxHeartbeats 2600000

/-- A finite proof of polynomial nonnegativity. Splits include both endpoints. -/
inductive PositiveOn : ℝ → ℝ → Polynomial ℝ → Prop where
  | constant (a b t : ℝ) (h : 0 ≤ t) : PositiveOn a b (Polynomial.C t)
  | left (a b : ℝ) : PositiveOn a b (X - Polynomial.C a)
  | right (a b : ℝ) : PositiveOn a b (Polynomial.C b - X)
  | add {a b : ℝ} {f g} : PositiveOn a b f → PositiveOn a b g → PositiveOn a b (f+g)
  | mul {a b : ℝ} {f g} : PositiveOn a b f → PositiveOn a b g → PositiveOn a b (f*g)
  | split {a b c : ℝ} {f} : PositiveOn a c f → PositiveOn c b f → PositiveOn a b f

lemma positive_sound {a b z : ℝ} {f : Polynomial ℝ} (h : PositiveOn a b f)
    (lo : a ≤ z) (hi : z ≤ b) : 0 ≤ f.eval z := by
  induction h with
  | constant a b t h => simpa using h
  | left a b => simpa using sub_nonneg.mpr lo
  | right a b => simpa using sub_nonneg.mpr hi
  | add _ _ ih jh => rw [eval_add];exact add_nonneg (ih lo hi) (jh lo hi)
  | mul _ _ ih jh => rw [eval_mul];exact mul_nonneg (ih lo hi) (jh lo hi)
  | @split a b c f _ _ ih jh =>
    rcases le_total z c with le|le
    · exact ih lo le
    exact jh le hi

def lagPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => Polynomial.C 2 * X
  | n+2 => Polynomial.C 4 * X + Polynomial.C 2*(1-Polynomial.C 2 * X)*lagPoly (n+1)-lagPoly n

lemma eval_lagPoly (θ : ℝ) (n : ℕ) :
    (lagPoly n).eval ((1-cos θ)/2) = trigLoss θ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lagPoly,trigLoss]
  | one => simp [lagPoly,trigLoss];ring
  | more n h j =>
    rw [lagPoly,eval_sub,eval_add,eval_mul,eval_mul,eval_C,eval_X,j,h]
    simp only [eval_mul,eval_sub,eval_C,eval_one,eval_X,trigLoss,Nat.cast_add,Nat.cast_ofNat,
      Nat.cast_one]
    let s := ((n:ℝ)+1)*θ
    have e : cos (((n:ℝ)+2)*θ) + cos ((n:ℝ)*θ) = 2*cos s*cos θ := by
      rw [show ((n:ℝ)+2)*θ = s+θ by unfold s;ring,
          show (n:ℝ)*θ = s-θ by unfold s;ring,cos_add,cos_sub]
      ring
    unfold s at e
    linarith only [e]

variable {k : ℕ} {x : ℝ}

def marginPoly (x : ℝ) (k : ℕ) (w : Fin (k+1) → ℝ) : Polynomial ℝ :=
  let r := rho w (mixed w (tiltE k x) len)
  Polynomial.C (dg x k)*(∑ i ∈ range (k+1), Polynomial.C (r i)*lagPoly (i+1)) -
  Polynomial.C (2*price x k)*(∑ i ∈ range k, lagPoly (i+1))*
    (∑ i, Polynomial.C (w i)*lagPoly (i.val+1))

theorem poly_band (xp : 0 < x) (kp : 0 < k) (w : Fin (k+1) → ℝ)
    (poly : PositiveOn 0 1 (marginPoly x k w)) : Band x k w := by
  intro θ _ _
  let z := (1-cos θ)/2
  let c := mixed w (tiltE k x) len
  have pos : 0 ≤ (marginPoly x k w).eval z := positive_sound poly
    (by unfold z;linarith [cos_le_one θ]) (by unfold z;linarith [neg_one_le_cos θ])
  change 0 ≤ (evalRingHom z) (marginPoly x k w) at pos
  unfold marginPoly at pos
  have ev (p : Polynomial ℝ) : (evalRingHom z) p = p.eval z := rfl
  simp only [map_sub,map_mul,map_sum] at pos
  simp only [ev,eval_C,z,eval_lagPoly] at pos
  have a : (∑ i : Fin (k+1), w i*trigLoss θ (↑(i.val+1:ℕ))) = dot w (realLag θ) := by
    simp [dot,trigLoss,realLag,len]
  have b : (∑ i ∈ range k, trigLoss θ (↑(i+1:ℕ))) = totalLag k θ := rfl
  rw [a,b,rho_angle] at pos
  have dp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  dsimp only
  rw [←mul_div_assoc,div_le_iff₀ dp]
  linarith only [pos]

/-- At each fixed k and odds value the tests involve finite rows, scalar
    comparisons and either coefficient comparisons or a polynomial proof. -/
def FiniteTests (x : ℝ) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (w : Fin (k+1) → ℝ), (∀ j, 0 ≤ w j) ∧ 0 < w 0 ∧
    CostRows x k d ∧ WeightRows x k d w ∧
    ((11 ≤ k ∧ coeffTest x k w) ∨ PositiveOn 0 1 (marginPoly x k w))

theorem from_finite {p : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (cert : FiniteTests x k) : exponent p = prediction x k := by
  have kp : 0 < k := by omega
  have xp : 0 < x := lt_of_lt_of_le (by exact_mod_cast kp) lo
  obtain ⟨d,w,wp,w0,c,b,u⟩ := cert
  exact from_certificate hp hp1 odds hk lo hi
    ⟨d,w,wp,w0,c,b,u.imp_right (poly_band xp kp w)⟩

end SharpT.Frontier.Nine.Ordering.Support
