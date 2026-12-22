import SupportLog
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade
set_option maxHeartbeats 2200000

variable {n : ℕ} [NeZero n] {k : ℕ} {p x t : ℝ}

/-- A sufficient certificate on nonconstant modes. Constant-mode
    energy can be discarded, hence the inequality in the mode sum.
    H in Wave is scaled by k to match the unnormalized sum changes. -/
def Spectrum (x : ℝ) (k : ℕ) (t : ℝ) (v u : Fin n → ℝ) : Prop :=
  let q := 1/(1+x)
  let a := (1-q)*q^k
  ∃ (w : Fin (k+1) → ℝ) (z : Fin (n-1) → Wave (Fin (k+1))),
    WeightBound k x t v u w ∧
    (∀ i, (z i).valid w (tiltE k x) len (dg x k) (a*(1.04-q))) ∧
    (∑ i, (z i).value w (tiltE k x) len) ≤ energy w (tiltE k x) len u (tiltH k x t v) ∧
    (∑ i, (z i).mass) = changes (back n) k u

theorem spectrum_growth (xp : 0 < x) (tp : 0 < t) (kp : 0 < k)
    (v : Fin n → ℝ) (vp : ∀ i, 0 < v i)
    (u : Fin n → ℝ) (bit : ∀ i, u i=0 ∨ u i=1)
    (law : ∀ i, x*v i = transfer (sizes k u) t v i)
    (spec : Spectrum x k t v u) :
    let q := 1/(1+x)
    let a := (1-q)*q^k
    dg x k*((∑ i, u i)+a*(1.04-q)*changes (back n) k u)
       ≤ n*(log x-log t-g x k) := by
  obtain ⟨w,z,budget,valid,modes,mass⟩ := spec
  have dp : 0 < dg x k :=
    sub_pos.mpr (log_lt_log (AnyWindow.lp xp kp) (AnyWindow.grow xp kp))
  have h := tilt_growth xp tp kp v vp u bit law w budget
  have aux := sum_le_sum (s:=univ) fun i _ => (z i).lower _ _ _ _ _ dp (valid i)
  rw [←mul_sum,←mul_sum,mass] at aux
  have b := aux.trans ((mul_le_mul_of_nonneg_left modes (by positivity : 0 ≤ dg x k/2)).trans h)
  dsimp only
  rw [mul_comm (dg x k),←le_div_iff₀ dp,add_comm]
  exact le_sub_iff_add_le.mp b

/-- Two local prices and the frequency certificate are the remaining
    premises in this route. Nothing is loaded from a numerical run. -/
def Remaining (x : ℝ) (k : ℕ) : Prop :=
  let q := 1/(1+x)
  let a := (1-q)*q^k
  ∀ (n : ℕ) [NeZero n] (u : Fin n → ℝ), (∀ i, u i = 0 ∨ u i = 1) →
    ∀ t : ℝ, 0 < t → ∀ v : Fin n → ℝ, (∀ i, 0 < v i) →
      (∀ i, x*v i = transfer (sizes k u) t v i) →
      let Y := profileY (k+2) t v
      (∀ j : Fin n, u j = 0 → ∀ m : ℕ, 0 < m → m < k →
        let l := k+2+(j.val+1)
        slope x k*log (window Y l k/window Y l m) ≤ (1-q)*q^m-1.01*a) ∧
      (∀ j : Fin n, u j = 1 →
        let l := k+2+(j.val+1)
        1.03*(a*q) ≤ slope x k*log (1+q*Y (l-(k+2))/window Y l (k+1))) ∧
      Spectrum x k t v u

theorem from_spectrum
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (cert : Remaining x k) :
    exponent p = AnyWindow.prediction x k := by
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  apply from_tests hp hp1 odds hk lo hi
  intro n inst u bit t tp v vp law
  obtain ⟨short,long,spec⟩ := cert n u bit t tp v vp law
  exact ⟨short,long,spectrum_growth (by linarith) tp (by omega) v vp u bit law spec⟩

#print axioms from_spectrum
end SharpT.Frontier.Nine.Ordering.Support
