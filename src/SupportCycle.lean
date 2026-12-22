import SupportLoss
import SupportSchur
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real
set_option maxHeartbeats 1800000

/-- Each frequency is recorded using its two real coordinates. -/
structure Wave (J : Type) where
  X : J → ℝ
  Y : J → ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  H : ℝ

variable {J : Type} [Fintype J]

def Wave.value (s : Wave J) (w E len : J → ℝ) :=
  mode w E len s.X s.Y s.a s.b s.u s.v
def Wave.mass (s : Wave J) := s.H*(s.u^2+s.v^2)

def Wave.valid (s : Wave J) (w E len : J → ℝ) (d price : ℝ) : Prop :=
  (∀ j, s.X j^2+s.Y j^2 = 2*s.X j) ∧
  0 < dot w s.X ∧
  2*dot w s.X * (2*price*s.H/d) ≤ 2*dot w s.X*second w len -
       ((dot (mixed w E len) s.X)^2 + (dot (mixed w E len) s.Y)^2)

theorem Wave.lower (s : Wave J) (w E len : J → ℝ) (d price : ℝ)
    (dp : 0 < d) (ok : s.valid w E len d price) :
    price*s.mass ≤ d/2*s.value w E len := by
  obtain ⟨circle,h,m⟩ := ok
  have b := mode_lower w E len s.X s.Y s.a s.b s.u s.v _ circle h m
  unfold Wave.value Wave.mass
  apply le_trans _ (mul_le_mul_of_nonneg_left b (show 0 ≤ d/2 by positivity))
  exact le_of_eq (by field_simp;ring)

/-- Data still to be constructed from a periodic binary word. The hypotheses
    separate the two recurrences, the choice of weights and the mode sums. -/
structure Cycle (k n : ℕ) (d Δ : ℝ) where
  σ : ℕ → Equiv.Perm (Fin n)
  u : Fin n → ℝ
  bit : ∀ i, u i = 0 ∨ u i = 1
  a : ℝ
  q : ℝ
  r : ℝ
  ℓ : Fin n → ℝ
  ap : 0 ≤ a
  qp : 0 ≤ q
  qh : q ≤ 1
  tiny : a ≤ 1/500
  sm : a*((k:ℝ)+1) ≤ 1/100
  low : a ≤ r
  high : r ≤ 1.01*a
  lowL : a*q ≤ r-Δ
  highL : r-Δ ≤ 1.01*(a*q)
  p0 : 1-exp (-r) = a*exp ((k:ℝ)*r)
  p1 : 1-exp (-(r-Δ)) = a*q*exp (((k:ℝ)+1)*(r-Δ))
  law0 : ∀ i, u i = 0 → 1-exp (-ℓ i) = a*exp (past σ k ℓ i)
  law1 : ∀ i, u i = 1 → 1-exp (-ℓ i) = a*q*exp (past σ (k+1) ℓ i)
  h : Fin n → ℝ
  A : Fin (k+1) → ℝ
  E : Fin (k+1) → ℝ
  w : Fin (k+1) → ℝ
  len : Fin (k+1) → ℝ
  lengths : ∀ j, len j = (j.val:ℝ)+1
  H : Fin n → Fin (k+1) → ℝ
  lags : ∀ i j, H i j = past σ (j.val+1) h i
  K : Fin n → Fin (k+1) → ℝ
  kernels : ∀ i j, K i j = A j + d*u i*E j
  ha : ∑ j, A j*len j = 1
  kp : ∀ i j, 0 ≤ K i j
  moment : ∀ i, ∑ j, K i j*len j = 1
  law : ∀ i, ∑ j, K i j*exp (-(d*(H i j-len j*u i))) = ∑ j, K i j
  budget : ∀ i j, w j = 0 ∨ w j ≤ K i j*(1-d*(H i j-len j*u i)/3)
  waves : Fin (n-1) → Wave (Fin (k+1))
  valid : ∀ i, (waves i).valid w E len d (a*(1.04-q))
  modes : (∑ i, (waves i).value w E len) ≤ energy w E len u H
  parseval : (∑ i, (waves i).mass) = changes σ k u

variable {k n : ℕ} {d Δ : ℝ}

/-- The sign required for the supporting line, with all scale factors.
    No hypothesis compares the two growth scores. -/
theorem Cycle.support (c : Cycle k n d Δ) (dp : 0 < d) (fp : 0 < Δ) :
    (∑ i, (c.r-c.ℓ i)/Δ) ≤ ∑ i, c.h i := by
  have small := periodic_loss c.σ k c.u c.ℓ c.a c.q c.r Δ c.ap c.qp c.qh c.tiny c.sm fp
    c.bit c.low c.high c.lowL c.highL c.p0 c.p1 c.law0 c.law1
  have shift (j : Fin (k+1)) : (∑ i, c.H i j) = c.len j * ∑ i, c.h i := by
    simpa only [c.lags,c.lengths,past,Nat.cast_add,Nat.cast_one] using lag_sum c.σ c.h (j.val+1)
  have kp := c.kp
  have mom := c.moment
  have law := c.law
  have bud := c.budget
  simp_rw [c.kernels] at kp mom law bud
  have big := tangent c.A c.E c.w c.len c.u c.h c.H d dp c.ha shift kp mom law bud
  have z := sum_le_sum (s:=univ) fun i _ =>
    (c.waves i).lower c.w c.E c.len d _ dp (c.valid i)
  rw [←mul_sum,←mul_sum,c.parseval] at z
  have agg := mul_le_mul_of_nonneg_left c.modes (show 0 ≤ d/2 by positivity)
  exact (sub_le_sub_iff_right _).mp (small.trans (z.trans (agg.trans big)))

end SharpT.Frontier.Nine.Ordering.Support
