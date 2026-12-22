import RelaxShort
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
open scoped Classical
namespace Pair
open Finset

def Local (q : Bridge.H) (j : Fin 4) (t budget : ℝ) (h : 1 < exp t) :=
  ∃ d₁ d₂ : ℕ, d₁ ≤ Bridge.depth q ∧ d₂ ≤ Bridge.depth q ∧
    ∃ a b : ℝ, (∀ i, short (Bridge.Zside h) q j.val (L (exp t)⁻¹ 2) d₁ i ≤ a) ∧
      (∀ l, b ≤ short (Bridge.Xside h) q j.val (L (exp t) 2) d₂ l) ∧
      a - Ordering.slope (exp t) 2 * b + 1/10000 ≤ budget

theorem local_iff (q : Bridge.H) (j : Fin 4) (t budget : ℝ) (h : 1 < exp t) :
    Local q j t budget h ↔
      ∀ i l, SecondPath.score (edge q j i l) t + 1/10000 ≤ budget := by
  constructor
  · rintro ⟨d₁,d₂,cut₁,cut₂,a,b,lo,hi,p⟩ i l
    obtain ⟨v,y⟩ := (shorten (Bridge.Zside h) q j.val (L (exp t)⁻¹ 2) (ray i) cut₁).1
    obtain ⟨w,x⟩ := (shorten (Bridge.Xside h) q j.val (L (exp t) 2) (ray l) cut₂).2
    simp only [SecondPath.score,dif_pos h,edge]
    have m := mul_le_mul_of_nonneg_left ((hi w).trans x)
      (positiveSlope (exp_pos t) (k:=2) (by decide))
    exact (add_le_add (sub_le_sub (y.trans (lo v)) m) le_rfl).trans p
  intro f
  let A := short (Bridge.Zside h) q j.val (L (exp t)⁻¹ 2) (Bridge.depth q)
  let B := short (Bridge.Xside h) q j.val (L (exp t) 2) (Bridge.depth q)
  obtain ⟨i,_,y⟩ := exists_max_image univ A univ_nonempty
  obtain ⟨l,_,x⟩ := exists_min_image univ B univ_nonempty
  refine ⟨_,_,le_rfl,le_rfl,A i,B l,fun v => y v (mem_univ v),fun v => x v (mem_univ v),?_⟩
  simpa only [A,B,uncut,gain,SecondPath.score,edge,dif_pos h] using f i l

def SplitGrid (p : ℕ → Bridge.H → ℝ) := ∀ n : ℕ, 1280 ≤ n → n ≤ 1920 →
  ∀ q : Bridge.H, ∀ j : Fin 4,
    let d := p n (Bridge.target q j.val j.isLt) - p n q
    if SecondPath.matched (edge q j 0 0) then 0 ≤ d else
      ∃ h : 1 < exp (Two.node n), Local q j (Two.node n) d h

theorem split_iff {p : ℕ → Bridge.H → ℝ} : SplitGrid p ↔ Grid p := by
  constructor
  · intro f n a b q j i l
    have y := f n a b q j
    dsimp only at y ⊢
    by_cases z : SecondPath.matched (edge q j 0 0)
    · rw [if_pos z] at y
      rw [if_pos (show SecondPath.matched (edge q j i l) from z)]
      exact y
    rw [if_neg z] at y
    rw [if_neg (show ¬ SecondPath.matched (edge q j i l) from z)]
    obtain ⟨h,u⟩ := y
    exact (local_iff q j _ _ h).mp u i l
  intro f n a b q j
  dsimp only
  split
  · rename_i z
    have y := f n a b q j 0 0
    dsimp only at y
    rwa [if_pos z] at y
  rename_i z
  have l : (1280:ℝ) ≤ n := by exact_mod_cast a
  have h : 1 < exp (Two.node n) := by
    rw [Two.node,exp_log (by linarith)]
    linarith
  refine ⟨h,(local_iff q j _ _ h).mpr ?_⟩
  intro i k
  have y := f n a b q j i k
  dsimp only at y
  rwa [if_neg (show ¬ SecondPath.matched (edge q j i k) from z)] at y

end Pair

namespace Triple
open Finset

def Local (q : Route.H) (j : Fin 5) (t budget : ℝ) (h : 1 < exp t) :=
  ∃ d₁ d₂ : ℕ, d₁ ≤ Route.depth q ∧ d₂ ≤ Route.depth q ∧
    ∃ a b : ℝ, (∀ i, short (Fifth.Zside h) q j.val (L (exp t)⁻¹ 3) d₁ i ≤ a) ∧
      (∀ l, b ≤ short (Fifth.Xside h) q j.val (L (exp t) 3) d₂ l) ∧
      a - Ordering.slope (exp t) 3 * b + 6/100000 ≤ budget

theorem local_iff (q : Route.H) (j : Fin 5) (t budget : ℝ) (h : 1 < exp t) :
    Local q j t budget h ↔
      ∀ i l, Route.score (edge q j i l) t + 6/100000 ≤ budget := by
  constructor
  · rintro ⟨d₁,d₂,cut₁,cut₂,a,b,lo,hi,p⟩ i l
    obtain ⟨v,y⟩ := (shorten (Fifth.Zside h) q j.val (L (exp t)⁻¹ 3) (ray i) cut₁).1
    obtain ⟨w,x⟩ := (shorten (Fifth.Xside h) q j.val (L (exp t) 3) (ray l) cut₂).2
    simp only [Route.score,dif_pos h,edge]
    have m := mul_le_mul_of_nonneg_left ((hi w).trans x)
      (positiveSlope (exp_pos t) (k:=3) (by decide))
    exact (add_le_add (sub_le_sub (y.trans (lo v)) m) le_rfl).trans p
  intro f
  let A := short (Fifth.Zside h) q j.val (L (exp t)⁻¹ 3) (Route.depth q)
  let B := short (Fifth.Xside h) q j.val (L (exp t) 3) (Route.depth q)
  obtain ⟨i,_,y⟩ := exists_max_image univ A univ_nonempty
  obtain ⟨l,_,x⟩ := exists_min_image univ B univ_nonempty
  refine ⟨_,_,le_rfl,le_rfl,A i,B l,fun v => y v (mem_univ v),fun v => x v (mem_univ v),?_⟩
  simpa only [A,B,uncut,gain,Route.score,edge,dif_pos h] using f i l

def SplitGrid (p : ℕ → Route.H → ℝ) := ∀ n : ℕ, 2592 ≤ n → n ≤ 3456 →
  ∀ q : Route.H, ∀ j : Fin 5,
    let d := p n (Route.target q j.val j.isLt) - p n q
    if Route.matched (edge q j 0 0) then 0 ≤ d else
      ∃ h : 1 < exp (Three.node n), Local q j (Three.node n) d h

theorem split_iff {p : ℕ → Route.H → ℝ} : SplitGrid p ↔ Grid p := by
  constructor
  · intro f n a b q j i l
    have y := f n a b q j
    dsimp only at y ⊢
    by_cases z : Route.matched (edge q j 0 0)
    · rw [if_pos z] at y
      rw [if_pos (show Route.matched (edge q j i l) from z)]
      exact y
    rw [if_neg z] at y
    rw [if_neg (show ¬ Route.matched (edge q j i l) from z)]
    obtain ⟨h,u⟩ := y
    exact (local_iff q j _ _ h).mp u i l
  intro f n a b q j
  dsimp only
  split
  · rename_i z
    have y := f n a b q j 0 0
    dsimp only at y
    rwa [if_pos z] at y
  rename_i z
  have l : (2592:ℝ) ≤ n := by exact_mod_cast a
  have h : 1 < exp (Three.node n) := by
    rw [Three.node,exp_log (by linarith)]
    linarith
  refine ⟨h,(local_iff q j _ _ h).mpr ?_⟩
  intro i k
  have y := f n a b q j i k
  dsimp only at y
  rwa [if_neg (show ¬ Route.matched (edge q j i k) from z)] at y

end Triple

theorem replay_sufficient {P : ℕ → Bridge.H → ℝ} {Q : ℕ → Route.H → ℝ}
    (n2 : Pair.SplitGrid P) (n3 : Triple.SplitGrid Q)
    (tests : Middle.MeshTests) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ :=
  grid_sufficient (Pair.split_iff.mp n2) (Triple.split_iff.mp n3) tests hp hp1

end SharpT.Frontier.Nine.Ordering.Support.Relax
