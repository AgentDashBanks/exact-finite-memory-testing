import Frontier.Dual
import Mathlib.Analysis.Convex.Hull
noncomputable section
namespace SharpT.Frontier
open Real
def hull (x : ℝ) (m : ℕ) := convexHull ℝ (cloud x m)
def whole (x : ℝ) := closure (⋃ m, hull x m)
variable {x : ℝ} {m : ℕ} {y : Point}

lemma support_hull (xl : 2 ≤ x) (hm : 0 < m) (h : y ∈ hull x m) :
    y.2 ≤ best x m + max 0 y.1 := by
  obtain ⟨b,bp,bl,l⟩ := separator xl hm
  let S := {z : Point | z.2 ≤ best x m + b*z.1}
  have conv : Convex ℝ S := by
    intro u hu v hv a c ha hc ac
    change u.2 ≤ best x m + b*u.1 at hu
    change v.2 ≤ best x m + b*v.1 at hv
    change a*u.2+c*v.2 ≤ best x m + b*(a*u.1+c*v.1)
    linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hc,
      congrArg (· * best x m) ac]
  have p : y.2 ≤ best x m+b*y.1 := convexHull_min (fun _ hz => l _ hz) conv h
  apply p.trans
  apply add_le_add (le_refl _)
  rcases le_total y.1 0 with u|u
  · exact (mul_nonpos_of_nonneg_of_nonpos bp u).trans (le_max_left _ _)
  · exact (mul_le_of_le_one_left u bl).trans (le_max_right _ _)

lemma cost_floor (xl : 2 ≤ x) (hy : y ∈ cloud x m) : -log x ≤ y.1 := by
  obtain ⟨n,hn,_,s,hs,h,rfl⟩ := hy
  have xp : 0 < x := by linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have z : ∀ j, Live s j → 1 ≤ Z s x j := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      intro a
      exact (ih (live_le a (Nat.le_succ i))).trans (up (a _ (by omega) le_rfl) xp.le)
  simp only [blockPoint,gain,inv_inv,log_mul (pow_pos (inv_pos.mpr xp) n).ne' (Z_pos h xp.le).ne',
    log_pow,log_inv]
  apply (le_div_iff₀ np).mpr
  linarith [log_nonneg (z n h)]

lemma fin_witness (xl : 2 ≤ x) (hm : 0 < m) :
    ∃ d ∈ Set.Icc (-log x) 0, (d,best x m) ∈ hull x m := by
  have d := log_pos (show 1 < x by linarith)
  rcases (greatest xl hm).1 with ⟨y,⟨hy,h⟩,e⟩|⟨⟨y,w⟩,⟨⟨hy,hw⟩,lo,hi⟩,e⟩
  · change y.2=best x m at e
    exact ⟨y.1,⟨cost_floor xl hy,h⟩,by rw [← e]; exact subset_convexHull ℝ _ hy⟩
  · change cross y w=best x m at e
    change y.1 < 0 at lo
    change 0 < w.1 at hi
    have p : 0 < w.1-y.1 := by linarith
    let a := w.1/(w.1-y.1)
    let b := -y.1/(w.1-y.1)
    have s : a+b=1 := by unfold a b; field_simp; ring
    have g : a • y + b • w ∈ hull x m := convex_convexHull ℝ _
      (subset_convexHull ℝ _ hy) (subset_convexHull ℝ _ hw)
      (div_nonneg hi.le p.le) (div_nonneg (neg_nonneg.mpr lo.le) p.le) s
    have eq : a • y + b • w = ((0:ℝ),cross y w) := by
      ext <;> simp [a,b,cross] <;> field_simp <;> ring
    rw [eq,e] at g
    exact ⟨0,⟨by linarith,le_rfl⟩,g⟩

theorem hull_opt (xl : 2 ≤ x) (hm : 0 < m) :
    IsGreatest (Prod.snd '' {y ∈ hull x m | y.1 ≤ 0}) (best x m) := by
  obtain ⟨d,hd,h⟩ := fin_witness xl hm
  refine ⟨⟨_,⟨h,hd.2⟩,rfl⟩,?_⟩
  rintro _ ⟨y,⟨hy,le⟩,rfl⟩
  simpa [max_eq_left le] using support_hull xl hm hy
end SharpT.Frontier
