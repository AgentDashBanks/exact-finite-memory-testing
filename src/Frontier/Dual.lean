import Frontier.Cloud
noncomputable section
namespace SharpT.Frontier
open Real
variable {x r : ℝ} {m : ℕ}
lemma separator (xl : 2 ≤ x) (hm : 0 < m) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ ∀ y ∈ cloud x m, y.2 ≤ best x m + b*y.1 := by
  classical
  let R := best x m
  have h := greatest xl hm
  let S := insert (0:ℝ) ((fun w : Point => (w.2-R)/w.1) '' {w ∈ cloud x m | 0 < w.1})
  have sf : S.Finite := (((finite_cloud x m).sep _).image _).insert _
  obtain ⟨b,hb⟩ := has_max sf ⟨0,Set.mem_insert _ _⟩
  have bp : 0 ≤ b := hb.2 (Set.mem_insert _ _)
  have single (y : Point) (hy : y ∈ cloud x m) (lo : y.1 ≤ 0) : y.2 ≤ R :=
    h.2 (Or.inl ⟨y,⟨hy,lo⟩,rfl⟩)
  have cap (y : Point) (hy : y ∈ cloud x m) (lo : y.1 < 0) : y.2 ≤ R+b*y.1 := by
    rcases hb.1 with z|⟨w,⟨hw,hi⟩,u⟩
    · rw [z,zero_mul,add_zero]; exact single y hy lo.le
    · change (w.2-R)/w.1=b at u
      have f : cross y w ≤ R := h.2 (Or.inr ⟨(y,w),⟨⟨hy,hw⟩,lo,hi⟩,rfl⟩)
      rw [cross,div_le_iff₀ (by linarith : 0 < w.1-y.1)] at f
      have eq := (div_eq_iff hi.ne').mp u
      apply le_of_mul_le_mul_left _ hi
      linarith only [f,congrArg (y.1*·) eq]
  have d := log_pos (show 1 < x by linarith)
  have bl : b ≤ 1 := by
    by_cases big : 2*log x ≤ R
    · rcases hb.1 with z|⟨w,⟨hw,hi⟩,u⟩
      · rw [z]; norm_num
      · change (w.2-R)/w.1=b at u
        rw [← u,div_le_iff₀ hi]
        linarith [(box xl hw).2.1]
    have t := cap _ (unit_mem (by linarith : 0 < x) hm) (neg_lt_zero.mpr d)
    change log x ≤ R+b*(-log x) at t
    nlinarith
  refine ⟨b,bp,bl,?_⟩
  intro y hy
  rcases lt_trichotomy y.1 0 with l|l|l
  · exact cap y hy l
  · rw [l,mul_zero,add_zero]; exact single y hy l.le
  · have f : (y.2-R)/y.1 ≤ b := hb.2 (Or.inr ⟨y,⟨hy,l⟩,rfl⟩)
    exact (sub_le_iff_le_add').mp ((div_le_iff₀ l).mp f)

lemma near_separator (xl : 2 ≤ x) (hm : 0 < m) {ε : ℝ} (ep : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ y ∈ cloud x m, y.2 ≤ best x m + ε + b*y.1 := by
  obtain ⟨b,bp,bl,h⟩ := separator xl hm
  let r := best x m
  have d := log_pos (show 1 < x by linarith)
  have rp : 0 < r := d.trans_le ((greatest xl hm).2 (unit_score xl hm))
  let t := min (1/2) (ε/(2*log x))
  have tp : 0 < t := by unfold t; positivity
  have tl : t ≤ 1/2 := min_le_left _ _
  have k : t*(2*log x) ≤ ε := (le_div_iff₀ (by positivity : 0 < 2*log x)).mp (min_le_right _ _)
  refine ⟨(1-t)*b+t/2,by nlinarith,by nlinarith,?_⟩
  intro y hy
  obtain ⟨_,u,v⟩ := box xl hy
  have g := h y hy
  change y.2 ≤ r+b*y.1 at g
  change y.2 ≤ r+ε+_
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ 1-t by linarith),
    mul_le_mul_of_nonneg_left u tp.le,mul_le_mul_of_nonneg_left v tp.le,k,mul_pos tp rp]
end SharpT.Frontier
