import Frontier.Growth
import Frontier.RightNine
noncomputable section
namespace SharpT.Frontier.Nine
open Real Grade Filter Topology
variable {x v p : ℝ}

lemma wholeConvex (x : ℝ) : Convex ℝ (whole x) := by
  apply Convex.closure
  have mono : Monotone (hull x) := by
    intro n m h
    apply convexHull_mono
    rintro _ ⟨i,hi,hj,t⟩
    exact ⟨i,hi,hj.trans h,t⟩
  intro y hy z hz a b ha hb e
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp hy
  obtain ⟨m,g⟩ := Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨max n m,convex_convexHull ℝ (cloud x (max n m))
    (mono (le_max_left n m) h) (mono (le_max_right n m) g) ha hb e⟩

lemma bracket (xl : 2 ≤ x) (xh : x ≤ 3) : g x ≤ log x ∧ log x ≤ log (U x) := by
  have xp : 0 < x := by linarith
  constructor
  · rcases xl.eq_or_lt with rfl|l
    · simp [g,Rtwo]
    exact (strong_root l).le
  apply log_le_log xp
  apply compareU xp xp
  rw [residual,div_self xp.ne']
  linarith

lemma mix_point (xl : 2 ≤ x) (xh : x ≤ 3) : ((0:ℝ),2*formula x) ∈ whole x := by
  have xp : 0 < x := by linarith
  have d : 0 < log (U x) - g x := gap_pos xp
  obtain ⟨l,h⟩ := bracket xl xh
  let a := (log (U x)-log x)/(log (U x)-g x)
  let b := (log x-g x)/(log (U x)-g x)
  have u : (g x-log x,log x+f x) ∈ whole x := limitPoint (k:=2) (Or.inl rfl) xp
  have w : (log (U x)-log x,log x+log (U x⁻¹)) ∈ whole x := by
    simpa only [root,show ¬ (3:ℕ)=2 by decide,if_false] using
      (limitPoint (k:=3) (Or.inr rfl) xp)
  have m := wholeConvex x u w (show 0 ≤ a from div_nonneg (sub_nonneg.mpr h) d.le)
    (show 0 ≤ b from div_nonneg (sub_nonneg.mpr l) d.le)
    (by unfold a b; field_simp)
  convert m using 1
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,a,b,formula,chord,excess] <;> field_simp <;> ring

theorem achievable (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (xl : 2 ≤ x) (xh : x ≤ 3) : formula x ≤ exponent p := by
  have h : 2*formula x ≤ 2*exponent p :=
    (exact_blocks hp hp1 e xl).2 ⟨_,⟨mix_point xl xh,le_rfl⟩,rfl⟩
  linarith

/-- Untranslated supporting inequality (15) in the paper. -/
def Support (x : ℝ) := ∀ (s : Word) (n : ℕ), Lad s → Live s n → 0 < n →
  log (Z s x⁻¹ n) - n*f x ≤ chord x * (log (Z s x n)-n*g x)

lemma upper (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) (xl : 2 ≤ x)
    (cert : Support x) : exponent p ≤ formula x := by
  have xp : 0 < x := by linarith
  let S := {y : Point | y.2 ≤ 2*formula x + chord x*y.1}
  have closed : IsClosed S := isClosed_le continuous_snd
    (continuous_const.add (continuous_const.mul continuous_fst))
  have conv : Convex ℝ S := by
    intro u hu v hv a c ha hc ac
    change u.2 ≤ 2*formula x + chord x*u.1 at hu
    change v.2 ≤ 2*formula x + chord x*v.1 at hv
    change a*u.2+c*v.2 ≤ 2*formula x + chord x*(a*u.1+c*v.1)
    linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hc,
      congrArg (· * (2*formula x)) ac]
  have sub : whole x ⊆ S := by
    apply closure_minimal _ closed
    apply Set.iUnion_subset
    intro m
    apply convexHull_min _ conv
    rintro _ ⟨n,hn,_,s,hs,h,rfl⟩
    have np : (0:ℝ)<n := by exact_mod_cast hn
    change (blockPoint x s n).2 ≤ 2*formula x+chord x*(blockPoint x s n).1
    simp only [blockPoint,gain,inv_inv,log_mul (pow_pos (inv_pos.mpr xp) n).ne' (Z_pos h xp.le).ne',
      log_mul (pow_pos xp n).ne' (Z_pos h (inv_pos.mpr xp).le).ne',log_pow,log_inv]
    rw [formula,excess,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    apply (div_le_iff₀ np).mpr
    rw [add_mul,mul_assoc (chord x) _ (n:ℝ),div_mul_cancel₀ _ np.ne']
    linarith only [cert s n hs h hn]
  obtain ⟨y,⟨hy,l⟩,eq⟩ := (exact_blocks hp hp1 e xl).1
  have v : y.2 ≤ 2*formula x + chord x*y.1 := sub hy
  change y.2=2*exponent p at eq
  linarith [mul_nonpos_of_nonneg_of_nonpos (chord_pos xp).le l]

theorem exact_of_support (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (xl : 2 ≤ x) (xh : x ≤ 3) (cert : Support x) : exponent p = formula x :=
  le_antisymm (upper hp hp1 e xl cert) (achievable hp hp1 e xl xh)

lemma nearby {b : ℝ} (hb : 2 < b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 1/2 < 2/3+h ∧ 2/3+h < 1 ∧
      odds (2/3+h)*(1-(2/3+h))=2/3+h ∧ 2 ≤ odds (2/3+h) ∧ odds (2/3+h) ≤ b := by
  have t := shift.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have l := odds_deriv.continuousAt.tendsto.comp t
  rw [odds_at] at l
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds (by norm_num : (2:ℝ)/3<1)),
    l.eventually (gt_mem_nhds hb)] with h h0 h1 h2
  change 0 < h at h0
  change 2/3+h < 1 at h1
  have q : 0 < 1-(2/3+h) := by linarith
  exact ⟨by linarith,h1,div_mul_cancel₀ _ q.ne',(le_div_iff₀ q).mpr (by linarith),le_of_lt h2⟩

theorem right_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, slope9 - ε < rise exponent h := by
  filter_upwards [self_mem_nhdsWithin,nearby (by norm_num : (2:ℝ)<3),
    predicted_derivative.eventually (lt_mem_nhds (show slope9-ε<slope9 by linarith))]
    with h h0 r l
  change 0 < h at h0
  change slope9 - ε < rise predicted h at l
  refine l.trans_le ?_
  unfold rise
  rw [anchor]
  apply div_le_div_of_nonneg_right _ h0.le
  exact sub_le_sub (achievable r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) le_rfl

theorem right_of_support {b : ℝ} (hb : 2 < b) (hi : b ≤ 3)
    (sup : ∀ x : ℝ, 2 ≤ x → x ≤ b → Support x) :
    Tendsto (rise exponent) (𝓝[>] 0) (𝓝 slope9) := by
  apply predicted_derivative.congr'
  filter_upwards [nearby hb] with h r
  unfold rise
  rw [anchor,exact_of_support r.1 r.2.1 r.2.2.1 r.2.2.2.1 (r.2.2.2.2.trans hi)
    (sup _ r.2.2.2.1 r.2.2.2.2)]
  rfl

end SharpT.Frontier.Nine
